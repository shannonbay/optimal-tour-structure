"""Exact U(S) for small graphs.

Lemma: let Q = conv{edge-multiplicity vectors of closed spanning walks} + R_+^E
(graphical TSP dominant).  For positive w, opt tour length = min_{x in Q} w.x.
A set P of pairs is good (contains an optimal tour for every positive
weighting) iff for every vertex m of Q, P contains a tour T in F_m, where
F_m = tours realisable by a walk with edge multiset exactly m.
Vertices have multiplicities <= 2 and are minimal connected spanning even
multigraphs.  For a vertex m we find w >= t > 0 with w.(v - m) >= t for all
other minimal candidates v (LP); then T in F_m iff c_w(T) <= w.m + t/4
(any other realisation m' has w.m' >= w.m + t/2).
U(S) = min |P| over good P: an ILP solved by scipy milp.
"""
import itertools, sys, time
import numpy as np
import networkx as nx
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from core import metric

def candidates(N, E):
    m = len(E)
    last = {}
    for i, (a, b) in enumerate(E):
        last[a] = i; last[b] = i
    closing = [[] for _ in range(m)]
    for v, i in last.items():
        closing[i].append(v)
    deg = [0] * N
    cur = [0] * m
    out = []
    def rec(i):
        if i == m:
            # connectivity
            G = nx.Graph(); G.add_nodes_from(range(N))
            G.add_edges_from(E[j] for j in range(m) if cur[j])
            if nx.is_connected(G):
                out.append(tuple(cur))
            return
        a, b = E[i]
        for k in (0, 1, 2):
            cur[i] = k; deg[a] += k; deg[b] += k
            ok = all(deg[v] % 2 == 0 and deg[v] > 0 for v in closing[i])
            if ok:
                rec(i + 1)
            deg[a] -= k; deg[b] -= k
        cur[i] = 0
    rec(0)
    C = np.array(out, dtype=np.int8)
    order = np.argsort(C.sum(1), kind='stable')
    C = C[order]
    keep = []
    for x in C:
        if keep:
            K = np.array(keep)
            if np.any(np.all(K <= x, axis=1)):
                continue
        keep.append(x)
    return np.array(keep, dtype=float)

def vertices(C):
    """Return list of (index, w, t) for the vertices among minimal candidates C.
    LP with constraint generation: max t, w.(v-m) >= t (v != m), w_e >= t, sum w = 1."""
    k, m = C.shape
    res = []
    for i in range(k):
        work = []
        # start with a few nearest candidates
        diff = C - C[i]
        nrm = np.abs(diff).sum(1); nrm[i] = 1e9
        work = list(np.argsort(nrm)[:min(20, k - 1)])
        while True:
            others = diff[work]
            A = np.hstack([-others, np.ones((len(others), 1))])
            A2 = np.hstack([-np.eye(m), np.ones((m, 1))])
            A_ub = np.vstack([A, A2]); b_ub = np.zeros(len(A_ub))
            A_eq = np.hstack([np.ones((1, m)), np.zeros((1, 1))])
            c = np.zeros(m + 1); c[-1] = -1
            r = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1],
                        bounds=[(0, None)] * m + [(None, None)], method='highs')
            w, t = r.x[:m], -r.fun
            if t <= 1e-7:
                break
            vals = diff @ w; vals[i] = np.inf
            viol = np.nonzero(vals < t - 1e-9)[0]
            if len(viol) == 0:
                res.append((i, w, t)); break
            work += list(viol[np.argsort(vals[viol])[:30]])
    return res

def all_tours(N):
    for p in itertools.permutations(range(1, N)):
        if p[0] < p[-1]:
            yield (0,) + p

def tour_pairs(t):
    return frozenset(tuple(sorted((t[i], t[(i + 1) % len(t)]))) for i in range(len(t)))

def families(N, E):
    C = candidates(N, E)
    V = vertices(C)
    tours = list(all_tours(N))
    idx = np.array(tours)
    nxt = np.roll(idx, -1, axis=1)
    fams = []
    for i, w, t in V:
        D = metric(N, E, list(w))
        L = D[idx, nxt].sum(1)
        val = float(w @ C[i])
        F = frozenset(tour_pairs(tours[j]) for j in np.nonzero(L <= val + t / 4)[0])
        assert F, 'empty family'
        assert L.min() >= val - 1e-9
        fams.append(F)
    return C, V, fams

def reduce_fams(fams):
    fams = list(set(fams))
    fams.sort(key=len)
    out = []
    for F in fams:
        if any(G <= F for G in out):
            continue
        out.append(F)
    return out

def solve_U(N, fams, free=(), forbid=(), weight=None):
    """min number of pairs (not in `free`) hitting every family; pairs in forbid unusable."""
    # presolve: forced pairs are in every good P
    fz = forced(fams) - set(forbid)
    fams = [F for F in fams if not any(T <= fz for T in F)]
    base = sum(0 if p in free else (weight(p) if weight else 1) for p in fz)
    if not fams:
        return round(base), sorted(fz)
    free = set(free) | fz
    pairs = sorted(set().union(*[set().union(*F) for F in fams]))
    pi = {p: j for j, p in enumerate(pairs)}
    cols = []  # (family index, tour)
    for fi, F in enumerate(fams):
        for T in F:
            if any(p in forbid for p in T):
                continue
            cols.append((fi, T))
    nP, nY = len(pairs), len(cols)
    c = np.zeros(nP + nY)
    for p, j in pi.items():
        c[j] = 0 if p in free else (weight(p) if weight else 1)
    from scipy.sparse import coo_matrix
    ri, ci, vv, lo, hi = [], [], [], [], []
    r = 0
    byfam = {}
    for k, (fj, T) in enumerate(cols):
        byfam.setdefault(fj, []).append(k)
    for fi in range(len(fams)):
        for k in byfam.get(fi, []):
            ri.append(r); ci.append(nP + k); vv.append(1)
        lo.append(1); hi.append(np.inf); r += 1
    for k, (fj, T) in enumerate(cols):
        for p in T:
            ri += [r, r]; ci += [nP + k, pi[p]]; vv += [1, -1]
            lo.append(-np.inf); hi.append(0); r += 1
    A = coo_matrix((vv, (ri, ci)), shape=(r, nP + nY))
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi),
               integrality=np.ones(nP + nY), bounds=Bounds(0, 1), options={'time_limit': 100})
    if res.status == 1 and res.x is not None:
        print('    milp TIME LIMIT: value is an upper bound; dual bound', getattr(res, 'mip_dual_bound', None) + base, flush=True)
    if res.x is None:
        return None, None
    if res.status != 0:
        P = sorted(set(p for p, j in pi.items() if res.x[j] > 0.5) | fz)
        return ('<=%d' % round(res.fun + base)), P
    P = sorted(set(p for p, j in pi.items() if res.x[j] > 0.5) | fz)
    return round(res.fun + base), P

def forced(fams):
    out = set()
    for F in fams:
        out |= frozenset.intersection(*F)
    return out

def good(P, fams):
    P = set(P)
    return all(any(T <= P for T in F) for F in fams)

def dist_pairs(N, E):
    G = nx.Graph(E)
    sp = dict(nx.all_pairs_shortest_path_length(G))
    return {(a, b): sp[a][b] for a in range(N) for b in range(a + 1, N)}

def analyse(name, N, E, verbose=True):
    t0 = time.time()
    E = [tuple(sorted(e)) for e in E]
    C, V, fams = families(N, E)
    print(f'  [{name}: candidates {len(C)}, vertices {len(V)}, {time.time()-t0:.0f}s]', flush=True)
    R = reduce_fams(fams)
    U, P = solve_U(N, R)
    dp = dist_pairs(N, E)
    sq = {p for p, d in dp.items() if d <= 2}
    # least number of pairs beyond the square
    extra, P3 = solve_U(N, R, free=sq)
    # is the square enough?
    insq = good(sq, R)
    fz = forced(R)
    hist = {}
    for p in P:
        hist[dp[p]] = hist.get(dp[p], 0) + 1
    line = (f'{name}: N={N} E={len(E)} minimal={len(C)} vertices={len(V)} families={len(R)} '
            f'U={U} (by distance {dict(sorted(hist.items()))}) forced={len(fz)} '
            f'square_enough={insq} min_pairs_beyond_square={extra} '
            f'[{time.time()-t0:.0f}s]')
    print(line, flush=True)
    return dict(U=U, P=P, R=R, forced=fz, dp=dp)

def wheel(n):
    return n + 1, [(i, (i + 1) % n) for i in range(n)] + [(i, n) for i in range(n)]

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'basic'
    if which == 'basic':
        for n in (3, 4, 5, 6):
            analyse(f'wheel W{n}', *wheel(n))
