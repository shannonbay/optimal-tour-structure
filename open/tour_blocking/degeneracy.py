"""When does rho(H) exceed degeneracy(M) + 1? (TOUR_BLOCKING.md, section 3)

A tour with winding number <= D+1 proves rho <= D+1, so only cyclic orders without one go to the cut-game LP.
Needs numba.

Usage: python degeneracy.py classify N D   every M on N vertices with degeneracy <= D, H Hamiltonian, rho > D+1
       python degeneracy.py family         the lower-bound family, by LP, and the spider tour
       python degeneracy.py theorem N      Theorem 3's dichotomy for every forest with H Hamiltonian
"""
import itertools
import sys
import warnings
from multiprocessing import Pool
warnings.simplefilter('ignore')
import networkx as nx, numpy as np
from numba import njit
from scipy.optimize import linprog
from fractions import Fraction

@njit(cache=True)
def tsp(n, D):
    f = 1 << n
    d = np.full((f, n), 1e18); p = np.full((f, n), -1, np.int8); d[1, 0] = 0
    for m in range(1, f, 2):
        for l in range(n):
            c = d[m, l]
            if c > 1e17: continue
            for x in range(1, n):
                if m >> x & 1 == 0 and c + D[l, x] < d[m | 1 << x, x]:
                    d[m | 1 << x, x] = c + D[l, x]; p[m | 1 << x, x] = l
    best, bl = 1e18, 0
    for l in range(1, n):
        if d[f - 1, l] + D[l, 0] < best: best = d[f - 1, l] + D[l, 0]; bl = l
    t = np.zeros(n, np.int64); m = f - 1
    for k in range(n - 1, -1, -1):
        t[k] = bl; q = p[m, bl]; m ^= 1 << bl; bl = q
    return best, t

def rho(n, M, order):
    """value of the cut game for the cyclic order; also the optimal mixture of arc cuts"""
    pos = {x: i for i, x in enumerate(order)}
    cuts = list(itertools.combinations(range(n), 2))
    cr = np.zeros((len(cuts), n, n))
    for c, (i, j) in enumerate(cuts):
        s = np.zeros(n); s[i:j] = 1
        cr[c] = np.abs(s[:, None] - s[None, :])
    block = np.zeros((n, n))
    for a, b in M: block[pos[a], pos[b]] = block[pos[b], pos[a]] = 1e9
    lam = np.ones(len(cuts)) / len(cuts); rows = []
    z = 1e9
    while True:
        best, t = tsp(n, np.tensordot(lam, cr, 1) + block)
        if best / 2 >= z - 1e-7: return z, [(cuts[i], Fraction(lam[i]).limit_denominator(200)) for i in range(len(cuts)) if lam[i] > 1e-7]
        rows.append(cr[:, t, np.roll(t, -1)].sum(1) / 2)
        q = len(cuts)
        r = linprog([0] * q + [-1], A_ub=np.hstack([-np.array(rows), np.ones((len(rows), 1))]), b_ub=np.zeros(len(rows)), A_eq=[[1] * q + [0]], b_eq=[1], method='highs')
        lam, z = np.maximum(r.x[:-1], 0), -r.fun

def key(G):
    return nx.weisfeiler_lehman_graph_hash(G, iterations=4)

class Iso:
    def __init__(s): s.d = {}
    def add(s, G):
        L = s.d.setdefault(key(G), [])
        if any(nx.faster_could_be_isomorphic(G, X) and nx.is_isomorphic(G, X) for X in L): return False
        L.append(G); return True

def maximal(N, D):
    cur = [nx.complete_graph(D)]
    for v in range(D, N):
        I, nxt = Iso(), []
        for G in cur:
            for c in itertools.combinations(range(v), D):
                X = G.copy(); X.add_node(v); X.add_edges_from((v, x) for x in c)
                if I.add(X): nxt.append(X)
        cur = nxt
    return cur

@njit(cache=True)
def reach(n, adj, lim, a, b):
    f = 1 << n
    a[:f] = 0; a[1] = 1
    for w in range(lim):
        for mask in range(1, f, 2):
            l = a[mask]
            if l == 0: continue
            for x in range(1, n):
                if mask >> x & 1 == 0 and l & adj[x] & ((1 << x) - 1): a[mask | 1 << x] |= 1 << x
        if a[f - 1] & adj[0]: return True
        b[:f] = 0
        for mask in range(1, f, 2):
            l = a[mask]
            if l == 0: continue
            for x in range(1, n):
                if mask >> x & 1 == 0 and (l & adj[x]) >> x: b[mask | 1 << x] |= 1 << x
        a, b = b, a
    return False

@njit(cache=True)
def scan(n, adj0, bound, tw, cap):
    a = np.zeros(1 << n, np.int64); b = np.zeros(1 << n, np.int64)
    if not reach(n, adj0, n, a, b): return -1, np.zeros((0, n), np.int64)
    out = np.zeros((cap, n), np.int64); bad = 0
    v = np.arange(n); pos = np.zeros(n, np.int64); adj = np.zeros(n, np.int64)
    while True:
        if v[1] < v[n - 1]:
            for k in range(n): pos[v[k]] = k
            up = down = False
            for k in range(len(tw)):
                if pos[tw[k, 0]] < pos[tw[k, 1]]: up = True
                else: down = True
            if not (up and down):
                for k in range(n):
                    r = 0
                    for x in range(n):
                        if adj0[v[k]] >> x & 1: r |= 1 << pos[x]
                    adj[k] = r
                if not reach(n, adj, bound, a, b):
                    if bad < cap: out[bad] = v
                    bad += 1
        i = n - 2
        while i >= 1 and v[i] > v[i + 1]: i -= 1
        if i < 1: return bad, out[:min(bad, cap)]
        j = n - 1
        while v[j] < v[i]: j -= 1
        t = v[i]; v[i] = v[j]; v[j] = t
        v[i + 1:] = v[i + 1:][::-1].copy()

def one(args):
    n, E, bound, cap = args
    m = [0] * n
    for x, y in E: m[x] |= 1 << y; m[y] |= 1 << x
    tw = []
    for i in range(1, n):
        for j in range(i + 1, n):
            if m[i] & ~(1 << j) == m[j] & ~(1 << i): tw.append((i, j)); break
    adj = np.array([((1 << n) - 1) & ~m[i] & ~(1 << i) for i in range(n)], np.int64)
    bad, out = scan(n, adj, bound, np.array(tw, np.int64).reshape(-1, 2), cap)
    return "nonham" if bad < 0 else f"bad {bad} " + " ".join(",".join(map(str, o)) for o in out)

def orders(graphs, bound, cap):
    jobs = [(G.number_of_nodes(), list(G.edges()), bound, cap) for G in graphs]
    if len(jobs) < 4: return [one(j) for j in jobs]
    with Pool(6) as p: return p.map(one, jobs, chunksize=1 if len(jobs) < 200 else 8)

def classify(N, D, cap=100000, start=None, verbose=True):
    level = start or maximal(N, D)
    seen, fails = Iso(), []
    print(f"N={N} D={D}: {len(level)} maximal M", flush=True)
    while level:
        res = orders(level, D + 1, cap); nxt = []
        nh = sum(r == "nonham" for r in res); wf = 0
        for G, r in zip(level, res):
            go = r == "nonham"
            if not go:
                t = r.split()
                if int(t[1]):
                    wf += 1; best = max((rho(N, G.edges(), [int(x) for x in o.split(",")]) + (o,) for o in t[2:]), key=lambda x: x[0])
                    go = best[0] > D + 1 + 1e-6
                    if go:
                        fails.append((G, best)); print(f"  FAIL m={G.number_of_edges()} rho={Fraction(best[0]).limit_denominator(60)} W-bad={t[1]} Hdeg={sorted(N-1-x for _,x in G.degree())} M={sorted(G.edges())} C={best[2]}", flush=True)
            if go:
                for e in list(G.edges()):
                    X = G.copy(); X.remove_edge(*e)
                    if seen.add(X): nxt.append(X)
        print(f"  level m={level[0].number_of_edges()}: {len(level)} graphs, {nh} nonham, {wf} with bad winding", flush=True)
        level = nxt
    print(f"N={N} D={D}: {len(fails)} failures", flush=True)
    return fails


def is_double_star(G):
    inner = [x for x, d in G.degree() if d > 1]
    return nx.is_tree(G) and len(inner) == 2 and min(G.degree(x) for x in inner) >= 3


def is_spider(G):
    n = G.number_of_nodes()
    if not nx.is_tree(G):
        return False
    u = max(G, key=G.degree)
    legs = [x for x in G if x != u and not G.has_edge(u, x)]
    return G.degree(u) == n - 3 and len(legs) == 2 and not set(G[legs[0]]) & set(G[legs[1]]) and not G.has_edge(*legs)


def theorem(N):
    """Every forest: winding <= 2 for all orders, or double star, or spider."""
    level, seen, total = maximal(N, 1), Iso(), 0
    while level:
        nxt = []
        for G, r in zip(level, orders(level, 2, 1)):
            total += 1
            exceptional = is_double_star(G) or is_spider(G)
            if r == "nonham":
                assert not exceptional
            else:
                assert (int(r.split()[1]) > 0) == exceptional, sorted(G.edges())
            # forests below a tree that passes also pass
            if r == "nonham" or exceptional:
                for e in G.edges():
                    X = G.copy()
                    X.remove_edge(*e)
                    if seen.add(X):
                        nxt.append(X)
        level = nxt
    print(f"N={N}: {total} forests checked; winding > 2 exactly for double stars and the spider", flush=True)


def family():
    for D in range(1, 5):
        for p in range(1, D + 1):
            q = D + 1 - p
            for N in range(2 * D + 4, 13):
                for nA in range(q + 1, N - D - 1 - p):
                    U, W = range(p), range(p, D + 1)
                    A, B = range(D + 1, D + 1 + nA), range(D + 1 + nA, N)
                    M = list(itertools.combinations(range(D + 1), 2)) + [(u, a) for u in U for a in A] + [(w, b) for w in W for b in B]
                    G = nx.Graph(M)
                    assert max(nx.core_number(G).values()) == D and len(B) >= p + 1
                    v = rho(N, M, [*U, *A, *W, *B])[0]
                    assert v >= D + 2 - 1e-6, (D, p, N, nA, v)
            print(f"D={D} p={p}: rho >= D+2 for every split, N <= 12", flush=True)
    # spider: u misses all but x, v; v misses z, x misses z'. Circle: z, x, m, v, z', ..., u, ..., load <= 2 everywhere
    for n in range(7, 13):
        for pu in (1, *range(4, n)):         # u anywhere except between x and v
            circ = ["z", "x", "m", "v", "z'"] + [f"r{i}" for i in range(5, n - 1)]
            arc = circ[4:] + ["z"]          # z' ... z forward
            circ.insert(pu, "u")
            P = {a: i for i, a in enumerate(circ)}
            t = ["v", "u", "x"] + arc[::-1] + ["m"]
            load = [0] * n
            bad = {frozenset(("v", "z")), frozenset(("x", "z'"))} | {frozenset(("u", a)) for a in circ if a not in "uvx"}
            for k in range(n):
                a, b = t[k], t[(k + 1) % n]
                assert frozenset((a, b)) not in bad
                i, j = (P[a], P[b]) if (a, b) in (("v", "u"), ("u", "x"), ("m", "v")) else (P[b], P[a])
                while i != j:
                    load[i] += 1
                    i = (i + 1) % n
            assert sorted(t) == sorted(circ) and max(load) <= 2, (n, pu, load)
    print("spider: explicit tour has load <= 2")


if __name__ == "__main__":
    cmd, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    {"classify": classify, "theorem": theorem, "family": family}[cmd](*a)
