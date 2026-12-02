"""Shared tools: type-I check, generators, exact min-congestion spanning tree in a pool (MILP)."""
import sys, random, itertools
sys.dont_write_bytecode = True
import numpy as np
import networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def cyc_adj(n, i, j):
    return (i - j) % n in (1, n - 1)

def between(a, b, x):
    return (a < x < b) or (b < x < a)

def crosses(a, b, c, d):
    if len({a, b, c, d}) < 4: return False
    return between(a, b, c) != between(a, b, d)

def chords(S, n):
    return [tuple(sorted(e)) for e in S.edges() if not cyc_adj(n, *e)]

def is_type_one(S, n):
    for i in range(n):
        if not S.has_edge(i, (i + 1) % n): return False
    ch = chords(S, n)
    for (a, b) in ch:
        cr = [(c, d) for (c, d) in ch if crosses(a, b, c, d)]
        if len(cr) > 1: return False
        for (c, d) in cr:
            if not ((cyc_adj(n, a, c) and cyc_adj(n, b, d)) or (cyc_adj(n, a, d) and cyc_adj(n, b, c))):
                return False
    return True

def crossed_chords(S, n):
    ch = chords(S, n)
    return [e for e in ch if any(crosses(*e, *f) for f in ch)]

def pool_P0(S, n):
    P = nx.cycle_graph(n)
    P.add_edges_from(crossed_chords(S, n))
    return P

def random_type_one(n, rng, p_cross=0.4, p_keep=0.8, hub_bias=0.5):
    """Random dissection of the polygon 0..n-1; quads with two C-sides get both diagonals with prob p_cross;
    uncrossed chords kept with prob p_keep. hub_bias: prob of fanning from one vertex when splitting."""
    S = nx.cycle_graph(n)
    faces = [list(range(n))]
    done = []
    while faces:
        f = faces.pop()
        if len(f) <= 3: done.append(f); continue
        m = len(f)
        if len(f) == 4: done.append(f); continue
        if rng.random() < hub_bias:
            i = 0 if rng.random() < 0.5 else rng.randrange(m)
            j = (i + rng.randrange(2, m - 1)) % m
        else:
            i = rng.randrange(m); j = (i + rng.randrange(2, m - 1)) % m
        a, b = sorted((i, j))
        f1 = f[a:b + 1]; f2 = f[b:] + f[:a + 1]
        S.add_edge(f[a], f[b]); faces += [f1, f2]
    for f in done:
        if len(f) == 4 and rng.random() < p_cross:
            a, b, c, d = f
            # need two opposite sides to be C-edges
            if (cyc_adj(n, a, b) and cyc_adj(n, c, d)) or (cyc_adj(n, b, c) and cyc_adj(n, d, a)):
                S.add_edge(a, c); S.add_edge(b, d)
    # drop some uncrossed chords
    X = set(crossed_chords(S, n))
    for e in chords(S, n):
        if e not in X and rng.random() > p_keep: S.remove_edge(*e)
    assert is_type_one(S, n)
    return S

def tree_path_edges(T):
    """dict (u,v)->set of T-edge indices on T-path; T-edges indexed."""
    tedges = [tuple(sorted(e)) for e in T.edges()]
    idx = {e: i for i, e in enumerate(tedges)}
    par = {}; root = next(iter(T.nodes())); order = [root]; par[root] = None
    depth = {root: 0}
    for u in order:
        for v in T[u]:
            if v not in par: par[v] = u; depth[v] = depth[u] + 1; order.append(v)
    def path(u, v):
        s = set()
        while u != v:
            if depth[u] >= depth[v]:
                s.add(idx[tuple(sorted((u, par[u])))]); u = par[u]
            else:
                s.add(idx[tuple(sorted((v, par[v])))]); v = par[v]
        return s
    return tedges, path

def congestion(T, W):
    tedges, path = tree_path_edges(T)
    load = [0] * len(tedges)
    for u, v in W.edges():
        for i in path(u, v): load[i] += 1
    return max(load)

def best_W(T, P, nodes, want_tree=False):
    """Exact min over spanning trees W of P of T-congestion. MILP with single-commodity flow."""
    nodes = list(nodes); n = len(nodes); pos = {v: i for i, v in enumerate(nodes)}
    pe = [tuple(e) for e in P.edges()]; m = len(pe)
    tedges, path = tree_path_edges(T)
    # vars: x_e (m), f_e+ (m), f_e- (m), k
    nv = 3 * m + 1
    c = np.zeros(nv); c[-1] = 1
    rows = []; lb = []; ub = []
    A = lil_matrix((1 + n - 1 + 2 * m + len(tedges), nv))
    r = 0
    for e in range(m): A[r, e] = 1
    lb.append(n - 1); ub.append(n - 1); r += 1
    root = 0
    for v in range(1, n):
        for e, (a, b) in enumerate(pe):
            # f+ goes a->b
            if pos[b] == v: A[r, m + e] += 1; A[r, 2 * m + e] -= 1
            if pos[a] == v: A[r, m + e] -= 1; A[r, 2 * m + e] += 1
        lb.append(1); ub.append(1); r += 1
    for e in range(m):
        A[r, m + e] = 1; A[r, e] = -(n - 1); lb.append(-np.inf); ub.append(0); r += 1
        A[r, 2 * m + e] = 1; A[r, e] = -(n - 1); lb.append(-np.inf); ub.append(0); r += 1
    loads = [[] for _ in tedges]
    for e, (a, b) in enumerate(pe):
        for i in path(a, b): loads[i].append(e)
    for i in range(len(tedges)):
        for e in loads[i]: A[r, e] = 1
        A[r, -1] = -1; lb.append(-np.inf); ub.append(0); r += 1
    integ = np.zeros(nv); integ[:m] = 1
    bnd = Bounds(np.zeros(nv), np.r_[np.ones(m), np.full(2 * m, n - 1), [n]])
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lb, ub), integrality=integ, bounds=bnd,
               options={"time_limit": 60})
    if res.x is None: return None
    k = int(round(res.x[-1]))
    if want_tree:
        W = nx.Graph(); W.add_nodes_from(nodes)
        W.add_edges_from(pe[e] for e in range(m) if res.x[e] > 0.5)
        return k, W
    return k

def random_tree(S, rng):
    H = S.copy()
    for (u, v) in H.edges(): H[u][v]['w'] = rng.random()
    return nx.minimum_spanning_tree(H, weight='w')

def star_biased_tree(S, rng, hubs):
    H = S.copy()
    for (u, v) in H.edges():
        H[u][v]['w'] = rng.random() * (0.1 if (u in hubs or v in hubs) else 1.0)
    return nx.minimum_spanning_tree(H, weight='w')

def climb(S, P, T, iters, rng, score=None):
    if score is None: score = lambda T: best_W(T, P, S.nodes())
    best = score(T); E = list(S.edges())
    for _ in range(iters):
        a, b = rng.choice(E)
        if T.has_edge(a, b): continue
        p = nx.shortest_path(T, a, b); i = rng.randrange(len(p) - 1)
        T2 = T.copy(); T2.remove_edge(p[i], p[i + 1]); T2.add_edge(a, b)
        s = score(T2)
        if s >= best: T, best = T2, s
    return best, T

def strip_graph(cells, rng=None, ears=0, ear_cells=None):
    """Ladder polygon. Rails p (indices 0..) and q. cells: list of ('X',) crossed quad, ('P',r) hub on p and q
    advances r, ('Q',r) hub on q and p advances r, ('R',) plain rung step (square, no diagonals).
    Returns (S, n) relabelled to the reference cycle p_0..p_a, q_b..q_0 as 0..n-1, type-I."""
    G = nx.Graph(); i = j = 0
    G.add_edge(('p', 0), ('q', 0))
    xq = set()
    for c in cells:
        if c[0] == 'X':
            G.add_edge(('p', i), ('p', i + 1)); G.add_edge(('q', j), ('q', j + 1))
            G.add_edge(('p', i), ('q', j + 1)); G.add_edge(('q', j), ('p', i + 1))
            xq |= {(('p', i), ('p', i + 1)), (('q', j), ('q', j + 1))}
            i += 1; j += 1
        elif c[0] == 'R':
            G.add_edge(('p', i), ('p', i + 1)); G.add_edge(('q', j), ('q', j + 1)); G.add_edge(('p', i + 1), ('q', j + 1))
            i += 1; j += 1
        elif c[0] == 'P':
            for s in range(c[1]): G.add_edge(('q', j + s), ('q', j + s + 1)); G.add_edge(('p', i), ('q', j + s + 1))
            j += c[1]
        elif c[0] == 'Q':
            for s in range(c[1]): G.add_edge(('p', i + s), ('p', i + s + 1)); G.add_edge(('q', j), ('p', i + s + 1))
            i += c[1]
    G.add_edge(('p', i), ('q', j))
    order = [('p', s) for s in range(i + 1)] + [('q', s) for s in range(j, -1, -1)]
    lab = {v: k for k, v in enumerate(order)}
    S = nx.relabel_nodes(G, lab); n = len(order)
    xc = {tuple(sorted((lab[a], lab[b]))) for a, b in xq}
    # ears: replace a cycle edge not in a crossed quad by a sub-strip
    for _ in range(ears):
        cand = [(k, (k + 1) % n) for k in range(n) if tuple(sorted((k, (k + 1) % n))) not in xc]
        if not cand: break
        u, v = rng.choice(cand)
        sub_cells = ear_cells(rng)
        E, m = strip_graph(sub_cells)
        # E has cycle 0..m-1; glue E's edge (m-1,0) onto (u,v): E's 0 -> v, m-1 -> u? keep cyclic order
        # new cycle: 0..u, then E's interior 1..m-2 (reversed as needed), then v..
        newS = nx.Graph()
        # relabel S: insert m-2 vertices after u
        def rl(x):
            return x if x <= u else x + (m - 2)
        if v != (u + 1) % n: continue
        for a, b in S.edges(): newS.add_edge(rl(a), rl(b))
        def el(x):
            if x == 0: return u
            if x == m - 1: return rl(v) if v != 0 else 0
            return u + x
        for a, b in E.edges(): newS.add_edge(el(a), el(b))
        # cycle edge u->u+1 must now exist; it does via E's path 0-1; remove nothing (uv stays as chord)
        xc = {tuple(sorted((rl(a), rl(b)))) for a, b in xc} | \
             {tuple(sorted((el(a), el(b)))) for a, b in E.edges() if cyc_adj(m, a, b) and (a, b) != (0, m - 1) and (b, a) != (0, m - 1)}
        S = newS; n = n + m - 2
    assert is_type_one(S, n), "not type-I"
    return S, n

def random_cells(rng, length, maxfan=6):
    out = []
    for _ in range(length):
        r = rng.random()
        if r < 0.45: out.append(('X',))
        elif r < 0.65: out.append(('P', rng.randint(2, maxfan)))
        elif r < 0.85: out.append(('Q', rng.randint(2, maxfan)))
        else: out.append(('R',))
    return out

def crossed_quads(S, n):
    """List of (a,c,b,d): C-edges ac, bd; crossed chords ab, cd."""
    ch = chords(S, n); out = []; seen = set()
    for (a, b) in ch:
        for (c, d) in ch:
            if (a, b) < (c, d) and crosses(a, b, c, d):
                if cyc_adj(n, a, c) and cyc_adj(n, b, d): out.append((a, c, b, d))
                else: out.append((a, d, b, c))
    return out

def quartet(T, a, b, c, d, dist=None):
    """Return the T-quartet split of {a,b,c,d} as frozenset pair, or None (star)."""
    D = dist if dist is not None else (lambda x, y: nx.shortest_path_length(T, x, y))
    s1 = D(a, b) + D(c, d); s2 = D(a, c) + D(b, d); s3 = D(a, d) + D(b, c)
    m = min(s1, s2, s3)
    if [s1, s2, s3].count(m) > 1: return None
    return 'ab|cd' if s1 == m else ('ac|bd' if s2 == m else 'ad|bc')

def twisted_factor(S, n, T, dist=None):
    F = nx.cycle_graph(n); tw = []
    for (a, c, b, d) in crossed_quads(S, n):
        if quartet(T, a, b, c, d, dist) == 'ab|cd':
            F.remove_edge(a, c); F.remove_edge(b, d); F.add_edge(a, b); F.add_edge(c, d); tw.append((a, c, b, d))
    return F, tw
