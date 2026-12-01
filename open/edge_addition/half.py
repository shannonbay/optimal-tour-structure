"""Conjecture B of UNIVERSAL.md (f(C) = k(C)/2) as a flow problem, solved exactly.

Usage: python half.py search SECONDS | dominate SECONDS
For a connected even multigraph M (the optimal closed walk) the largest d_M(C)/w(M) over weights w is, by LP
duality, the least load with which the steps of C can be routed fractionally in M. The conjecture says it is at
most k/2, where k is the largest crossing of a bond of M by C.
"""
import random
import sys
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def load(n, E, C):
    """max d(C) with total weight 1: distances d[s][v] from every vertex s, weights w."""
    m, steps = len(E), list(zip(C, C[1:] + C[:1]))
    src = sorted({s for s, _ in steps})
    var = lambda s, v: m + src.index(s) * n + v
    tot = m + len(src) * n
    A = lil_matrix((2 * m * len(src), tot))
    r = 0
    for s in src:
        for i, (a, b) in enumerate(E):
            for x, y in ((a, b), (b, a)):
                A[r, var(s, y)], A[r, var(s, x)], A[r, i] = 1, -1, -1
                r += 1
    c = np.zeros(tot)
    for s, t in steps:
        c[var(s, t)] -= 1
    eq = np.zeros((1, tot))
    eq[0, :m] = 1
    bounds = [(0, None)] * m + [(0, 0) if v == s else (0, 99) for s in src for v in range(n)]
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(r), A_eq=eq, b_eq=[1], bounds=bounds, method="highs")
    return -res.fun, res.x[:m]


def bond_k(n, E, C):
    nb = [0] * n
    for a, b in E:
        nb[a] |= 1 << b
        nb[b] |= 1 << a

    def conn(m):
        seen = new = m & -m
        while new:
            out, x = 0, new
            while x:
                out |= nb[(x & -x).bit_length() - 1]
                x &= x - 1
            new = out & m & ~seen
            seen |= new
        return seen == m
    full, best = (1 << n) - 1, 0
    for m in range(2, full, 2):
        if conn(m) and conn(full ^ m):
            best = max(best, sum((m >> a & 1) != (m >> b & 1) for a, b in zip(C, C[1:] + C[:1])))
    return best


def even_multigraph(n, rng, thin):
    """Random connected even multigraph; if thin, no cycle can be dropped."""
    T = [(v, rng.randrange(max(0, v - rng.choice((1, 2, 9))), v)) for v in range(1, n)]
    extra = [tuple(rng.sample(range(n), 2)) for _ in range(rng.randint(0, n))]
    E = T + extra
    deg = [0] * n
    for a, b in E:
        deg[a] += 1
        deg[b] += 1
    odd = [v for v in range(n) if deg[v] % 2]
    rng.shuffle(odd)
    E += list(zip(odd[::2], odd[1::2]))
    if thin:
        while True:
            G = nx.MultiGraph()
            G.add_nodes_from(range(n))
            for i, (a, b) in enumerate(E):
                G.add_edge(a, b, key=i)
            tree = {k for *_, k in nx.minimum_spanning_edges(G, keys=True, data=False)}
            H = nx.MultiGraph()
            for i, (a, b) in enumerate(E):
                if i not in tree:
                    H.add_edge(a, b, key=i)
            try:
                cyc = {k for _, _, k, *_ in nx.find_cycle(H)}
            except nx.NetworkXNoCycle:
                return E
            E = [e for i, e in enumerate(E) if i not in cyc]
    return E


def search(seconds):
    rng, end, count, top, worst = random.Random(11), time.time() + seconds, 0, {}, 0
    while time.time() < end:
        n = rng.randint(4, 9)
        E = even_multigraph(n, rng, rng.random() < .7)
        C = rng.sample(range(n), n)
        best = None
        for _ in range(12):          # climb towards a large ratio load / (k/2)
            i, j = sorted(rng.sample(range(n + 1), 2))
            D = C[:i] + C[i:j][::-1] + C[j:]
            k = bond_k(n, E, D)
            val = load(n, E, D)[0] / (k / 2)
            count += 1
            if best is None or val >= best:
                best, C = val, D
            top[k] = max(top.get(k, 0), val)
            if val > worst + 1e-7:
                worst = val
                print(f"N = {n}, k = {k}: load / (k/2) = {val:.5f}, M = {E}, C = {D}", flush=True)
            if val > 1 + 1e-6:
                print("COUNTEREXAMPLE")
                return
    print(count, "pairs (M, C); largest load / (k/2) by k:", {k: round(v, 4) for k, v in sorted(top.items())})


def bonds(n, E):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    out = []
    for m in range(2, (1 << n) - 1, 2):
        A = [v for v in range(n) if m >> v & 1]
        if nx.is_connected(G.subgraph(A)) and nx.is_connected(G.subgraph(set(range(n)) - set(A))):
            out.append([m >> v & 1 for v in range(n)])
    return np.array(out)


def dominate(seconds):
    """Least total mass of bonds whose cut metric is at least d_M, divided by w(M)/2. Weights climb to the worst."""
    rng, end, count, worst = random.Random(12), time.time() + seconds, 0, 0
    while time.time() < end:
        if rng.random() < .4:                     # several ears between a few vertices
            core = rng.randint(2, 3)
            E, n = [], core
            pairs = [tuple(rng.sample(range(core), 2)) for _ in range(rng.randint(3, 4))]
            for a, b in pairs:
                path = [a, *range(n, n + rng.randint(0, 2)), b]
                n += len(path) - 2
                E += list(zip(path, path[1:]))
            deg = [0] * n
            for a, b in E:
                deg[a] += 1
                deg[b] += 1
            odd = [v for v in range(n) if deg[v] % 2]
            E += list(zip(odd[::2], odd[1::2]))
            G = nx.Graph(E)
            if len(G) < n or not nx.is_connected(G) or not 4 <= n <= 9:
                continue
        else:
            n = rng.randint(4, 8)
            E = even_multigraph(n, rng, rng.random() < .7)
        B = bonds(n, E)
        iu, ju = np.triu_indices(n, 1)
        S = (B[:, iu] != B[:, ju]).astype(float)
        w, best = [rng.choice((1, 1, 2, 3)) for _ in E], -1
        for _ in range(25):
            u = [max(0, x + rng.choice((0, 0, 0, 1, -1, .5))) for x in w]
            if sum(u) == 0:
                continue
            D = np.full((n, n), 1e6)
            np.fill_diagonal(D, 0)
            for (a, b), x in zip(E, u):
                D[a, b] = D[b, a] = min(D[a, b], x)
            for m in range(n):
                D = np.minimum(D, D[:, m:m + 1] + D[m:m + 1, :])
            res = linprog(np.ones(len(B)), A_ub=-S.T, b_ub=-D[iu, ju], method="highs")
            val = res.fun / (sum(u) / 2)
            count += 1
            if val >= best:
                best, w = val, u
            if val > worst + 1e-7:
                worst = val
                print(f"N = {n}: mass / (w/2) = {val:.5f}, M = {E}, w = {u}", flush=True)
            if val > 1 + 1e-6:
                print("the stronger statement is FALSE")
                return
    print(count, "weighted even graphs; largest mass / (w/2):", round(worst, 6))


if __name__ == "__main__":
    {"search": search, "dominate": dominate}[sys.argv[1]](float(sys.argv[2]))
