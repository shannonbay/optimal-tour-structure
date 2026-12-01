"""Orders of the vertices that cross every bond of S few times (UNIVERSAL.md).

Usage: python bonds.py small | families | factor
A bond is a cut with both sides connected. k(S) is the least, over cyclic orders, of the largest number of
crossings of a bond. t(S) is the largest t such that S has a K(2, t) minor.
"""
import itertools
import random
import sys
import time

import networkx as nx
import numpy as np

from universal import held_karp, k2t


def bonds(S):
    """Vertex sets (as 0/1 rows, vertex 0 on side 0) of all bonds."""
    V = list(S)
    n = len(V)
    idx = {v: i for i, v in enumerate(V)}
    nb = [sum(1 << idx[y] for y in S[x]) for x in V]

    def conn(m):
        seen = new = m & -m
        while new:
            out = 0
            while new:
                x = new & -new
                out |= nb[x.bit_length() - 1]
                new ^= x
            new = out & m & ~seen
            seen |= new
        return seen == m
    full = (1 << n) - 1
    return np.array([[m >> i & 1 for i in range(n)] for m in range(2, full + 1, 2) if conn(m) and conn(full ^ m)], dtype=np.int8)


ORDERS = {}


def orders(n):
    if n not in ORDERS:
        ORDERS[n] = np.array([(0, *p) for p in itertools.permutations(range(1, n)) if p[0] < p[-1]])
    return ORDERS[n]


def k_exact(S):
    B, P = bonds(S), orders(len(S))
    worst = np.zeros(len(P), dtype=int)
    for b in B:
        c = b[P]
        worst = np.maximum(worst, (c != np.roll(c, -1, axis=1)).sum(axis=1))
    return int(worst.min())


def k_search(S, rng, seconds):
    """Upper bound by local search with segment reversals and moves."""
    B, n, best = bonds(S), len(S), 99
    end = time.time() + seconds

    def val(o):
        c = B[:, o]
        x = (c != np.roll(c, -1, axis=1)).sum(axis=1)
        return int(x.max()), int((x == x.max()).sum())
    while time.time() < end:
        o = list(range(n))
        rng.shuffle(o)
        cur = val(o)
        stuck = 0
        while stuck < 300 and time.time() < end:
            i, j = sorted(rng.sample(range(n + 1), 2))
            p = o[:i] + o[i:j][::-1] + o[j:]
            if rng.random() < .5:
                q = o[:]
                x = q.pop(rng.randrange(n))
                q.insert(rng.randrange(n), x)
                p = q
            v = val(p)
            stuck = 0 if v < cur else stuck + 1
            if v <= cur:
                o, cur = p, v
        best = min(best, cur[0])
    return best


def small():
    from networkx.generators.atlas import graph_atlas_g
    table = {}
    for S in graph_atlas_g():
        if len(S) >= 4 and nx.is_connected(S):
            key = (k2t(S), k_exact(S))
            table[key] = table.get(key, 0) + 1
    print("connected graphs with 4 to 7 vertices, (t, k): number", dict(sorted(table.items())))


def families():
    rng = random.Random(8)
    def wheel(b):
        return nx.wheel_graph(b + 1)
    def two(b):
        S = nx.Graph()
        for k in (0, 1):
            for i in range(b):
                S.add_edge((k, i), (k, (i + 1) % b))
                S.add_edge((k, i), "v")
        return S
    fams = [("ladder", nx.ladder_graph, (4, 5, 6, 7)), ("circular ladder", nx.circular_ladder_graph, (4, 5, 6, 7)),
            ("Moebius ladder", lambda m: nx.circulant_graph(2 * m, [1, m]), (4, 5, 6, 7)), ("wheel", wheel, (6, 8, 10, 12)),
            ("two wheels", two, (4, 5, 6)), ("cycle squared", lambda n: nx.circulant_graph(n, [1, 2]), (7, 9, 11, 13)),
            ("grid 3 x m", lambda m: nx.grid_2d_graph(3, m), (3, 4, 5)), ("K(2,n)", lambda n: nx.complete_bipartite_graph(2, n), (4, 6, 8, 10))]
    for name, f, sizes in fams:
        out = []
        for m in sizes:
            S = nx.convert_node_labels_to_integers(f(m))
            out.append((len(S), k2t(S) if len(S) <= 9 else "-", k_search(S, rng, 12)))
        print(name, "(N, t, upper bound on k):", out, flush=True)


def factor():
    """Worst sampled length(C) / opt for an order C with fewest crossings, compared with k/2 and k."""
    from networkx.generators.atlas import graph_atlas_g
    rng, worst, over = random.Random(9), {}, []
    G = [S for S in graph_atlas_g() if len(S) >= 4 and nx.is_connected(S)]
    for S in rng.sample(G, 300):
        n, B, P = len(S), bonds(S), orders(len(S))
        c = B[:, P]
        x = (c != np.roll(c, -1, axis=2)).sum(axis=2).max(axis=0)
        C, k = P[x.argmin()], int(x.min())
        E = list(S.edges)
        for it in range(120):
            if it % 2:
                b = B[rng.randrange(len(B))]          # a bond with weight 1, perturbed
                W = {(a, e): (1 if b[a] != b[e] else 0) + rng.choice((0, 0, 1)) for a, e in E}
            else:
                W = {e: rng.choice((0, 1, 1, 2, 5)) for e in E}
            D = np.full((n, n), 999)
            np.fill_diagonal(D, 0)
            for (a, e), w in W.items():
                D[a, e] = D[e, a] = w
            for m in range(n):
                D = np.minimum(D, D[:, m:m + 1] + D[m:m + 1, :])
            opt = D[P, np.roll(P, -1, axis=1)].sum(axis=1).min()
            L = D[C, np.roll(C, -1)].sum()
            assert L <= k * opt
            if opt:
                r = L / opt
                worst[k] = max(worst.get(k, 0), r)
                if r > k / 2 + 1e-9:
                    over.append((round(float(r), 3), k, E, W))
    print("300 graphs: worst sampled ratio by k:", {k: round(float(r), 3) for k, r in sorted(worst.items())},
          "; samples above k/2:", len(over), over[:1])


if __name__ == "__main__":
    {"small": small, "families": families, "factor": factor}[sys.argv[1]]()
