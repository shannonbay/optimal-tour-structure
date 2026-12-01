"""Cliques joined through universal vertices (GOOD_START.md): c hubs adjacent to everything, and the other
vertices split into c cliques.

Usage: python good_start.py tours    the tour of the proof has winding number <= c+1, for random orders
       python good_start.py exact    ratio of small cases by the cut-game LP
"""
import os
import random
import sys

import networkx as nx


def graph(n, c, sizes=None):
    """Vertices 0..c-1 are hubs. Returns the graph and the list of cliques."""
    sizes = sizes or [(n - c) // c + (i < (n - c) % c) for i in range(c)]
    G, at, cliques = nx.Graph(), c, []
    G.add_nodes_from(range(n))
    G.add_edges_from((h, v) for h in range(c) for v in range(n) if v != h)
    for k in sizes:
        cliques.append(list(range(at, at + k)))
        G.add_edges_from((a, b) for a in cliques[-1] for b in cliques[-1] if a < b)
        at += k
    return G, cliques


def tours():
    rng = random.Random(28)
    for _ in range(20000):
        c = rng.randint(2, 6)
        cuts = sorted(rng.sample(range(1, rng.randint(2 * c, 30)), c - 1))
        sizes = [b - a for a, b in zip([0] + cuts, cuts + [cuts[-1] + rng.randint(1, 5)])]
        n = c + sum(sizes)
        G, cliques = graph(n, c, sizes)
        pos = dict(zip(G, rng.sample(range(n), n)))
        hubs = sorted(range(c), key=pos.get)
        T = []
        for h, K in zip(hubs, cliques):
            T += [h] + sorted(K, key=lambda v: (pos[v] - pos[h]) % n)
        assert sorted(T) == list(range(n))
        assert all(G.has_edge(a, b) for a, b in zip(T, T[1:] + T[:1]))
        assert sum(pos[a] > pos[b] for a, b in zip(T, T[1:] + T[:1])) <= c + 1
    print("20000 random orders: the tour has winding number <= c+1")


def exact():
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tour_blocking"))
    from blocking_lp import Solver, frac
    for n in range(4, 9):
        S = Solver(n)
        for c in range(2, n // 2 + 1):
            G, cliques = graph(n, c)
            print(f"N={n} c={c} cliques {[len(K) for K in cliques]}: rho={frac(S.rho(G)[0])}", flush=True)


if __name__ == "__main__":
    {"tours": tours, "exact": exact}[sys.argv[1]]()
