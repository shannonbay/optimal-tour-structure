"""Uniquely Hamiltonian supergraphs and Held-Karp-certified edge sets (issue #21, TOUR_BLOCKING.md).

Usage: python safe_edges.py unique      extremal construction, and all graphs with N <= 7
       python safe_edges.py certify     largest safe and largest certified edge set, N = 8
"""
import itertools
import random
import sys

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp


def ham_cycles(G, limit=2):
    """Number of Hamiltonian cycles, stopping early once limit are found."""
    s = min(G, key=G.degree)
    count = 0

    def go(path, used):
        nonlocal count
        if count >= 2 * limit:
            return
        if len(path) == len(G):
            count += G.has_edge(path[-1], s)
            return
        for v in G[path[-1]]:
            if v not in used:
                go(path + [v], used | {v})
    go([s], {s})
    return count // 2


def extremal(n):
    """Clique a_1..a_p, p = ceil(n/2); independent b_1..b_k, k = floor(n/2).
    b_1 ~ a_1; b_i ~ a_2..a_{i+1}; and b_k ~ a_1 if n is even."""
    k, p = n // 2, (n + 1) // 2
    G = nx.complete_graph([("a", i) for i in range(1, p + 1)])
    G.add_edge(("b", 1), ("a", 1))
    for i in range(1, k + 1):
        G.add_edges_from((("b", i), ("a", j)) for j in range(2, min(i + 1, p) + 1))
    if n % 2 == 0:
        G.add_edge(("b", k), ("a", 1))
    return G


def unique():
    for n in range(4, 15):
        G = extremal(n)
        print(f"N={n}: edges {G.number_of_edges()}, floor(N^2/4)+1 = {n * n // 4 + 1}, "
              f"Hamiltonian cycles (stops at 2): {ham_cycles(G)}")
    best = {}
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n >= 4 and G.number_of_edges() >= n and min(dict(G.degree()).values()) >= 2 and ham_cycles(G) == 1:
            e, d = best.get(n, (0, 0))
            best[n] = max(e, G.number_of_edges()), max(d, min(dict(G.degree()).values()))
    print("exhaustive, N -> (max edges, max min degree):", best)


def certify(n=8, trials=10, kinds=("euclidean", "shortest-path", "one-two"), ranks=(0, 10, 100)):
    E = list(itertools.combinations(range(n), 2))
    idx = {frozenset(e): i for i, e in enumerate(E)}
    orders = [(0,) + p for p in itertools.permutations(range(1, n)) if p[0] < p[-1]]
    X = np.zeros((len(orders), len(E)))
    for r, t in enumerate(orders):
        X[r, [idx[frozenset((t[i], t[(i + 1) % n]))] for i in range(n)]] = 1
    star = np.array([[v in e for e in E] for v in range(n)], float)
    sub = np.array([[len(set(e) & S) == 1 for e in E]
                    for s in range(2, n // 2 + 1) for S in map(set, itertools.combinations(range(n), s))], float)

    def min_removed(w, c, certified):
        """Fewest edges outside c whose removal makes c optimal, over tours or over the subtour LP."""
        cuts = []
        while True:
            z = np.zeros(len(E))
            if cuts:
                r = milp(np.ones(len(E)), constraints=LinearConstraint(np.array(cuts), 1, np.inf),
                         bounds=Bounds(0, 1 - c), integrality=np.ones(len(E)))
                assert r.success
                z = np.round(r.x)
            if certified:
                r = linprog(w, A_ub=-sub, b_ub=-2 * np.ones(len(sub)), A_eq=star, b_eq=2 * np.ones(n),
                            bounds=np.column_stack([np.zeros(len(E)), 1 - z]), method="highs")
                assert r.status == 0
                x, val = r.x, r.fun
            else:
                i = np.argmin(np.where(X @ z == 0, X @ w, np.inf))
                x, val = X[i], X[i] @ w
            if val > w @ c - 1e-7:
                return int(z.sum())
            cuts.append(((x > 1e-9) & (c == 0)).astype(float))

    rng = random.Random(21)
    total = len(E) - n
    print(f"each row: mean w(C0)/opt, then mean number of the {total} other edges that are safe / certified, "
          f"and trials where the two differ")
    for kind in kinds:
        rows = {r: [] for r in ranks}
        for _ in range(trials):
            P = [(rng.random(), rng.random()) for _ in range(n)]
            if kind == "euclidean":
                D = np.array([[np.hypot(p[0] - q[0], p[1] - q[1]) for q in P] for p in P])
            elif kind == "shortest-path":
                D = np.array([[0 if i == j else rng.random() for j in range(n)] for i in range(n)])
                D = np.minimum(D, D.T)
                for k in range(n):
                    D = np.minimum(D, D[:, k:k + 1] + D[k:k + 1])
            elif kind == "prism":  # subtour LP value 9/2, optimal tour 5
                P = nx.Graph()
                P.add_weighted_edges_from([(u, v, 1) for u, v in ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))])
                P.add_weighted_edges_from([(i, i + 3, .5) for i in range(3)])
                dist = dict(nx.all_pairs_dijkstra_path_length(P))
                D = np.array([[dist[i][j] for j in range(n)] for i in range(n)])
            else:
                D = np.array([[1 if rng.random() < .4 else 2 for _ in range(n)] for _ in range(n)])
            w = np.array([D[e] for e in E], float)
            L = X @ w
            order = np.argsort(L, kind="stable")
            for rank in rows:
                i = order[rank]
                rows[rank].append((L[i] / L[order[0]], total - min_removed(w, X[i], False),
                                   total - min_removed(w, X[i], True)))
        for rank, r in rows.items():
            q, s, c = np.mean(r, axis=0)
            print(f"{kind}, {rank} tours ranked before C0: {q:.3f} | {s:.1f} / {c:.1f} | "
                  f"{sum(x[1] != x[2] for x in r)}/{trials}", flush=True)


if __name__ == "__main__":
    {"unique": unique, "certify": certify}[sys.argv[1]]()
    if sys.argv[1] == "certify":
        certify(6, 1, ("prism",), tuple(range(10)))
