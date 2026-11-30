"""Test the two inequalities behind rho_k <= 2k (GAP_BOUND.md) on adversarial metrics.

(R) sum over u of r_j(u) <= j * C_min, with r_j(u) the distance to the j-th nearest vertex.
(E) every tour T in G'_k has w(T) <= C_min + sum over u of (r_k(u) + r_{k-1}(u)).

G'_k comes from MILP with a lazily enforced tour constraint; tours in it are enumerated.
Usage: python linear_bound_check.py [instances]
"""
import itertools
import random
import sys

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def metric(n, rng):
    kind = rng.randrange(4)
    W = np.zeros((n, n))
    if kind == 0:                       # 1-2 metric
        p = rng.random()
        f = lambda i, j: 1 + (rng.random() < p)
    elif kind == 1:                     # clusters at two scales
        c = [rng.randrange(rng.randint(2, 4)) for _ in range(n)]
        f = lambda i, j: rng.randint(1, 2) if c[i] == c[j] else rng.randint(20, 22)
    elif kind == 2:                     # points on a line, heavy-tailed gaps
        x = np.cumsum([2 ** rng.randrange(8) for _ in range(n)])
        f = lambda i, j: abs(int(x[i] - x[j]))
    else:                               # arbitrary, closed under shortest paths
        f = lambda i, j: 2 ** rng.randrange(9)
    for i, j in itertools.combinations(range(n), 2):
        W[i, j] = W[j, i] = f(i, j)
    for m in range(n):
        W = np.minimum(W, W[:, m:m + 1] + W[m:m + 1, :])
    return W


def optimal_tour(W):
    n = len(W)
    D = {(1 << j, j): W[0, j] for j in range(1, n)}
    for size in range(2, n):
        for S in itertools.combinations(range(1, n), size):
            m = sum(1 << v for v in S)
            for j in S:
                D[m, j] = min(D[m ^ (1 << j), i] + W[i, j] for i in S if i != j)
    return min(D[(1 << n) - 2, j] + W[j, 0] for j in range(1, n))


def tours_in(n, adj):
    """(min, max) weight helper: yields every Hamiltonian cycle as a vertex list."""
    path, used = [0], {0}

    def go():
        if len(path) == n:
            if 0 in adj[path[-1]] and path[1] < path[-1]:
                yield list(path)
            return
        for v in adj[path[-1]]:
            if v not in used:
                path.append(v)
                used.add(v)
                yield from go()
                path.pop()
                used.remove(v)
    yield from go()


def gk(W, k):
    n = len(W)
    edges = list(itertools.combinations(range(n), 2))
    cost = np.array([W[e] for e in edges])
    cons = [LinearConstraint(np.array([[float(v in e) for e in edges] for v in range(n)]), k, np.inf)]
    while True:
        r = milp(cost, constraints=cons, integrality=np.ones(len(edges)), bounds=Bounds(0, 1),
                 options={"mip_rel_gap": 0})
        assert r.status == 0
        x = r.x > .5
        adj = [set() for _ in range(n)]
        for e, b in zip(edges, x):
            if b:
                adj[e[0]].add(e[1])
                adj[e[1]].add(e[0])
        if next(tours_in(n, adj), None):
            return adj
        cons.append(LinearConstraint((~x)[None, :].astype(float), 1, np.inf))  # need another edge


if __name__ == "__main__":
    total = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = random.Random(5)
    worstR = worstE = worst = 0
    for it in range(total):
        n = rng.randint(6, 10)
        W = metric(n, rng)
        c = optimal_tour(W)
        r = np.sort(W, axis=1)          # r[u, j] = r_j(u)
        for j in range(1, n):
            q = r[:, j].sum() / (j * c)
            assert q <= 1 + 1e-9, (W, j)
            worstR = max(worstR, q)
        k = rng.randint(3, min(6, n - 2))
        adj = gk(W, k)
        for t in itertools.islice(tours_in(n, adj), 20000):
            w = sum(W[t[i], t[(i + 1) % n]] for i in range(n))
            q = w / (c + r[:, k].sum() + r[:, k - 1].sum())
            assert q <= 1 + 1e-9, (W, k, t)
            worstE, worst = max(worstE, q), max(worst, w / c / k)
    print(f"{total} instances, no violation. Tightest: (R) {worstR:.3f}, (E) {worstE:.3f}; "
          f"largest w(T)/(k*C_min) over any tour T in G'_k: {worst:.3f}")
