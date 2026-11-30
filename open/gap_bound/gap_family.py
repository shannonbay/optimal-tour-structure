"""Metric instances where the best tour inside G'_k costs almost (k-1) * C_min.

Construction and proof: GAP_BOUND.md. Usage: python gap_family.py   (needs scipy)

Checks use solvers rather than the proof: MILP for G'_k and its uniqueness, MILP with lazy
subtour cuts for the best tour in K_N and the best tour in F.
"""
import itertools

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def E(a, b):
    return (a, b) if a < b else (b, a)


def part(m, k):
    """Harary-type graph on 0..m-1: contains the cycle, min degree k, ceil(km/2) edges."""
    H = {E(i, (i + d) % m) for i in range(m) for d in range(1, k // 2 + 1)}
    if k % 2:
        H |= {E(i, i + m // 2) for i in range(m // 2)}
        if m % 2:
            H.add(E(m // 2, m - 1))
    return H


def build(n, k, D=1000):
    """Weights: 1 / 2 inside groups and D / D+1 across, the cheaper value on edges of F."""
    s = k - 1
    sizes = [k + 1] * (s - 1)
    sizes.append(n - s - sum(sizes))
    assert k >= 3 and sizes[-1] >= k + 1
    F = {E(a, b) for a, b in itertools.combinations(range(s), 2)}
    off = s
    for i, m in enumerate(sizes):
        H = part(m, k) - {E(0, 1)}                       # cycle edge removed: path 1..0 remains
        F |= {E(off + a, off + b) for a, b in H}
        F |= {E(i, off), E((i + 1) % s, off + 1)}        # long edges to two different S-vertices
        off += m
    W = {}
    for a, b in itertools.combinations(range(n), 2):
        W[a, b] = (D if a < s <= b else 1) + (0 if (a, b) in F else 1)
    return W, F


def is_metric(n, W):
    return all(W[E(a, c)] <= W[E(a, b)] + W[E(b, c)]
               for a, b, c in itertools.permutations(range(n), 3) if a < c)


def best_tour(n, W, allowed):
    edges = sorted(allowed)
    cost = np.array([W[e] for e in edges], float)
    A = np.array([[float(v in e) for e in edges] for v in range(n)])
    cons = [LinearConstraint(A, 2, 2)]
    while True:
        r = milp(cost, constraints=cons, integrality=np.ones(len(edges)), bounds=Bounds(0, 1),
                 options={"mip_rel_gap": 0})
        assert r.status == 0, "no tour"
        G = nx.Graph([e for e, x in zip(edges, r.x) if x > .5])
        comps = list(nx.connected_components(G))
        if len(comps) == 1:
            return round(r.fun)
        for c in comps:
            row = np.array([[float((a in c) != (b in c)) for a, b in edges]])
            cons.append(LinearConstraint(row, 2, np.inf))


def check(n, k):
    W, F = build(n, k)
    assert is_metric(n, W)
    edges = sorted(W)
    cost = np.array([W[e] for e in edges], float)
    x = np.array([float(e in F) for e in edges])
    deg = LinearConstraint(np.array([[float(v in e) for e in edges] for v in range(n)]), k, np.inf)
    cut = LinearConstraint((1 - 2 * x)[None, :], 1 - x.sum(), np.inf)
    kw = dict(integrality=np.ones(len(edges)), bounds=Bounds(0, 1), options={"mip_rel_gap": 0})
    a = milp(cost, constraints=[deg], **kw)
    b = milp(cost, constraints=[deg, cut], **kw)
    assert a.status == b.status == 0
    target = sum(W[e] for e in F)
    assert round(a.fun) == target < round(b.fun)  # F contains a tour, so F is the unique G'_k
    opt, inside = best_tour(n, W, W), best_tour(n, W, F)
    print(f"N={n} k={k}: C_min={opt}, best tour in G'_k={inside}, ratio {inside / opt:.4f}", flush=True)


if __name__ == "__main__":
    for k, extra in ((3, range(8)), (4, range(4)), (5, range(3)), (6, range(1))):
        for j in extra:
            check((k - 1) * (k + 2) + j, k)
