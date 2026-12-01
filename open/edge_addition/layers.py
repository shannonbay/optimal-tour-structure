"""Counterexamples to sparse subgraphs meant to preserve the largest linear forest (ONE_TWO.md, section 5).

Usage: python layers.py fair     evenly spread subgraph of maximum degree d
       python layers.py random   layers with ties broken at random
       python layers.py combined all of the rules together
       python layers.py layers   union of successive maximum 2-matchings
"""
import sys

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix


def solve(n, E, cap, forest=False):
    """Largest subgraph with degrees <= cap (exact MILP); without cycles if `forest`."""
    cuts = []
    while True:
        A = lil_matrix((n + len(cuts), len(E)))
        for k, (a, b) in enumerate(E):
            A[a, k] = A[b, k] = 1
            for r, S in enumerate(cuts):
                if a in S and b in S:
                    A[n + r, k] = 1
        r = milp(-np.ones(len(E)), constraints=LinearConstraint(A.tocsr(), -np.inf, [cap] * n + [len(S) - 1 for S in cuts]),
                 integrality=np.ones(len(E)), bounds=Bounds(0, 1), options={"time_limit": 400})
        assert r.status == 0, r.message
        if not forest:
            return round(-r.fun)
        G = nx.Graph([E[k] for k in range(len(E)) if r.x[k] > .5])
        new = [set(c) for c in nx.connected_components(G) if G.subgraph(c).number_of_edges() >= len(c)]
        if not new:
            return round(-r.fun)
        cuts += new


def cycle(V):
    return [(a, b) for a, b in zip(V, list(V[1:]) + [V[0]])]


def spread(S, T, adj, d):
    """Bipartite subgraph: degree <= d on S, sum of squared degrees on T least among those with most edges.
    Prefers the edges listed last in adj[s], so ties are broken against the critical ones."""
    G = nx.DiGraph()
    big = 10 ** 6
    for s in S:
        G.add_edge("s", s, capacity=d, weight=0)
        for k, t in enumerate(adj[s]):
            G.add_edge(s, t, capacity=1, weight=len(adj[s]) - k)
    for t in T:
        for k in range(len(S)):
            G.add_edge(t, (t, k), capacity=1, weight=(2 * k + 1) * big)
            G.add_edge((t, k), "t", capacity=1, weight=0)
    f = nx.max_flow_min_cost(G, "s", "t")
    return [(s, t) for s in S for t, x in f[s].items() if x]


def fair_instance(s, tau, s2):
    """S1-T1 critical cycle, S1-T2 complete, S2-T1 complete, S2-T3 path, T2 cycle."""
    at, parts = 0, []
    for k in (s, s2, s, tau, s2):
        parts.append(list(range(at, at + k)))
        at += k
    S1, S2, T1, T2, T3 = parts
    crit = cycle([x for p in zip(S1, T1) for x in p])
    low = [x for p in zip(S2, T3) for x in p]
    path23 = list(zip(low, low[1:]))
    F = crit + path23 + cycle(T2) + [(a, b) for a in S1 for b in T2] + [(a, b) for a in S2 for b in T1]
    return at, parts, crit, path23, sorted({tuple(sorted(e)) for e in F})


def fair():
    for s, tau, s2, d in ((6, 12, 6, 6), (8, 16, 8, 6), (10, 20, 10, 6)):
        n, (S1, S2, T1, T2, T3), crit, _, F = fair_instance(s, tau, s2)
        C = {tuple(sorted(e)) for e in crit}
        adj = {}
        for a, b in F:
            if a in set(S1) | set(S2):
                adj.setdefault(a, []).append(b)
        for a in adj:
            adj[a].sort(key=lambda b: (a, b) not in C)
        K = spread(S1 + S2, T1 + T2 + T3, adj, d)
        H = sorted(set(K) | {tuple(sorted(e)) for e in cycle(T2)})
        print(f"s={s}, d={d}: N={n}, critical edges kept {sum(e in C for e in K)} of {len(C)}, "
              f"l(F)={solve(n, F, 2, True)}, l(F')={solve(n, H, 2, True)}", flush=True)


def layers():
    """Blocks: s_i and a path of m vertices, closed to a cycle by s_i. Y, Z: a cycle y z y z ..., S-Y complete.
    Critical: the end of block i's path to s_{i+1}."""
    for m, s, c in ((2, 6, 2), (2, 8, 3), (2, 10, 3), (3, 6, 2), (3, 8, 3)):
        P = [[s + m * i + k for k in range(m)] for i in range(s)]
        Y = [s + m * s + 2 * i for i in range(s)]
        n = s + m * s + 2 * s
        inner = [e for q in P for e in zip(q, q[1:])]
        blocks = [(i, q[0]) for i, q in enumerate(P)] + [(i, q[-1]) for i, q in enumerate(P)]
        ring = [tuple(sorted(e)) for e in cycle(list(range(Y[0], n)))]
        crit = [((i + 1) % s, q[-1]) for i, q in enumerate(P)]
        F = sorted(set(inner + blocks + ring + crit + [(a, b) for a in range(s) for b in Y]))
        M = [set(inner + blocks + ring)]
        for j in range(c):
            M.append({(i, Y[(i + 2 * j + k) % s]) for i in range(s) for k in (0, 1)})
        rest = set(F)
        for x in M:  # each layer is a maximum 2-matching of what is left
            assert x <= rest and len(x) == solve(n, sorted(rest), 2)
            rest -= x
        H = sorted(set().union(*M))
        a, b = solve(n, F, 2, True), solve(n, H, 2, True)
        print(f"blocks of {m + 1}, s={s}, {c + 1} layers: N={n}, l(F)={a}, l(F')={b}, "
              f"loss {a - b} (about N/{m + 3}; N/7={n / 7:.1f})", flush=True)


def random_layers():
    """The triangle example without its last critical edge, so that the first layer has no ties. Later layers:
    maximum 2-matchings of largest random weight, and Markov chain samples of uniform ones."""
    rng = np.random.default_rng(31)
    s = 6  # the first layer is unique
    n, Y = 5 * s, [3 * s + 2 * i for i in range(s)]
    tri = [e for i in range(s) for e in ((i, s + 2 * i), (i, s + 2 * i + 1), (s + 2 * i, s + 2 * i + 1))]
    F = tri + [(i + 1, s + 2 * i + 1) for i in range(s - 1)] + cycle(list(range(3 * s, n))) + [(a, b) for a in range(s) for b in Y]
    first = set(tri) | set(cycle(list(range(3 * s, n))))
    assert solve(n, F, 2) == n and all(solve(n, [x for x in F if x != e], 2) < n for e in first)
    print("the first layer is unique")
    for s in (10, 20, 40, 80, 160):
        E = [(i, j) for i in range(s) for j in range(s)] + [(i, s + i) for i in range(1, s)]
        kept, left = 0, list(E)
        for _ in range(3):  # bipartite: the LP is integral
            A = lil_matrix((2 * s, len(left)))
            for k, (a, b) in enumerate(left):
                A[a, k] = 1
                if b < s:
                    A[s + b, k] = 1
            w = 1000 + rng.random(len(left))
            r = milp(-w, constraints=LinearConstraint(A.tocsr(), -np.inf, 2), bounds=Bounds(0, 1))
            used = {e for e, x in zip(left, r.x) if x > .5}
            assert len(used) == 2 * s
            kept += sum(b >= s for _, b in used)
            left = [e for e in left if e not in used]
        # uniform samples of the second layer: Metropolis moves on 2-matchings saturating every x
        adj = [{i, (i + 1) % s} for i in range(s)]
        load, ks = [2] * s, []
        steps = 400 * s
        for step in range(steps):
            i = int(rng.integers(s))
            old = sorted(adj[i])[int(rng.integers(2))]
            new = int(rng.integers(s + 1))
            if new == s:
                new = s + i if i else old
            if new not in adj[i] and (new >= s or load[new] < 2):
                adj[i] = adj[i] - {old} | {new}
                if old < s:
                    load[old] -= 1
                if new < s:
                    load[new] += 1
            if step > steps // 2:
                ks.append(sum(s + i in adj[i] for i in range(s)))
        print(f"s={s}: random weights, 3 layers keep {kept} of {s - 1} critical edges; a uniform layer keeps "
              f"{np.mean(ks):.1f} on average (sqrt(2s)={np.sqrt(2 * s):.1f})", flush=True)


def combined():
    """Evenly spread subgraph, layers, and all edges at low-degree vertices, together. Blocks: x_i and a path of m
    vertices, closed to a cycle. Two rings y z y z.. and a b a b.. ; x-y and a-(path end) complete; critical edges."""
    for m, s, d in ((2, 6, 4), (2, 6, 6), (2, 8, 6), (2, 10, 8), (3, 6, 6), (3, 8, 6)):
        P = [[s + m * i + k for k in range(m)] for i in range(s)]
        o = s + m * s
        Y, Z = [o + 2 * i for i in range(s)], [o + 2 * i + 1 for i in range(s)]
        A, B = [o + 2 * s + 2 * i for i in range(s)], [o + 2 * s + 2 * i + 1 for i in range(s)]
        n, end = o + 4 * s, [q[-1] for q in P]
        kept = {tuple(sorted(e)) for q in P for e in zip(q, q[1:])}
        kept |= {(i, q[0]) for i, q in enumerate(P)} | {(i, q[-1]) for i, q in enumerate(P)}
        kept |= {tuple(sorted(e)) for e in cycle(list(range(o, o + 2 * s))) + cycle(list(range(o + 2 * s, n)))}
        crit = {((i + 1) % s, end[i]) for i in range(s)}
        F = kept | crit | {(i, y) for i in range(s) for y in Y} | {(t, a) for t in end for a in A}
        spreadK = set(kept)
        for i in range(s):
            for j in range(d - 2):
                spreadK |= {(i, Y[(i + j) % s]), (end[i], A[(i + j) % s])}
        deg, full = [0] * n, [0] * n
        for a, b in spreadK:
            deg[a] += 1
            deg[b] += 1
        for a, b in F:
            full[a] += 1
            full[b] += 1
        # as even as possible: every vertex has degree min(d, its degree in F), so no rule can do better
        assert spreadK <= F and all(x == min(d, y) for x, y in zip(deg, full))
        layers_ = [kept] + [{e for i in range(s) for k in (0, 1) for e in
                            ((i, Y[(i + 2 * j + k) % s]), (end[i], A[(i + 2 * j + k) % s]))} for j in range(2)]
        rest = set(F)
        for x in layers_:
            assert x <= rest and len(x) == solve(n, sorted(rest), 2)
            rest -= x
        low = {v for v in range(n) if full[v] <= 4}
        assert s < 5 or not any(a in low or b in low for a, b in crit)
        H = spreadK.union(*layers_) | {e for e in F if e[0] in low or e[1] in low}
        assert not H & crit
        a, b = solve(n, sorted(F), 2, True), solve(n, sorted(H), 2, True)
        print(f"blocks of {m + 1}, s={s}, d={d}: N={n}, l(F)={a}, l(F')={b}, bound {n - s} = N - N/{m + 5}", flush=True)


if __name__ == "__main__":
    {"fair": fair, "layers": layers, "random": random_layers, "combined": combined}[sys.argv[1]]()
