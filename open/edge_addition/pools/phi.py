"""Tree-congestion value of a pair set G for a graph S.

Phi_T(G) = max over weights w >= 0 on the edges of the spanning tree T, w(T) = 1,
of the least length of a tour inside G in the tree metric of (T, w)
= min over distributions on tours in G of max_e E[cross_T(H, e)]  (LP duality).
Phi(G) = max_T Phi_T(G).  Theorem A: Phi/2 <= c(G) <= Phi.
Computed by column generation; the pricing is an exact Held-Karp restricted to G.
"""
import itertools, random, sys
import networkx as nx
import numpy as np
from scipy.optimize import linprog


def tree_paths(T, nodes):
    """For each pair (a, b) the list of tree-edge indices on the T-path."""
    idx = {frozenset(e): i for i, e in enumerate(T.edges())}
    P = {}
    for a in nodes:
        pred = nx.predecessor(T, a)
        for b in nodes:
            if b == a:
                continue
            es, x = [], b
            while x != a:
                y = pred[x][0]
                es.append(idx[frozenset((x, y))])
                x = y
            P[a, b] = es
    return P, len(idx)


def hk_tour(n, cost, adj):
    """Exact min-cost Hamiltonian cycle on 0..n-1 using only pairs in adj. Returns (cost, order)."""
    INF = float("inf")
    full = (1 << n) - 1
    dp = [dict() for _ in range(1 << n)]
    dp[1][0] = (0.0, None)
    for m in range(1, 1 << n, 2):
        dm = dp[m]
        if not dm:
            continue
        for j, (c, _) in dm.items():
            for k in adj[j]:
                if m >> k & 1:
                    continue
                m2 = m | 1 << k
                c2 = c + cost[j][k]
                old = dp[m2].get(k)
                if old is None or c2 < old[0] - 1e-12:
                    dp[m2][k] = (c2, j)
    best, last = INF, None
    for j, (c, _) in dp[full].items():
        if 0 in adj[j] and c + cost[j][0] < best:
            best, last = c + cost[j][0], j
    if last is None:
        return INF, None
    order, m, j = [], full, last
    while j is not None:
        order.append(j)
        pj = dp[m][j][1]
        m &= ~(1 << j)
        j = pj
    return best, order[::-1]


def phi_T(S, T, G, tol=1e-7, maxit=200):
    nodes = list(S.nodes())
    pos = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    P, m = tree_paths(T, nodes)
    adj = [[] for _ in range(n)]
    for a, b in G:
        adj[pos[a]].append(pos[b])
        adj[pos[b]].append(pos[a])

    def cross(order):
        c = np.zeros(m)
        for i in range(n):
            a, b = nodes[order[i]], nodes[order[(i + 1) % n]]
            for e in P[a, b]:
                c[e] += 1
        return c

    # initial column: best tour for uniform weights
    y = np.ones(m) / m
    cols = []
    for it in range(maxit):
        cost = [[sum(y[e] for e in P[nodes[i], nodes[j]]) if i != j else 0 for j in range(n)] for i in range(n)]
        val, order = hk_tour(n, cost, adj)
        if order is None:
            return float("inf"), None
        cols.append(cross(order))
        # master: min z  s.t.  sum_k nu_k col_k[e] <= z, sum nu = 1
        K = len(cols)
        A = np.array(cols).T  # m x K
        c = np.zeros(K + 1); c[-1] = 1
        A_ub = np.hstack([A, -np.ones((m, 1))])
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(m), A_eq=np.array([[1] * K + [0]]), b_eq=[1],
                      bounds=[(0, None)] * (K + 1), method="highs")
        z = res.fun
        ynew = -res.ineqlin.marginals  # dual weights on tree edges, sum to 1
        if ynew.sum() <= 0:
            ynew = np.ones(m) / m
        ynew = ynew / ynew.sum()
        cost = [[sum(ynew[e] for e in P[nodes[i], nodes[j]]) if i != j else 0 for j in range(n)] for i in range(n)]
        lb, order = hk_tour(n, cost, adj)
        if lb >= z - tol:
            return z, ynew
        y = ynew
        cols.append(cross(order))
    return z, y


def random_tree(S, rng):
    for u, v in S.edges():
        S[u][v]["r"] = rng.random()
    return nx.minimum_spanning_tree(S, weight="r")


def worst_tree(S, G, rng, starts=6, steps=40):
    """Local search over spanning trees (edge swaps) maximizing Phi_T."""
    best, bestT = -1, None
    E = list(S.edges())
    for s in range(starts):
        T = random_tree(S, rng)
        val, _ = phi_T(S, T, G)
        for _ in range(steps):
            e = rng.choice([f for f in E if not T.has_edge(*f)]) if len(E) > len(T.edges()) else None
            if e is None:
                break
            T2 = T.copy(); T2.add_edge(*e)
            cyc = nx.find_cycle(T2, source=e[0])
            f = rng.choice([g for g in cyc if frozenset(g) != frozenset(e)])
            T2.remove_edge(*f)
            v2, _ = phi_T(S, T2, G)
            if v2 >= val:
                T, val = T2, v2
        if val > best:
            best, bestT = val, T
    return best, bestT


def cube_pairs(S):
    d = dict(nx.all_pairs_shortest_path_length(S, cutoff=3))
    return {tuple(sorted((a, b), key=str)) for a in S for b in d[a] if a != b}


def light_pairs(S, D0):
    """S-edges and pairs joined by an S-path of length 2 or 3 whose inner vertices have degree <= D0."""
    G = {tuple(sorted(e, key=str)) for e in S.edges()}
    light = {v for v in S if S.degree(v) <= D0}
    for a in S:
        for x in S[a]:
            if x not in light:
                continue
            for b in S[x]:
                if b != a:
                    G.add(tuple(sorted((a, b), key=str)))
                for y in S[x]:
                    pass
            for y in S[x]:
                if y in light and y != a:
                    for b in S[y]:
                        if b != a and b != x:
                            G.add(tuple(sorted((a, b), key=str)))
    return G
