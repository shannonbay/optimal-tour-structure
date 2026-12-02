"""Shared helpers: shortest-path metric, Held-Karp, weightings."""
import itertools, random
import numpy as np

def metric(N, edges, w):
    D = np.full((N, N), np.inf)
    np.fill_diagonal(D, 0.0)
    for (a, b), x in zip(edges, w):
        if x < D[a, b]:
            D[a, b] = D[b, a] = x
    for k in range(N):
        D = np.minimum(D, D[:, k:k+1] + D[k:k+1, :])
    return D

def held_karp(D):
    """Optimal tour length over all pairs (vertex 0 fixed)."""
    N = len(D)
    full = 1 << (N - 1)
    INF = np.inf
    dp = np.full((full, N - 1), INF)
    for j in range(N - 1):
        dp[1 << j, j] = D[0, j + 1]
    Dm = D[1:, 1:]
    for S in range(1, full):
        row = dp[S]
        if not np.isfinite(row).any():
            continue
        # extend
        for k in range(N - 1):
            if S >> k & 1:
                continue
            T = S | (1 << k)
            cand = np.min(row + Dm[:, k])
            if cand < dp[T, k]:
                dp[T, k] = cand
    return float(np.min(dp[full - 1] + D[1:, 0]))

def tour_len(D, order):
    return sum(D[order[i], order[(i + 1) % len(order)]] for i in range(len(order)))

def weightings(E, rng, count):
    """Yield weight vectors: uniform, integer, 0/1/large, log-uniform."""
    for t in range(count):
        kind = t % 5
        if kind == 0:
            yield [rng.uniform(0.01, 1) for _ in range(E)]
        elif kind == 1:
            yield [rng.randint(1, 4) for _ in range(E)]
        elif kind == 2:
            yield [rng.choice([1e-3, 1, 1000]) for _ in range(E)]
        elif kind == 3:
            yield [10 ** rng.uniform(-3, 3) for _ in range(E)]
        else:
            yield [rng.choice([1e-3, 1, 2, 3]) for _ in range(E)]
