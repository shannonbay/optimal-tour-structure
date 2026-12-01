"""Exact checks for ADDED_EDGES.md: the best tour after adding k edges to a tour C.

Usage: python added_edges.py upper | clusters | line | onestep | exact N | circle
"""
import itertools
import math
import random
import sys



def tours(n):
    for p in itertools.permutations(range(1, n)):
        if p[0] < p[-1]:
            yield (0, *p)


def edges(t):
    return {frozenset(e) for e in zip(t, t[1:] + t[:1])}


def profile(D, C):
    """best[k] = least weight of a tour with at most k edges outside C, by full enumeration."""
    n, E = len(D), edges(C)
    best = [math.inf] * (n + 1)
    for t in tours(n):
        F = edges(t)
        best[len(F - E)] = min(best[len(F - E)], sum(D[a][b] for a, b in map(tuple, F)))
    for k in range(1, n + 1):
        best[k] = min(best[k], best[k - 1])
    return best


def rnd_metric(rng, n):
    kind = rng.randrange(4)
    if kind == 0:
        P = [(rng.random(), rng.random()) for _ in range(n)]
        return [[math.dist(p, q) for q in P] for p in P]
    if kind == 1:
        P = [rng.choice((0, 1)) + .001 * rng.random() for _ in range(n)]
        return [[abs(p - q) for q in P] for p in P]
    if kind == 2:
        P = [rng.randint(0, n) for _ in range(n)]   # a circle
        return [[min(abs(p - q), n + 1 - abs(p - q)) for q in P] for p in P]
    D = [[0] * n for _ in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        D[i][j] = D[j][i] = rng.randint(1, 20)
    for m, i, j in itertools.product(range(n), repeat=3):
        D[i][j] = min(D[i][j], D[i][m] + D[m][j])
    return D


def upper():
    rng, worst = random.Random(30), 0
    for _ in range(400):
        n = rng.randint(4, 8)
        D = rnd_metric(rng, n)
        all_t = list(tours(n))
        w = lambda t: sum(D[a][b] for a, b in zip(t, t[1:] + t[:1]))
        C = max(rng.sample(all_t, min(200, len(all_t))), key=w)
        best = profile(D, C)
        opt = best[n]
        if opt <= 0:
            continue
        for k in range(1, n + 1):
            slack = best[k] - (1 - k / n) * w(C)
            assert slack <= 1.5 * opt + 1e-9, (n, k)
            worst = max(worst, slack / opt)
    print(f"400 metrics: best[k] - (1 - k/N) w(C) at most {worst:.3f} opt (bound 1.5)")


def clusters():
    for n in (4, 6, 8):
        D = [[(i + j) % 2 for j in range(n)] for i in range(n)]
        best = profile(D, tuple(range(n)))
        print(n, "two clusters, alternating tour; crossings after k added edges:", best, "bound N-k:", [max(2, n - k) for k in range(n + 1)])
        assert all(best[k] >= max(2, n - k) for k in range(n + 1))


def line():
    for n, L in ((8, 2), (8, 4)):
        C = tuple(b * 2 * L + x for b in range(n // (2 * L)) for i in range(L) for x in (i, L + i))
        D = [[abs(i - j) for j in range(n)] for i in range(n)]
        best = profile(D, C)
        low = [(n - k - n // (2 * L)) * (L - 1) for k in range(n + 1)]
        print("points 1..", n, "L =", L, "best:", best, "lower bound:", low)
        assert all(b >= x for b, x in zip(best, low))


def onestep():
    for n in range(5, 10):
        t = (n - 2) // 3
        cen = [3 * i + 2 for i in range(t)]
        c = cen[(t + 1) // 2 - 1]
        S = set(range(1, c + 2))
        a, b = [x for x in cen if x in S], [x for x in cen if x not in S]
        z = [x for p in itertools.zip_longest(a, b) for x in p if x is not None]
        E = [(i, i + 1) for i in range(n - 1)] + [(0, z[0]), (n - 1, z[0])]
        for x, y in zip(z, z[1:]):
            E += [(x - 1, y), (x + 1, y)]
        E.append((z[-1] - 1, z[-1] + 1))
        G = {frozenset(e) for e in E}
        eps = 1e-4
        X = [(0 if i in S else 1) + eps * i / n for i in range(n)]   # points on a line
        w = lambda F: sum(abs(X[a] - X[b]) for a, b in map(tuple, F))
        best = min(w(F) for F in map(edges, tours(n)) if F <= G)
        plus = min(w(F) for F in map(edges, tours(n)) if F <= G | {frozenset((0, n - 1))})
        print(n, "points on a line: ratio", round(best / plus, 3), "floor((N+1)/3) =", (n + 1) // 3)
        assert best / plus > (n + 1) // 3 - .01


def exact(n):
    """Worst additive term over all metrics with optimal tour 0, 1, ..., n-1 of weight 1, for every k (LP)."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, vstack
    pairs = [frozenset(e) for e in itertools.combinations(range(n), 2)]
    idx = {e: i for i, e in enumerate(pairs)}
    P = len(pairs)
    vec = lambda F: [idx[e] for e in F]
    all_t = [edges(t) for t in tours(n)]
    T = edges(tuple(range(n)))
    rows = []
    for a, b, c in itertools.permutations(range(n), 3):
        if a < b:
            r = np.zeros(P + 1)
            r[idx[frozenset((a, b))]] = 1
            r[idx[frozenset((a, c))]] = r[idx[frozenset((b, c))]] = -1
            rows.append(r)
    tri = csr_matrix(np.array(rows))
    sym = [[(s * i + r) % n for i in range(n)] for s in (1, -1) for r in range(n)]
    seen, worst = set(), [(-1, None)] * (n + 1)
    for C in all_t:
        key = min(tuple(sorted(tuple(sorted(g[x] for x in e)) for e in C)) for g in sym)
        if key in seen:
            continue
        seen.add(key)
        c = np.zeros(P)
        c[vec(C)] = 1
        for k in range(1, n + 1):
            A = [t for t in all_t if len(t - C) <= k]
            M = np.zeros((len(A), P + 1))
            for i, t in enumerate(A):      # x + (1 - k/n) w(C) - w(t) <= 0
                M[i, vec(t)] = -1
                M[i, :P] += (1 - k / n) * c
                M[i, P] = 1
            eq = np.zeros((1, P + 1))
            eq[0, vec(T)] = 1
            obj = np.zeros(P + 1)
            obj[P] = -1
            r = linprog(obj, A_ub=vstack([tri, csr_matrix(M)]), b_ub=np.zeros(tri.shape[0] + len(A)), A_eq=eq, b_eq=[1],
                        bounds=[(0, None)] * P + [(None, None)], method="highs")
            if -r.fun > worst[k][0] + 1e-9:
                worst[k] = (-r.fun, sorted(map(sorted, C)))
    print("N =", n, "worst additive term (times opt) for k = 1, ..., N:", [round(x, 4) for x, _ in worst[1:]], flush=True)


def circle():
    """Equally spaced points, C with steps (n-1)/2, k = n-1: best tour keeping an edge of C, by Held-Karp."""
    for n in (5, 7, 9, 11, 13):
        s = (n - 1) // 2
        d = lambda a, b: min((a - b) % n, (b - a) % n)
        # by symmetry the kept edge is {0, s}: cheapest Hamiltonian path from 0 to s
        f = {(1, 0): 0}
        for mask in range(1, 1 << n, 2):
            for x in range(n):
                if (mask, x) in f:
                    for y in range(n):
                        if not mask >> y & 1:
                            key = (mask | 1 << y, y)
                            f[key] = min(f.get(key, math.inf), f[mask, x] + d(x, y))
        best = f[(1 << n) - 1, s] + s
        assert best == n + 2 * s - 2
        print("N =", n, "best tour", best, "= N + 2s - 2; additive term", (best - s) / n, "= 3/2 - 5/(2N) =", 1.5 - 2.5 / n)


if __name__ == "__main__":
    {"upper": upper, "clusters": clusters, "line": line, "onestep": onestep, "circle": circle, "exact": lambda: exact(int(sys.argv[2]))}[sys.argv[1]]()
