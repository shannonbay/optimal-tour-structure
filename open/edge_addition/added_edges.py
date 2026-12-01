"""Exact checks for ADDED_EDGES.md: the best tour after adding k edges to a tour C.

Usage: python added_edges.py upper | clusters | line | onestep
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


if __name__ == "__main__":
    {"upper": upper, "clusters": clusters, "line": line, "onestep": onestep}[sys.argv[1]]()
