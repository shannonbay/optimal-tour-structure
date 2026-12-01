"""How much can one added edge shorten the optimal tour of a metric? (issue #28, EDGE_ADDITION.md)

Usage: python one_edge.py exact N    largest ratio over all graphs on N vertices, N <= 11 (needs numba)
       python one_edge.py family N   check the lower-bound family for all sizes up to N
"""
import itertools
import sys

import numpy as np
from numba import njit


@njit(cache=True)
def search(n, adj, masks, lim, need_all):
    """need_all: is there a tour crossing every cut <= lim times? Otherwise: one crossing masks[0] <= lim times?"""
    path, ptr = np.zeros(n, np.int64), np.zeros(n, np.int64)
    k, used = 0, 1
    while k >= 0:
        x = path[k]
        if k == n - 1:
            if adj[x] & 1:
                good = True
                for m in masks if need_all else masks[:1]:
                    s = 0
                    for i in range(n):
                        s += ((m >> path[i]) ^ (m >> path[(i + 1) % n])) & 1
                    if s > lim:
                        good = False
                        break
                if good:
                    return True
            used &= ~(1 << x)
            k -= 1
            continue
        y, a = ptr[k], adj[x] & ~used
        while y < n and not (a >> y) & 1:
            y += 1
        if y < n:
            ptr[k] = y + 1
            k += 1
            path[k], ptr[k] = y, 0
            used |= 1 << y
        else:
            used &= ~(1 << x)
            k -= 1
    return False


@njit(cache=True)
def graphs(n, masks, lim):
    """Over G = path 0..n-1 plus a tour avoiding the edge 0-(n-1): how many G have no tour crossing every
    arc cut <= lim times, and how many have a single cut that every tour crosses >= lim times?"""
    c, adj = np.arange(n), np.zeros(n, np.int64)
    total, above, attained, one = 0, 0, 0, np.zeros(1, np.int64)
    while True:
        if c[1] < c[n - 1] and c[1] != n - 1 and c[n - 1] != n - 1:
            total += 1
            adj[:] = 0
            for i in range(n - 1):
                adj[i] |= 1 << (i + 1)
                adj[i + 1] |= 1 << i
            for i in range(n):
                a, b = c[i], c[(i + 1) % n]
                adj[a] |= 1 << b
                adj[b] |= 1 << a
            above += not search(n, adj, masks, lim, True)
            if attained == 0:
                for m in masks:
                    one[0] = m
                    if not search(n, adj, one, lim - 1, False):
                        attained = 1
                        break
        i = n - 2
        while i >= 1 and c[i] > c[i + 1]:
            i -= 1
        if i < 1:
            return total, above, attained
        j = n - 1
        while c[j] < c[i]:
            j -= 1
        c[i], c[j] = c[j], c[i]
        c[i + 1:] = c[i + 1:][::-1].copy()


def exact(n):
    masks = np.array([sum(1 << k for k in range(i, j)) for i, j in itertools.combinations(range(n), 2)], np.int64)
    for r in range(1, n // 2 + 1):
        total, above, attained = graphs(n, masks, 2 * r)
        if not above:
            assert attained
            print(f"N={n}: maximum ratio exactly {r} ({total} graphs, integer arithmetic)")
            return


def family(n):
    """Path 0..n-1 plus chords; the cut S is an arc of the path."""
    t = (n - 2) // 3
    z = [3 * j + 2 for j in range(t)]                       # centres along the path
    half = (t + 1) // 2
    S = range(1, z[half - 1] + 2)                           # the first `half` centres are in S
    order = [z[i // 2] if i % 2 == 0 else z[half + i // 2] for i in range(t)]
    chords, (a, b) = [], (0, n - 1)
    for x in order:
        chords += [(a, x), (b, x)]
        a, b = x - 1, x + 1
    return S, chords + [(a, b)]


def check(nmax):
    for n in range(5, nmax + 1):
        S, chords = family(n)
        assert (0, n - 1) not in chords and len(set(chords)) == len(chords)
        adj = [set() for _ in range(n)]
        for a, b in [(i, i + 1) for i in range(n - 1)] + chords:
            assert b not in adj[a]
            adj[a].add(b)
            adj[b].add(a)
        found, path, used = [], [0], {0}

        def go():
            if len(path) == n:
                if 0 in adj[path[-1]] and path[1] < path[-1]:
                    found.append(sum((path[i] in S) != (path[i - 1] in S) for i in range(n)))
                return
            for y in adj[path[-1]] - used:
                path.append(y)
                used.add(y)
                go()
                used.discard(path.pop())
        go()
        assert found == [2 * ((n + 1) // 3)], (n, found)
        assert sum((i in S) != ((i + 1) % n in S) for i in range(n)) == 2
        print(f"N={n}: one tour in G, crossing {found[0]} times; ratio {found[0] // 2}", flush=True)


if __name__ == "__main__":
    {"exact": exact, "family": check}[sys.argv[1]](int(sys.argv[2]))
