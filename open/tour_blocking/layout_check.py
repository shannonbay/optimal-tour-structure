"""Build the tours in the proof of the degree theorem and check them (issue #21, TOUR_BLOCKING.md).

For random and adversarial missing graphs M of maximum degree <= a, build the block layout at every rotation, check
it is a Hamiltonian cycle of H avoiding M, and check the average load on each edge of C is within the bound. Inside blocks the
most expensive of several Hamiltonian paths is used, since the proof allows any.

Usage: python layout_check.py [trials]
"""
import random
import sys


def ham_path(verts, x, y, adj, rng):
    """A Hamiltonian x-y path, biased towards long steps."""
    while True:
        budget = 2000
        order = verts[:]
        rng.shuffle(order)

        def go(path, left):
            nonlocal budget
            budget -= 1
            if budget < 0:
                return None
            if not left:
                return path + [y] if adj(path[-1], y) else None
            for v in sorted((v for v in left if adj(path[-1], v)),
                            key=lambda v: -abs(v - path[-1]) * bias + rng.random()):
                r = go(path + [v], left - {v})
                if r:
                    return r
            return None
        bias = rng.choice([0, 1])
        r = go([x], frozenset(verts) - {x, y})
        if r:
            return r


def main(trials):
    rng = random.Random(5)
    worst, over = 0, -9
    for _ in range(trials):
        a = rng.choice([1, 2, 3, 4])
        K = rng.choice([1, 2, 3])
        r = rng.randint(0, K)
        n = K * (2 * a + 3) + r
        M = [set() for _ in range(n)]
        pairs = [(u, v) for v in range(n) for u in range(v)]
        rng.shuffle(pairs)
        if rng.random() < .7:  # adversarial: cliques of consecutive vertices, or short chords, first
            if rng.random() < .5:
                pairs.sort(key=lambda e: e[0] // (a + 1) != e[1] // (a + 1))
            else:
                pairs.sort(key=lambda e: min(e[1] - e[0], n - e[1] + e[0]))
        for u, v in pairs:
            if len(M[u]) < a and len(M[v]) < a:
                M[u].add(v)
                M[v].add(u)

        def adj(p, q):
            return (p - q) % n != 0 and q % n not in M[p % n]

        load = [0] * n
        sizes = [2 * a + 3 + (i < r) for i in range(K)]
        for rot in range(2 * n):  # every rotation, with both connector directions
            at, blocks = rot % n, []
            for size in sizes:
                blocks.append((at, at + size - 1))
                at += size
            xs, ys, steps = [0] * K, [0] * K, []
            for i in range(K):
                j, shift = (i + 1) % K, n if i == K - 1 else 0
                p = blocks[i][1]
                q = p + 1
                if rot < n:
                    q = next(q for q in range(p + 1, p + a + 2) if adj(p, q))
                else:
                    p = next(p for p in range(q - 1, q - a - 2, -1) if adj(p, q))
                steps.append((p, q))
                ys[i], xs[j] = p, q - shift
            for i, (lo, hi) in enumerate(blocks):
                assert lo <= xs[i] < ys[i] <= hi
                paths = [ham_path(list(range(lo, hi + 1)), xs[i], ys[i], adj, rng) for _ in range(3)]
                path = max(paths, key=lambda P: sum(abs(p - q) for p, q in zip(P, P[1:])))
                assert sorted(path) == list(range(lo, hi + 1))
                steps += list(zip(path, path[1:]))
            nbr = [[] for _ in range(n)]
            for p, q in steps:
                assert adj(p, q)
                nbr[p % n].append(q % n)
                nbr[q % n].append(p % n)
                for g in range(min(p, q), max(p, q)):
                    load[g % n] += 1
            assert all(len(x) == 2 for x in nbr)
            prev, cur, seen = -1, 0, 1
            while True:
                nxt = nbr[cur][0] if nbr[cur][0] != prev else nbr[cur][1]
                if nxt == 0:
                    break
                prev, cur, seen = cur, nxt, seen + 1
            assert seen == n
        # total load of an edge of C over both directions and all rotations
        bound = 2 * sum(z * z // 2 - z + 2 + 2 * a for z in sizes)
        assert max(load) <= bound, (a, K, r, max(load), bound)
        worst = max(worst, max(load) / bound)
        over = max(over, max(load) / (2 * n) - (a + 1))
    print(f"{trials} missing graphs, all rotations: all tours valid; worst load / bound = {worst:.4f}; "
          f"largest load minus (a+1) = {over:.4f}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
