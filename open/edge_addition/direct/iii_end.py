"""The bound of Theorem III (DIRECT_III.md): the recursion for f(t, m, w), its closed-form upper bound, and a check
against exact k on random connected graphs of path-width <= w (w = 2, 3), N <= 10.

k(S) is computed exactly (bonds.py, all cyclic orders); t(S) is the largest t with a K(2,t) minor (universal.py,
brute force); X_m with 2m > N is never a minor, so m = floor(N/2) + 1 is a valid hypothesis. The bound is far
larger than N at these sizes, so the end-to-end comparison is a sanity check only.
Usage: python iii_end.py [graphs]
"""
import math
import os
import random
import sys

import networkx as nx

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from bonds import k_exact          # noqa: E402
from universal import k2t          # noqa: E402


def kappa(t, m, p):
    """kappa_0 of DIRECT_III.md, Theorem III.19 (bags of size <= p); f(t, m, p - 1) = kappa_0 + 1."""
    k_next = 0                                   # kappa_{p+1}
    for q in range(p, -1, -1):
        kb = k_next + p
        k1 = 2 * kb + 1                          # kappa'
        S = q * (q + 1) // 2
        ks = 2 * k1 + q + 4                      # kappa_{q,0}
        for _ in range(S):
            k2 = ks + k1 + 1                     # kappa''
            small = (2 * t - 2) * (k2 + 1) + ks
            large = 2 * (k1 + 2) + (t - 1) * math.comb(q, 2) * (k1 + 1) + q * (t + m + 12) * (k2 + 2) + 2 * q
            ks = max(small, large, ks)
        k_next = max(k_next, 2 * k1 + ks + 2)
    return k_next


def closed(t, m, p):
    """Closed-form upper bound of Theorem III.19: (p+2) 10^(p+1) M^(p(p+1)(p+2)/6), M = (p+1)^2 (2t+m+15)."""
    M = (p + 1) ** 2 * (2 * t + m + 15)
    return (p + 2) * 10 ** (p + 1) * M ** (p * (p + 1) * (p + 2) // 6)


def random_pw(rng, w, N):
    """Random connected graph on N vertices with a path decomposition of width <= w."""
    bags, cur, nxt = [], [0], 1
    while nxt < N:
        if len(cur) == w + 1 or (len(cur) > 1 and rng.random() < .4):
            cur = rng.sample(cur, rng.randint(1, len(cur) - 1)) if len(cur) > 1 else cur
        cur = cur + [nxt]
        nxt += 1
        bags.append(list(cur))
    G = nx.Graph()
    G.add_nodes_from(range(N))
    for B in bags:
        for i, a in enumerate(B):
            for b in B[i + 1:]:
                if rng.random() < .55:
                    G.add_edge(a, b)
    for B in bags:              # make each new vertex adjacent to something in its bag
        v = B[-1]
        if len(B) > 1 and not any(G.has_edge(v, u) for u in B[:-1]):
            G.add_edge(v, rng.choice(B[:-1]))
    return G if nx.is_connected(G) else None


def main():
    want = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    # closed form dominates the recursion on a grid
    for p in range(1, 8):
        for t in list(range(2, 12)) + [40, 200]:
            for m in list(range(2, 12)) + [40, 200]:
                assert kappa(t, m, p) + 1 <= closed(t, m, p), (t, m, p)
    for p in (1, 2, 3, 4):
        f = kappa(3, 3, p) + 1
        print(f"w = {p - 1}: f(3, 3, w) = {f if f < 10 ** 12 else '%.3e' % f} (about 2^{f.bit_length()}); "
              f"closed form about 2^{closed(3, 3, p).bit_length()}")
    rng = random.Random(31)
    seen, worst = 0, {}
    while seen < want:
        w = rng.choice((2, 3))
        N = rng.randint(6, 10 if rng.random() < .3 else 9)
        G = random_pw(rng, w, N)
        if G is None or len(G) < 4:
            continue
        k = k_exact(G)
        t = k2t(G) if N <= 9 else N - 2
        m = N // 2 + 1
        f = kappa(t + 1, m, w + 1) + 1
        assert k <= f
        if N <= 9:
            assert k >= 2 * (t // 2)      # the lower bound of UNIVERSAL.md, as a check of the brute force
        key = (w, t if N <= 9 else 'N=10')
        worst[key] = max(worst.get(key, 0), k)
        seen += 1
    print(f"{seen} random connected graphs of path-width <= 2 or 3 with N <= 10: k <= f(t(S)+1, N//2+1, w) in all;"
          " largest exact k by (w, t(S)):", dict(sorted(worst.items(), key=str)))


if __name__ == "__main__":
    main()
