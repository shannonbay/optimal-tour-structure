"""The linking lemma of ONE_TWO.md, run literally on random linear forests.

Usage: python linking.py
"""
import random
from collections import Counter

R = 6  # reserved vertices per block


def blocks_of(n, b):
    M = max(1, n // b)
    return [list(range(i * n // M, (i + 1) * n // M)) for i in range(M)]


def link(n, b, adj):
    """adj: neighbour sets of a linear forest. Returns a tour, as an order of the vertices."""
    B = blocks_of(n, b)
    M = len(B)
    where = {v: i for i, K in enumerate(B) for v in K}
    adj = [set(a) for a in adj]
    reserved = [K[:R] for K in B]
    for K in reserved:
        for v in K:
            for w in list(adj[v]):
                adj[v].discard(w)
                adj[w].discard(v)
    pieces, seen = [], {v for K in reserved for v in K}
    for v in range(n):
        if v not in seen and len(adj[v]) <= 1:
            p = [v]
            seen.add(v)
            while True:
                nxt = [w for w in adj[p[-1]] if w not in seen]
                if not nxt:
                    break
                p.append(nxt[0])
                seen.add(nxt[0])
            pieces.append(p)
    assert len(seen) == n
    # multigraph on the blocks: pieces, two copies of each chain edge, and a third where parity needs it
    edges = [(where[p[0]], where[p[-1]], p) for p in pieces]
    chain = [(i, i + 1, None) for i in range(M - 1) for _ in range(2)]
    odd = Counter(x for a, c, _ in edges for x in (a, c))
    carry = 0
    for i in range(M - 1):
        carry = (carry + odd[i]) % 2
        if carry:
            chain.append((i, i + 1, None))
    edges += chain
    out = [[] for _ in range(M)]
    for k, (a, c, _) in enumerate(edges):
        out[a].append((k, c, False))
        out[c].append((k, a, True))
    assert all(len(o) % 2 == 0 for o in out)
    # Euler circuit (Hierholzer)
    used, stack, circuit = set(), [(0, None)], []
    while stack:
        v, how = stack[-1]
        while out[v] and out[v][-1][0] in used:
            out[v].pop()
        if out[v]:
            k, w, rev = out[v].pop()
            used.add(k)
            stack.append((w, (k, rev)))
        else:
            stack.pop()
            if how is not None:
                circuit.append((v, how))
    assert len(circuit) == len(edges)
    circuit.reverse()
    tour, left = [], [list(K) for K in reserved]
    last = {v: t for t, (v, _) in enumerate(circuit)}
    for t, (v, (k, rev)) in enumerate(circuit):
        p = edges[k][2]
        if p is None:
            tour.append(left[v].pop())  # one reserved vertex on each arrival by a chain edge
        else:
            tour += p[::-1] if rev else p
        if t == last[v]:                # the others on the last visit to their block
            tour += left[v]
            left[v] = []
    if not edges:
        tour = left[0]
    return tour, B, where, adj


def main():
    rng = random.Random(30)
    for _ in range(3000):
        b = rng.randint(R, 14)
        n = rng.randint(max(3, b), 150)
        order, adj = rng.sample(range(n), n), [set() for _ in range(n)]
        cut = rng.choice((0, .1, .5, 1))
        for x, y in zip(order, order[1:]):
            if rng.random() >= cut:
                adj[x].add(y)
                adj[y].add(x)
        size = sum(map(len, adj)) // 2
        T, B, where, rest = link(n, b, adj)
        assert sorted(T) == list(range(n))
        kept = 0
        for x, y in zip(T, T[1:] + T[:1]):
            if y in rest[x]:
                kept += 1
            else:
                assert abs(where[x] - where[y]) <= 1, (n, b, x, y)
        assert kept >= size - 2 * R * len(B) - 1
    print("3000 random linear forests linked into a tour, losing at most 12 edges per block (+1)")


if __name__ == "__main__":
    main()
