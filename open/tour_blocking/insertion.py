"""The insertion proof of the degree and edge-count theorems, run literally (issue #21, TOUR_BLOCKING.md).

A cycle is a list of vertices; vertex labels are positions along C. descents(T) is its winding number around C.
Every inequality the proof uses is asserted. "search" is independent of the proof.

Usage: python insertion.py degree | stuck | edges | search
"""
import collections
import itertools
import random
import sys

rng = random.Random(21)
stats = collections.Counter()


def descents(T):
    return sum(T[i - 1] > T[i] for i in range(len(T)))


def check(T, M, verts, k):
    assert sorted(T) == sorted(verts)
    assert all(T[i] not in M[T[i - 1]] for i in range(len(T)))
    assert descents(T) <= k, (descents(T), k)


def insert_path(T, P, M, avoid=()):
    """Insert path P into a random arc x -> y with x ~ P[0], y ~ P[-1] and x, y not in avoid. None if there is none."""
    ok = [i for i in range(len(T)) if T[i - 1] not in M[P[0]] and T[i] not in M[P[-1]]
          and T[i - 1] not in avoid and T[i] not in avoid]
    if not ok:
        return None
    i = rng.choice(ok)
    new = T[:i] + P + T[i:]
    if len(P) == 1:
        assert descents(new) <= descents(T) + 1
    return new


def ham_path(V, s, t, M, ok=lambda path: True):
    """Hamiltonian s-t path of H[V] satisfying ok."""
    def go(p, left):
        if not left:
            q = p + [t]
            return q if t not in M[p[-1]] and ok(q) else None
        for v in left:
            if v not in M[p[-1]]:
                r = go(p + [v], [x for x in left if x != v])
                if r:
                    return r
        return None
    mid = [v for v in V if v not in (s, t)]
    rng.shuffle(mid)
    r = go([s], mid)
    assert r
    return r


def replace_run(T, v, M, N):
    """v not in T, descents(T) > |M(v) & T|: put v between two non-M(v) vertices of one run. Returns tour, removed."""
    def key(x):
        return (x - v) % N
    n, k = len(T), descents(T)
    start = next(i for i in range(n) if key(T[i - 1]) < key(T[i]))
    T = T[start:] + T[:start]  # starts just after an ascent, so runs do not wrap around
    i, options = 0, []
    while i < n:
        j = i
        while j + 1 < n and key(T[j]) > key(T[j + 1]):
            j += 1
        good = [h for h in range(i, j + 1) if T[h] not in M[v]]
        options += zip(good, good[1:])
        i = j + 1
    assert options, "counting argument failed"
    g, h = rng.choice(options)
    U, P = T[:g + 1] + [v] + T[h:], T[g + 1:h]
    assert descents(U) == k - len(P)
    return U, P


def finish(U, P, M, N, a):
    """U and P partition the vertices, descents(U) <= a+1-|P|, degrees of M are <= a, and there are >= 2a+4 vertices."""
    P = list(P)
    while True:
        assert descents(U) <= a + 1 - len(P)
        for w in P:
            new = insert_path(U, [w], M)
            if new:
                U = new
                P.remove(w)
                break
        else:
            break
    if not P:
        return U
    b, n = len(P), len(U)
    assert 4 <= b <= a and all(2 * len(M[w] & set(P)) <= b - 4 for w in P)
    for i in range(n):
        for w, w2 in itertools.permutations(P, 2):
            if U[i - 1] not in M[w] and U[i] not in M[w2]:
                stats["two ends"] += 1
                new = U[:i] + ham_path(P, w, w2, M) + U[i:]
                assert descents(new) <= descents(U) + b
                return new
    stats["segment swap"] += 1
    Z = {x for x in U if set(P) <= M[x]}
    Y = {x for x in U if x not in Z}
    q = a - len(Z)
    assert q >= 0 and len(Y) >= q + 4 and 0 <= len(Z) - len(Y) <= b - 4 - 2 * q
    good = [y for y in U if len(set(P) - M[y]) >= 2]
    assert len(good) >= 4
    i = U.index(rng.choice(good))
    U = U[i:] + U[:i]
    c = next(j for j in range(1, n) if U[j] in Y) - 1
    assert 1 <= c <= b - 3
    S, y, y2, k = U[1:c + 1], U[0], U[c + 1], descents(U)
    w2 = rng.choice([w for w in P if w not in M[y2]])
    w = rng.choice([w for w in P if w not in M[y] and w != w2])
    ascents = 1 if c == 1 else 2
    assert c == 1 or 2 * q <= b - 5
    cut = {x: (x - y) % N for x in P}
    path = ham_path(P, w, w2, M, lambda r: sum(cut[i] < cut[j] for i, j in zip(r, r[1:])) >= ascents)
    stats[f"c={c}"] += 1
    R = [y] + path + U[c + 1:]
    new = insert_path(R, S, M, avoid=set(P))
    assert all(descents(R[:i] + S + R[i:]) <= k + b for i in range(len(R))
               if R[i - 1] not in M[S[0]] and R[i] not in M[S[-1]])
    assert new is not None and descents(new) <= k + b
    return new


def fill(N, a, mode):
    """A missing graph with maximum degree <= a, filled greedily in a random or adversarial order."""
    M = [set() for _ in range(N)]
    pairs = list(itertools.combinations(range(N), 2))
    rng.shuffle(pairs)
    if mode == 1:
        pairs.sort(key=lambda e: min(e[1] - e[0], N - e[1] + e[0]))
    elif mode == 2:
        lab = [rng.randrange(N // (a + 1) + 1) for _ in range(N)]
        pairs.sort(key=lambda e: lab[e[0]] != lab[e[1]])
    elif mode == 3:
        lab = [2 * rng.randrange(N // (2 * a + 1) + 1) + rng.randrange(2) for _ in range(N)]
        pairs.sort(key=lambda e: lab[e[0]] ^ lab[e[1]] != 1)
    for u, v in pairs:
        if len(M[u]) < a and len(M[v]) < a:
            M[u].add(v)
            M[v].add(u)
    return M


def dirac(V, M):
    """Hamiltonian cycle by Palmer's reversals. Each step removes a bad arc, since all degrees are >= |V|/2."""
    T = V[:]
    rng.shuffle(T)
    n = len(T)
    while True:
        i = next((i for i in range(n) if T[i] in M[T[i - 1]]), None)
        if i is None:
            return T
        T = T[i:] + T[:i]  # the bad arc is T[-1] -> T[0]
        j = next(j for j in range(1, n) if T[j] not in M[T[0]] and T[j - 1] not in M[T[-1]])
        T = T[:j][::-1] + T[j:]


def degree(trials=6000):
    for _ in range(trials):
        a = rng.randint(1, 9)
        N = 2 * a + 4 + rng.choice([0, 0, 1, 2, 3, rng.randint(0, 3 * a)])
        M = fill(N, a, rng.randrange(4))
        order = list(range(N))
        rng.shuffle(order)
        T = dirac(order[:2 * a + 3], M)
        if descents(T) > a + 1:
            T = T[::-1]
        check(T, M, order[:2 * a + 3], a + 1)
        for i in range(2 * a + 3, N):
            v, verts = order[i], set(order[:i + 1])
            R = [M[x] & verts for x in range(N)]
            if descents(T) <= a:
                T = insert_path(T, [v], R)
                stats["spare winding"] += 1
            else:
                U, P = replace_run(T, v, R, N)
                stats["block" if P else "direct"] += 1
                T = finish(U, P, R, N, a)
            check(T, M, verts, a + 1)
    print(f"{trials} missing graphs, 1 <= a <= 9, N >= 2a+4: all tours have winding <= a+1.", dict(stats))


def stuck(trials=20000):
    """States (U, P) satisfying the invariant of finish(), built so that inserting single vertices is blocked."""
    for _ in range(trials):
        b = rng.randint(4, 10)
        a = rng.randint(b, b + 6)
        q = rng.randint(0, (b - 4) // 2)
        z = a - q
        ymin = a + 4 - b + q
        ny = rng.randint(ymin, z)
        n = z + ny
        N = n + b
        lab = rng.sample(range(N), N)
        if rng.random() < .3:  # P high or low in the order
            lab.sort(reverse=rng.random() < .5)
        rest, P = lab[:n], lab[n:]
        k = rng.randint(1, a + 1 - b)  # U is made of k increasing pieces
        piece = {x: rng.randrange(k) for x in rest}
        U = sorted(rest, key=lambda x: (piece[x], x))
        gaps = [1] * ny
        for _ in range(z - ny):
            gaps[rng.randrange(ny) if rng.random() < .5 else 0] += 1
        Z, i = [], 0
        for g in gaps:
            Z += U[i + 1:i + 1 + g]
            i += g + 1
        M = [set() for _ in range(N)]
        arcs = {frozenset((U[i - 1], U[i])) for i in range(n)}
        pairs = list(itertools.combinations(range(N), 2))
        rng.shuffle(pairs)
        for u, v in [(x, p) for x in Z for p in P] + pairs[:rng.choice([0, len(pairs)])]:
            if len(M[u]) < a and len(M[v]) < a and frozenset((u, v)) not in arcs:
                M[u].add(v)
                M[v].add(u)
        check(U, M, rest, a + 1 - b)
        T = finish(U, P, M, N, a)
        check(T, M, range(N), a + 1)
        stats["states"] += 1
    print("constructed stuck states: all resolved.", dict(stats))


def edges(trials=20000):
    worst = collections.Counter()
    for _ in range(trials):
        m = rng.randint(1, 15)
        N = 3 * m + 2
        M = [set() for _ in range(N)]
        smallest = next(s for s in range(2, 9) if s * (s - 1) // 2 >= m)
        pool = rng.sample(range(N), min(N, smallest + rng.choice([0, 1, 2, rng.randint(0, 2 * m)])))
        if rng.random() < .3:  # consecutive along C
            pool = list(range(len(pool)))
        for u, v in rng.sample(list(itertools.combinations(pool, 2)), m):
            M[u].add(v)
            M[v].add(u)
        left, removed, D = set(range(N)), [], 0
        while any(M[x] & left for x in left):
            x = min((x for x in left if M[x] & left), key=lambda x: len(M[x] & left))
            D = max(D, len(M[x] & left))
            removed.append(x)
            left.discard(x)
        assert D * (D + 1) // 2 <= m
        T = sorted(left)
        for v in reversed(removed):
            if descents(T) <= D:
                T = insert_path(T, [v], M)
            else:
                U, P = replace_run(T, v, M, N)
                stats["block" if P else "direct"] += 1
                T = insert_path(U, P, M) if P else U
            assert T
            check(T, M, T, D + 1)
        check(T, M, range(N), D + 1)
        worst[m] = max(worst[m], descents(T))
    print("N = 3m+2: every tour has winding <= degeneracy + 1.", dict(stats), "worst winding by m:", sorted(worst.items()))


def forward(n, M, k):
    """Exact search: does H have a Hamiltonian cycle with winding number <= k?"""
    full, seen = (1 << n) - 1, {}

    def go(pos, used):
        v = pos % n
        if used == full:
            return pos + (n - v) % n <= k * n and 0 not in M[v]
        if seen.get((used, v), k * n) <= pos:
            return False
        seen[used, v] = pos
        return any(go(pos + d, used | 1 << (v + d) % n) for d in range(1, min(n, k * n - pos))
                   if not used >> (v + d) % n & 1 and (v + d) % n not in M[v])
    return go(0, 1)


def search(per=1000):
    for a, ns in ((1, range(6, 13)), (2, range(8, 14)), (3, range(10, 14)), (4, (12, 13)), (5, (14,))):
        for n in ns:
            for _ in range(per):
                M = fill(n, a, rng.randrange(4))
                assert forward(n, M, a + 1), (n, a, M)
            K = [set(range(a + 1)) - {x} if x <= a else set() for x in range(n)]
            assert not forward(n, K, a) and forward(n, K, a + 1)  # the clique needs exactly a+1
            print(f"a={a} N={n}: {per} random and adversarial M all have winding <= a+1", flush=True)


if __name__ == "__main__":
    {"degree": degree, "stuck": stuck, "edges": edges, "search": search}[sys.argv[1]]()
