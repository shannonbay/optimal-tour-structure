"""Runs the proof of Theorem 2 of TOUR_BLOCKING.md literally, asserting every inequality it uses.

M has m < s(s+1)/2 edges, H = K_n - M is Hamiltonian, n >= 2s. Claim: H has a Hamiltonian cycle with
winding number <= s. Vertices are labelled by their position along C.

Usage: python few_missing.py proof [runs]    run the proof on random and adversarial M
       python few_missing.py strip [runs]    run the stripping lemma from every admissible start
       python few_missing.py search [runs]   exact search on the same kind of M, independent of the proof
"""
import itertools
import random
import sys
from collections import Counter

rng = random.Random(21)
stats = Counter()


def L(s, t):
    return t * s - t * (t - 1) // 2


def winding(T):
    return sum(x > y for x, y in zip(T, T[1:] + T[:1]))


def check(T, M, S, s):
    assert sorted(T) == sorted(S) and len(T) >= 3, (T, S)
    assert all(y not in M[x] for x, y in zip(T, T[1:] + T[:1]))
    assert winding(T) <= s, (T, s)
    return T


def ham(S, M, forced=None, k=None):
    """Exact search for a Hamiltonian cycle of H[S], through the (possibly missing) edge `forced`
    or of winding number <= k."""
    S = sorted(S)
    n, k = len(S), len(S) if k is None else k
    T = list(forced) if forced else [S[0]]
    start, used, dead = T[0], set(T), {}

    def go(w):
        x = T[-1]
        if len(T) == n:
            return start not in M[x] and w + (x > start) <= k
        key = (frozenset(used), x)
        if w > k or dead.get(key, n + 1) <= w:
            return False
        cand = [y for y in S if y not in used and y not in M[x]]
        cand.sort(key=lambda y: (y - x) % (S[-1] + 1) if k < n else -len(M[y]))
        for y in cand:
            T.append(y)
            used.add(y)
            if go(w + (x > y)):
                return True
            T.pop()
            used.discard(y)
        dead[key] = w
        return False
    return T if go(winding(T) // 2 if not forced else forced[0] > forced[1]) else None


def low_set(S, M, extra=0):
    """i >= 1 vertices of degree <= i + extra in H[S], i < (|S| - extra)/2. If there are none, H[S] is
    Hamiltonian (extra = 0, Chvatal), or has a Hamiltonian cycle through any given edge (extra = 1)."""
    S = set(S)
    deg = sorted((len(S) - 1 - len(M[x] & S), x) for x in S)
    for i in range(1, len(S)):
        if 2 * i < len(S) - extra and deg[i - 1][0] <= i + extra:
            return [x for _, x in deg[:i]]
    return None


def edges(S, M):
    S = set(S)
    return sum(len(M[x] & S) for x in S) // 2


def touching(K, S, M):
    return edges(S, M) - edges(set(S) - set(K), M)


def components(Q, P):
    i0 = next(i for i in range(len(Q)) if Q[i] not in P)
    out, cur = [], []
    for x in Q[i0:] + Q[:i0]:
        if x in P:
            cur.append(x)
        elif cur:
            out.append(cur)
            cur = []
    return out + [cur] if cur else out


def strip(S, Q, M, s, centres, ends=None):
    """The stripping lemma. `ends` = (y_d, y_1) when started from the path y_d, v, y_1 of Q."""
    n, m, b, q = len(S), edges(S, M), len(centres), 0
    nxt = {x: y for x, y in zip(Q, Q[1:] + Q[:1])}
    prv = {y: x for x, y in nxt.items()}
    K = set(centres)
    P = K | {nxt[x] for x in K} | {prv[x] for x in K}
    bonus = ends is not None
    if bonus:
        assert P == K | set(ends)
    while True:
        t = 2 * b + q
        R = set(S) - P
        s0, n0 = s - t, n - len(P)
        gain = touching(K | (set(ends) if bonus else set()), S, M)
        assert gain >= L(s, t)
        assert 1 <= s0 and len(P) <= 3 * b + 2 * q and n0 >= 2 * s0 + 2 + b and K <= P
        if bonus:
            assert touching(K, S, M) - L(s, t) + s0 >= -1
        m0 = edges(R, M)
        assert m0 <= m - gain and 2 * m0 < s0 * (s0 + 1)
        comp = components(Q, P)
        assert len(comp) <= b and sum(len(c) // 2 + 1 for c in comp) <= t
        low = low_set(R, M)
        if low:
            i = len(low)
            assert 2 * i <= s0 and touching(low, R, M) >= L(s0, 2 * i)
            stats["strip: low set"] += 1
            K |= set(low)
            b += i
            P |= {y for x in low for y in (x, nxt[x], prv[x])}
            continue
        for c in comp:
            x, y = c[0], c[-1]
            assert x != y and not {x, y} & K
            blocked = len(M[x] & R) + len(M[y] & R)
            if blocked >= n0 - b + 1:
                assert blocked >= s0 + (s0 + 3)
                at_end = bonus and {x, y} & set(ends)
                stats["strip: blocked" + (" at y" if at_end else "")] += 1
                bonus = bonus and not at_end
                assert prv[x] in R and nxt[y] in R and prv[x] != nxt[y]
                K |= {x, y}
                P |= {prv[x], nxt[y]}
                q += 1
                break
        else:
            stats["strip: done"] += 1
            T = solve(R, ham(R, M), M, s0)
            steps, put = set(range(n0)), {}
            for c in comp:
                if 2 * winding(c) > len(c):
                    c = c[::-1]
                i = next(i for i in sorted(steps) if T[i - 1] not in M[c[0]] and T[i] not in M[c[-1]])
                steps.discard(i)
                put[i] = c
            return check([x for i in range(n0) for x in put.get(i, []) + [T[i]]], M, S, s)


def solve(S, Q, M, s):
    """Q is a Hamiltonian cycle of H[S]. Returns one with winding <= s."""
    S = set(S)
    n, m = len(S), edges(S, M)
    assert n >= 2 * s and 2 * m < s * (s + 1) and s >= 1
    check(Q, M, S, n)
    if n <= 2 * s + 1:
        stats["reversal"] += 1
        return check(Q if 2 * winding(Q) <= n else Q[::-1], M, S, s)

    def g(x):
        return len(M[x] & S)
    v = max(sorted(S), key=g)
    if g(v) <= s - 1:
        stats["theorem 1"] += 1
        return check(ham(S, M, k=s), M, S, s)
    top = max(S) + 1
    Y = sorted((y for y in S - {v} if y not in M[v]), key=lambda y: (y - v) % top)
    d, k = len(Y), n - 2 * s - 2
    assert d == n - 1 - g(v)
    if d <= 2 + k:
        stats["small d"] += 1
        return strip(S, Q, M, s, [v])
    for y in (Y[0], Y[-1]):
        S1 = S - {v, y}
        low = low_set(S1, M)
        if low:
            stats["low set without v, y"] += 1
            assert touching([v] + low, S, M) >= L(s, 2 * len(low) + 2)
            return strip(S, Q, M, s, [v] + low)
        T = solve(S1, ham(S1, M), M, s - 1)
        for i in range(n - 2):
            if y == Y[0] and T[i - 1] in Y and T[i] not in M[y]:
                stats["insert v, y"] += 1
                return check(T[:i] + [v, y] + T[i:], M, S, s)
            if y == Y[-1] and T[i] in Y and T[i - 1] not in M[y]:
                stats["insert y, v"] += 1
                return check(T[:i] + [y, v] + T[i:], M, S, s)
        assert g(y) >= d - 1
    S1 = S - {v}
    low = low_set(S1, M, 1)
    if low:
        stats["low set for the forced edge"] += 1
        assert touching([v] + low, S, M) >= L(s, 2 * len(low) + 2)
        return strip(S, Q, M, s, [v] + low)
    stats["forced edge"] += 1
    U = ham(S1, M, (Y[-1], Y[0]))
    return strip(S, [Y[-1], v] + U[1:], M, s, [v], (Y[-1], Y[0]))


def instance(n, s):
    """Random M with s(s+1)/2 - 1 edges concentrated on a few vertices, avoiding a random tour."""
    m = s * (s + 1) // 2 - 1
    Q = rng.sample(range(n), n)
    keep = {frozenset(e) for e in zip(Q, Q[1:] + Q[:1])}
    M = [set() for _ in range(n)]
    hubs = rng.sample(Q, rng.randrange(0, min(s, n)))
    if rng.random() < .4:
        gap = rng.choice((1, 2, 3))
        hubs = Q[:gap * len(hubs)][::gap]
    pairs = [p for p in itertools.combinations(range(n), 2) if frozenset(p) not in keep]
    rng.shuffle(pairs)
    mode, order = rng.randrange(4), {h: i for i, h in enumerate(hubs)}
    if mode == 0:    # fill the hubs one after another
        pairs.sort(key=lambda p: min(order.get(p[0], 99), order.get(p[1], 99)))
    elif mode == 1:  # edges at hubs first
        pairs.sort(key=lambda p: not (p[0] in order or p[1] in order))
    elif mode == 2:  # edges between hubs, then edges at hubs
        pairs.sort(key=lambda p: -(p[0] in order) - (p[1] in order))
    for x, y in pairs[:m]:
        M[x].add(y)
        M[y].add(x)
    return Q, M


def proof(runs):
    for s in range(2, 8):
        for n in range(2 * s + 2, 2 * s + 6):
            for _ in range(runs):
                Q, M = instance(n, s)
                check(solve(range(n), Q, M, s), M, range(n), s)
            print(f"s={s} n={n}: {runs} M, winding <= s", flush=True)
    print(dict(stats))


def strips(runs):
    for s in range(3, 9):
        for n in range(2 * s + 2, 2 * s + 5):
            for _ in range(runs):
                Q, M = instance(n, s)
                S = range(n)
                v = max(S, key=lambda x: len(M[x]))
                i = Q.index(v)
                a, z = Q[i - 1], Q[(i + 1) % n]
                if len(M[v]) >= 2 * s - 1:
                    strip(S, Q, M, s, [v])
                if len(M[v]) >= s and touching({a, v, z}, S, M) >= 2 * s - 1:
                    strip(S, Q, M, s, [v], (a, z))
                by = sorted(S, key=lambda x: -len(M[x]))
                for b in range(2, s // 2 + 1):
                    if touching(by[:b], S, M) >= L(s, 2 * b):
                        strip(S, Q, M, s, by[:b])
            print(f"s={s} n={n}: {runs} M", flush=True)
    print(dict(stats))


def search(runs):
    for s in range(2, 6):
        for n in range(2 * s + 2, 2 * s + 5):
            for _ in range(runs):
                Q, M = instance(n, s)
                T = ham(range(n), M, k=s)
                assert T, (n, s, M)
                check(T, M, range(n), s)
            print(f"s={s} n={n}: {runs} M have winding <= s", flush=True)


if __name__ == "__main__":
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    {"proof": proof, "strip": strips, "search": search}[sys.argv[1]](runs)
