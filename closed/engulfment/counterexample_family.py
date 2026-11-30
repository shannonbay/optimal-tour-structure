"""Metric counterexamples to "C_min is contained in G'_k", for all N >= 5, 3 <= k <= N-2.

Construction and proof: COUNTEREXAMPLE_THEOREM.md
Usage: python closed/engulfment/counterexample_family.py verify
       python closed/engulfment/counterexample_family.py show N k
`verify` needs scipy for its MILP checks.
"""
import itertools
import sys


def E(a, b):
    return (a, b) if a < b else (b, a)


def dist_edges(n, s):
    return {E(i, (i + s) % n) for i in range(n)}


def harary(n, k):
    """Harary graph: differences 1..k//2, plus n//2 if k is odd. Min degree k."""
    F = set().union(*(dist_edges(n, d) for d in range(1, k // 2 + 1)))
    if k % 2:
        F |= {E(i, (i + n // 2) % n) for i in range((n + 1) // 2)}
    return F


def construction(n, k):
    """Return (F, a, L): {a, a+L} is an edge of F and its shift {a-1, a+L-1} is not.

    The same construction as `counterexample` in lean/TourSuperclass/Counterexample.lean.
    """
    F = harary(n, k)
    if n % 2 and k % 2:
        return F, 0, n // 2
    s, t = (k // 2, k // 2 + 1) if k % 2 == 0 else (n // 2, (k + 1) // 2)
    F = (F - {E(0, s), E(t, s + t)}) | {E(0, t), E(s, s + t)}
    return F, 1, s


def build(n, k):
    """Return (weights, C, F): C the unique optimal tour, F the unique optimal G'_k."""
    assert n >= 5 and 3 <= k <= n - 2
    F, a, L = construction(n, k)

    def q(i):
        return (a + i) % n
    e = E(q(-1), q(L - 1))
    C = (dist_edges(n, 1) - {E(q(-1), q(0)), E(q(L - 1), q(L))}) | {E(q(0), q(L)), e}
    W = {f: 7 if f == e else 4 if f in C else 6 if f in F else 8
         for f in itertools.combinations(range(n), 2)}
    return W, C, F


def is_ham_cycle(n, edges):
    adj = {v: [] for v in range(n)}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    if any(len(a) != 2 for a in adj.values()):
        return False
    prev, cur, steps = None, 0, 0
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        prev, cur, steps = cur, nxt, steps + 1
        if cur == 0:
            return steps == n


def check_structure(n, k):
    """Check every hypothesis the proof uses."""
    W, C, F = build(n, k)
    e = [f for f in W if W[f] == 7]
    assert len(e) == 1 and e[0] in C and e[0] not in F
    assert is_ham_cycle(n, C) and C - set(e) <= F
    assert dist_edges(n, 1) <= F and is_ham_cycle(n, dist_edges(n, 1))
    assert min(sum(v in f for f in F) for v in range(n)) >= k
    assert len(F) == (k * n + 1) // 2


def brute(n, k):
    """Exhaustive over tours and edge subsets; uses only the repo's definition of G'_k."""
    W, C, F = build(n, k)
    tours = {}
    for p in itertools.permutations(range(1, n)):
        if p[0] < p[-1]:
            t = (0,) + p
            s = frozenset(E(t[i], t[(i + 1) % n]) for i in range(n))
            tours[s] = sum(W[f] for f in s)
    m = min(tours.values())
    assert [s for s, w in tours.items() if w == m] == [frozenset(C)]
    edges = list(W)
    star = [sum(1 << i for i, f in enumerate(edges) if v in f) for v in range(n)]
    tour_masks = [sum(1 << i for i, f in enumerate(edges) if f in s) for s in tours]
    best, opt = float("inf"), []
    for size in range(len(edges) + 1):
        if size * min(W.values()) > best:
            break
        for c in itertools.combinations(range(len(edges)), size):
            w = sum(W[edges[i]] for i in c)
            if w > best:
                continue
            mask = sum(1 << i for i in c)
            if any(bin(mask & s).count("1") < k for s in star):
                continue
            if not any(t & mask == t for t in tour_masks):
                continue
            if w < best:
                best, opt = w, []
            opt.append({edges[i] for i in c})
    assert opt == [F] and not C <= F


def solver_check(n, k):
    """Held-Karp counting optimal tours; MILP for G'_k, then again with F excluded."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    W, C, F = build(n, k)
    D = {(1 << j, j): (W[E(0, j)], 1) for j in range(1, n)}

    def combine(options):
        b = min(options)[0]
        return b, sum(c for x, c in options if x == b)
    for size in range(2, n):
        for S in itertools.combinations(range(1, n), size):
            m = sum(1 << v for v in S)
            for j in S:
                D[m, j] = combine([(D[m ^ (1 << j), i][0] + W[E(i, j)], D[m ^ (1 << j), i][1])
                                   for i in S if i != j])
    m = (1 << n) - 2
    b, count = combine([(D[m, j][0] + W[E(j, 0)], D[m, j][1]) for j in range(1, n)])
    assert b == sum(W[f] for f in C) and count == 2  # one tour, two directions

    # Dropping the tour constraint only enlarges the feasible set, and F contains a tour.
    edges = list(W)
    cost = np.array([W[f] for f in edges], float)
    x = np.array([float(f in F) for f in edges])
    deg = LinearConstraint(np.array([[float(v in f) for f in edges] for v in range(n)]), k, np.inf)
    not_f = LinearConstraint((1 - 2 * x)[None, :], 1 - x.sum(), np.inf)
    kw = dict(integrality=np.ones(len(edges)), bounds=Bounds(0, 1))
    first = milp(cost, constraints=[deg], **kw)
    second = milp(cost, constraints=[deg, not_f], **kw)
    target = sum(W[f] for f in F)
    assert first.status == 0 and round(first.fun) == target
    assert second.status == 0 and round(second.fun) > target
    assert not C <= F


def verify():
    pairs = [(n, k) for n in range(5, 41) for k in range(3, n - 1)]
    for n, k in pairs:
        check_structure(n, k)
    print(f"proof hypotheses hold for all {len(pairs)} pairs with 5 <= N <= 40", flush=True)
    for n in (5, 6, 7):
        for k in range(3, n - 1):
            brute(n, k)
            print(f"brute force confirms N={n} k={k}", flush=True)
    for n in range(5, 13):
        for k in range(3, n - 1):
            solver_check(n, k)
        print(f"Held-Karp + MILP confirm all k for N={n}", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["show"] and len(sys.argv) == 4:
        W, C, F = build(int(sys.argv[2]), int(sys.argv[3]))
        print("weights:", W)
        print("C_min:", sorted(C), "weight", sum(W[f] for f in C))
        print("G'_k:", sorted(F), "weight", sum(W[f] for f in F))
        print("in C_min but not G'_k:", C - F)
    elif sys.argv[1:] == ["verify"]:
        verify()
    else:
        sys.exit(__doc__)
