"""The interface lemma of BARRIER.md: CNF formulas as linear forests, with outputs. Exact checks.

Usage: python barrier.py
"""
import itertools
import random

from layers import solve


class Builder:
    def __init__(self):
        self.n, self.E, self.leaves = 0, [], 0

    def vertex(self):
        self.n += 1
        return self.n - 1

    def edge(self, a, b):
        assert a != b and (min(a, b), max(a, b)) not in self.E
        self.E.append((min(a, b), max(a, b)))

    def tailed(self):
        """A vertex with a private leaf: one free place."""
        v, leaf = self.vertex(), self.vertex()
        self.edge(v, leaf)
        self.leaves += 1
        return v


def build(clauses, nvars, outputs=()):
    """clauses: tuples of nonzero integers (DIMACS). Returns the builder, slots {var: (v, v')}, and for every
    variable the list of its F edges and of its T edges."""
    B, blocks = Builder(), {x: [] for x in range(1, nvars + 1)}
    state = {x: ([], []) for x in blocks}
    for c in clauses:
        ends = []
        for lit in c:
            p, q, u, w = B.vertex(), B.vertex(), B.tailed(), B.tailed()
            ends.append((p, q))
            # a block is entered at its first and left at its last vertex, by T edges
            chain = (p, q, u, w) if lit > 0 else (u, p, q, w)
            F, T = state[abs(lit)]
            F += [(chain[0], chain[1]), (chain[2], chain[3])]
            T += [(chain[1], chain[2])]
            blocks[abs(lit)].append(chain)
        for (_, q), (p, _) in zip(ends, ends[1:] + ends[:1]):
            mid = B.vertex()  # degree 2, so both of its edges are forced
            B.edge(q, mid)
            B.edge(mid, p)
    slots = {}
    for x, bl in blocks.items():
        F, T = state[x]
        for a, b in zip(bl, bl[1:]):
            T.append((a[3], b[0]))
        if x in outputs:
            c0, c1, v, w = B.tailed(), B.tailed(), B.tailed(), B.tailed()
            F += [(v, c0), (c1, w)]
            T += [(c0, bl[0][0]), (bl[-1][3], c1)]
            slots[x] = (v, w)
        elif bl:
            T.append((bl[-1][3], bl[0][0]))
        for e in F + T:
            B.edge(*e)
    return B, slots, state


def satisfiable(clauses, nvars, fixed=None):
    return any(all(any(a[abs(l) - 1] == (l > 0) for l in c) for c in clauses)
               for a in itertools.product((False, True), repeat=nvars)
               if all(a[x - 1] == b for x, b in (fixed or {}).items()))


def fewest_unsat(clauses, nvars):
    return min(sum(not any(a[abs(l) - 1] == (l > 0) for l in c) for c in clauses)
               for a in itertools.product((False, True), repeat=nvars))


def excess(B, E=None):
    """Total missing degree of the largest linear forest, minus one for every leaf."""
    return 2 * B.n - 2 * solve(B.n, E or B.E, 2, True) - B.leaves


def main():
    rng = random.Random(32)
    sat = unsat = 0
    for _ in range(120):
        nv = rng.randint(1, 4)
        cl = [tuple(rng.choice((1, -1)) * x for x in rng.sample(range(1, nv + 1), rng.randint(1, min(3, nv))))
              for _ in range(rng.randint(1, 7))]
        B, _, _ = build(cl, nv)
        assert max(map(sum, zip(*[[(v in e) for v in range(B.n)] for e in B.E]))) <= 3
        ex, k = excess(B), fewest_unsat(cl, nv)
        assert (ex == 0) == (k == 0)
        assert k <= 2 * ex * len(cl)
        sat, unsat = sat + (k == 0), unsat + (k > 0)
    print(f"no outputs: excess 0 exactly when satisfiable ({sat} satisfiable, {unsat} not)")
    # outputs: forcing the slots of x to be used inside (bit 0) or outside (bit 1)
    for _ in range(60):
        nv = rng.randint(1, 3)
        cl = [tuple(rng.choice((1, -1)) * x for x in rng.sample(range(1, nv + 1), rng.randint(1, nv)))
              for _ in range(rng.randint(1, 4))]
        out = [x for x in range(1, nv + 1) if any(x in map(abs, c) for c in cl)]
        for bits in itertools.product((False, True), repeat=len(out)):
            B, slots, _ = build(cl, nv, out)
            for x, b in zip(out, bits):
                if b:  # two outside vertices, each with its own leaf, one for each slot
                    for v in slots[x]:
                        B.edge(v, B.tailed())
            fixed = dict(zip(out, bits))
            used = B.E
            ex = excess(B, used)
            assert (ex == 0) == satisfiable(cl, nv, fixed), (cl, fixed, ex)
    print("outputs: the slots are free exactly for the assignments that satisfy the formula")
    # two disjoint induced matchings, guarded by formulas: only the matching of a satisfiable formula can be used
    for phi in itertools.product((0, 1), repeat=2):
        # bits 1..4 for the vertices a0, b0, a1, b1 of a path a0 b0 a1 b1 whose matchings are {a0 b0} and {a1 b1}
        cl = [(1, -2), (-1, 2), (3, -4), (-3, 4), (1, 3), (-1, -3)]
        cl += [] if phi[0] else [(-1,)]
        cl += [] if phi[1] else [(-3,)]
        B, slots, _ = build(cl, 4, (1, 2, 3, 4))
        rs = [(1, 2), (2, 3), (3, 4)]  # edges of G_0; each matching is induced
        copies = {}
        for a, b in rs:
            for j in (0, 1):
                B.edge(slots[a][j], slots[b][j])
                copies.setdefault((a, b), []).append(tuple(sorted((slots[a][j], slots[b][j]))))
        ex = excess(B)
        drop = [excess(B, [e for e in B.E if e not in copies[m]]) for m in ((1, 2), (3, 4))]
        print(f"formulas satisfiable: {phi}: excess {ex}; without M_1: {drop[0]}; without M_2: {drop[1]}", flush=True)
        assert (ex == 0) == any(phi)
        assert (drop[0] == 0) == bool(phi[1]) and (drop[1] == 0) == bool(phi[0])


if __name__ == "__main__":
    main()
