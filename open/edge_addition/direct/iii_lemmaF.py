"""Lemma III.11 (Lemma F of DIRECT.md), full conclusion, by brute force (DIRECT_III.md).

Random graphs Q made of two disjoint paths P_a: a -> a', P_b: b -> b' (a != a', b != b'), chords, rungs and small
components attached to the paths. For every Q without a Z- or X-event between (a, b) and (a', b'), every partition
(A, B) of V(Q) with Q[A], Q[B] connected, a in A, b in B and {a', b'} split must be clean: a' in A, P_a and the
components attached to P_a only in A, P_b and those attached to P_b only in B, no component attached to both.
Usage: python iii_lemmaF.py [cases]
"""
import random
import sys

from iii_lib import BG, event


def instance(rng):
    la, lb = rng.randint(1, 4), rng.randint(1, 4)
    Pa = list(range(la + 1))
    Pb = list(range(la + 1, la + lb + 2))
    n = la + lb + 2
    E = set(zip(Pa, Pa[1:])) | set(zip(Pb, Pb[1:]))
    extra = rng.randint(0, max(0, 10 - n))
    comp_of = {}
    for i in range(extra):
        v = n + i
        if i and rng.random() < .4:
            u = rng.randrange(n, v)
            E.add((u, v))
            comp_of[v] = comp_of[u]
        else:
            comp_of[v] = v
    n += extra
    rail = Pa + Pb
    # attach each off-path component somewhere; extra attachments at random
    roots = {}
    for v, c in comp_of.items():
        roots.setdefault(c, []).append(v)
    for c, vs in roots.items():
        mode = rng.random()
        targets = Pa if mode < .4 else Pb if mode < .8 else rail
        E.add((rng.choice(vs), rng.choice(targets)))
        for _ in range(rng.randint(0, 2)):
            E.add((rng.choice(vs), rng.choice(targets)))
    for _ in range(rng.randint(0, 4)):
        x, y = rng.sample(rail, 2)
        E.add((x, y))
    E = {tuple(sorted(e)) for e in E if e[0] != e[1]}
    return n, E, Pa, Pb


def main():
    want = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(11)
    free = parts = withcomp = 0
    tried = 0
    stats = {'Z': 0, 'X': 0}
    while free < want:
        tried += 1
        n, E, Pa, Pb = instance(rng)
        g = BG(n, E)
        a, a2, b, b2 = Pa[0], Pa[-1], Pb[0], Pb[-1]
        ev = event(g, (a, b), (a2, b2))
        if ev:
            stats[ev] += 1
            continue
        free += 1
        mPa = sum(1 << v for v in Pa)
        mPb = sum(1 << v for v in Pb)
        rest = g.full & ~mPa & ~mPb
        cs = g.comps(rest)
        withcomp += bool(cs)
        both = [c for c in cs if g.touch(c, mPa) and g.touch(c, mPb)]
        assert not both, ("component attached to both without event", n, E)
        onA = mPa | sum(c for c in cs if g.touch(c, mPa))
        onB = mPb | sum(c for c in cs if g.touch(c, mPb))
        for A in range(1 << n):
            if not (A >> a & 1) or (A >> b & 1):
                continue
            B = g.full & ~A
            if ((A >> a2) & 1) == ((A >> b2) & 1):
                continue
            if not g.conn(A) or not g.conn(B):
                continue
            parts += 1
            assert (A >> a2) & 1, ("swapped split without event", n, E, bin(A))
            assert onA & ~A == 0 and onB & A == 0, ("not clean", n, E, bin(A))
    print(f"Lemma F: {tried} random two-path graphs, {stats} with events; {free} event-free "
          f"({withcomp} with attached components): all {parts} split partitions with connected sides are clean")


if __name__ == "__main__":
    main()
