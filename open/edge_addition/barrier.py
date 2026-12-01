"""Brute-force checks for BARRIER.md.

Usage: python barrier.py
"""
import itertools
from collections import Counter

# read-out gadget: p, q lie on a strand of the rest and each has one edge elsewhere. g, h, h's partner k are inside.
# v and w are slot vertices with a private tail, and one slot each: the gadget edge, or an RS edge outside.
EDGES = [("p", "q"), ("p", "g"), ("g", "h"), ("h", "k"), ("k", "q"), ("g", "v"), ("k", "w")]
NEED = {"p": 1, "q": 1, "g": 2, "h": 2, "k": 2, "v": 1, "w": 1}


def gadget():
    best = Counter()
    for n in range(len(EDGES) + 1):
        for E in itertools.combinations(EDGES, n):
            deg = Counter(x for e in E for x in e)
            if any(deg[x] > NEED[x] for x in NEED):
                continue
            # an outside (RS) edge may use the slot of v or w if the gadget does not
            for rs in itertools.product((0, 1), repeat=2):
                if deg["v"] + rs[0] > 1 or deg["w"] + rs[1] > 1:
                    continue
                miss = sum(NEED[x] - deg[x] for x in "pqghk") + 1 - deg["v"] - rs[0] + 1 - deg["w"] - rs[1]
                best[(frozenset(E), rs)] = miss
    zero = [k for k, m in best.items() if m == 0]
    assert len(zero) == 2
    for E, rs in zero:
        print("no missing degree:", sorted(E), "outside edges at v, w:", rs)
    bit0 = [k for k in zero if ("p", "q") in k[0]]
    bit1 = [k for k in zero if ("p", "q") not in k[0]]
    assert bit0[0][1] == (0, 0) and bit1[0][1] == (1, 1)
    # without the middle vertex h there is a third, unwanted state
    E2 = [("p", "q"), ("p", "g"), ("g", "k"), ("k", "q"), ("g", "v"), ("k", "w")]
    bad = 0
    for n in range(len(E2) + 1):
        for E in itertools.combinations(E2, n):
            deg = Counter(x for e in E for x in e)
            if all(deg[x] == NEED[x] for x in "pqgk") and deg["v"] <= 1 and deg["w"] <= 1:
                bad += 1
    print("states without the middle vertex:", bad)
    assert bad == 3


if __name__ == "__main__":
    gadget()
