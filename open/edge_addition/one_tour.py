"""Checks every step of the sufficient direction in UNIVERSAL.md ("Which graphs have one good tour") on random
instances: blocks (i), 2-sums (ii), type-I graphs (iii), strips and fans (iv).

Usage: python one_tour.py blocks | sums | type1 | pieces
"""
import itertools
import random
import sys
from collections import Counter

import networkx as nx


def conn(S, A):
    return len(A) > 0 and nx.is_connected(S.subgraph(A))


def bonds(S):
    V = list(S)
    for m in range(1, 1 << (len(V) - 1)):
        A = {V[i] for i in range(len(V)) if m >> i & 1}
        B = set(V) - A
        if conn(S, A) and conn(S, B):
            yield A, B


def cross(order, A):
    return sum((x in A) != (y in A) for x, y in zip(order, order[1:] + order[:1]))


def k_of(S, order):
    return max((cross(order, A) for A, _ in bonds(S)), default=0)


def adj(n, a, b):
    return (a - b) % n in (1, n - 1)


def crosses(e, f):
    (a, b), (c, d) = e, f
    return len({a, b, c, d}) == 4 and (a < c < b) != (a < d < b)


def type_one(n, rng, allowed=lambda e: True, density=1.0):
    """Random type-I graph on the cycle 0, ..., n-1 with its crossing pairs; crossing chords are favoured."""
    chords, quads, busy = [], [], set()
    cand = [e for e in itertools.combinations(range(n), 2) if not adj(n, *e) and allowed(e)]
    tries = []
    for a, b in rng.sample(cand, len(cand)):         # first try whole crossing pairs
        for s in rng.sample((1, -1), 2):
            for t in rng.sample((1, -1), 2):
                tries.append(((a, b), tuple(sorted(((a + s) % n, (b + t) % n)))))
    for e, f in tries:
        if f not in cand or not crosses(e, f) or e in chords or f in chords:
            continue
        if any(crosses(x, y) for x in (e, f) for y in chords) or rng.random() > density:
            continue
        chords += [e, f]
        quads.append((e, f))
        busy |= {e, f}
    for e in rng.sample(cand, len(cand)):
        if e not in chords and not any(crosses(e, c) for c in chords) and rng.random() < density:
            chords.append(e)
    S = nx.cycle_graph(n)
    S.add_edges_from(chords)
    return S, quads


def used(quads, A):
    F = []
    for e, f in quads:
        if e[0] in A and e[1] in A and f[0] not in A and f[1] not in A:
            F.append((e, f))
        elif f[0] in A and f[1] in A and e[0] not in A and e[1] not in A:
            F.append((f, e))
    return F


def analyse(n, S, quads, A):
    """Checks (iii) for the partition (A, rest). Returns r, p, q, F and the regions."""
    B = set(range(n)) - A
    p, q = nx.number_connected_components(S.subgraph(A)), nx.number_connected_components(S.subgraph(B))
    r = cross(list(range(n)), A) // 2
    F = used(quads, A)
    assert len(F) >= r + 1 - p - q
    # a used pair cuts the cycle at its two steps; regions are the classes of vertices
    cls = {v: [] for v in range(n)}
    for (a, b), (c, d) in F:
        if not (adj(n, a, c) and adj(n, b, d)):
            c, d = d, c
        assert adj(n, a, c) and adj(n, b, d)
        # sides: {a, d} near and {c, b} far; walk from c away from a until b
        step = (c - a) % n
        step = 1 if step == 1 else -1
        far, x = set(), c
        while True:
            far.add(x)
            if x == b:
                break
            x = (x + step) % n
        assert a not in far and d not in far
        for v in range(n):
            cls[v].append(v in far)
    regions = {}
    for v, key in cls.items():
        regions.setdefault(tuple(key), set()).add(v)
    assert len(regions) == len(F) + 1
    R = nx.Graph()
    R.add_nodes_from(regions)
    R.add_edges_from((x, y) for x, y in itertools.combinations(regions, 2) if sum(i != j for i, j in zip(x, y)) == 1)
    assert nx.is_tree(R)
    for key, X in regions.items():
        d = R.degree(key)
        pX, qX = (nx.number_connected_components(S.subgraph(X & Y)) for Y in (A, B))
        if F:
            assert pX + qX >= max(2, (d + 1) // 2 + 1), (n, S.edges, A, X, d, pX, qX)
    leaves = sum(R.degree(x) == 1 for x in R)
    assert leaves <= 2 + 2 * (p + q - 2)
    return r, p, q, F, regions, R


def crossed_ladder_model(n, S, A, F, regions, R):
    """For a path of regions, builds the branch sets of X_{|F|+1} and checks them. Returns |F| + 1."""
    if not F:
        return 1
    ends = [x for x in R if R.degree(x) <= 1]
    path = nx.shortest_path(R, ends[0], ends[-1])
    cyc = nx.cycle_graph(n)
    cols = []
    for x, y in zip(path, path[1:]):
        i = next(i for i in range(len(x)) if x[i] != y[i])
        (a, b), (c, d) = F[i]
        if not (adj(n, a, c) and adj(n, b, d)):
            c, d = d, c
        one, two = [a, d], [c, b]
        if a not in regions[x]:
            one, two = two, one
        assert set(one) <= regions[x] and set(two) <= regions[y]
        # columns in corresponding rails: steps of C go from one[k] to two[k]
        if not adj(n, one[0], two[0]):
            two.reverse()
        assert adj(n, one[0], two[0]) and adj(n, one[1], two[1])
        cols.append((x, one, y, two))
    model = []
    for k, x in enumerate(path):
        right = cols[k][1] if k < len(cols) else None
        left = cols[k - 1][3] if k else None
        if left and right:
            # rails run along C inside the region
            G = cyc.subgraph(regions[x])
            sets = []
            for v in left:
                comp = nx.node_connected_component(G, v)
                hit = [w for w in right if w in comp]
                assert hit
                sets.append((v, comp))
            if sets[0][1] == sets[1][1]:
                return None                       # cannot happen, see the assertion below
            model.append([s for _, s in sets])
        else:
            model.append([{v} for v in (left or right)])
    H = [m for m in model]
    for x, y in zip(H, H[1:]):
        for P in x:
            assert conn(S, P)
            for Q in y:
                assert any(S.has_edge(u, v) for u in P for v in Q), "not a crossed ladder"
    allv = [v for col in H for P in col for v in P]
    assert len(allv) == len(set(allv))
    return len(H)


def type1():
    rng, count, sizes, crossmax = random.Random(1), Counter(), Counter(), Counter()
    for _ in range(700):
        n = rng.randint(5, 12)
        S, quads = type_one(n, rng, density=rng.choice((.5, .8, 1)))
        for A, B in bonds(S):
            r, p, q, F, regions, R = analyse(n, S, quads, A)
            assert p == q == 1 and r <= len(F) + 1
            assert all(R.degree(x) <= 2 for x in R)     # all used pairs are parallel
            m = crossed_ladder_model(n, S, A, F, regions, R)
            assert m == len(F) + 1
            count["bonds"] += 1
            sizes[m] += 1
            crossmax[m] = max(crossmax[m], 2 * r)
        for _ in range(60):
            A = {v for v in range(n) if rng.random() < .5}
            if 0 < len(A) < n:
                analyse(n, S, quads, A)
                count["partitions"] += 1
    for m in range(3, 9):      # long crossed ladders, with the zigzag bonds
        n = 2 * m
        S = nx.cycle_graph(n)
        quads = []
        for i in range(m - 1):
            e, f = (i, n - 1 - (i + 1)), (i + 1, n - 1 - i)
            S.add_edges_from((e, f))
            quads.append((e, f))
        for ch in itertools.product((0, 1), repeat=m):
            A = {i if ch[i] else n - 1 - i for i in range(m)}
            r, p, q, F, regions, R = analyse(n, S, quads, A)
            assert p == q == 1 and r <= len(F) + 1 and crossed_ladder_model(n, S, A, F, regions, R) == len(F) + 1
            count["ladder bonds"] += 1
            crossmax[len(F) + 1] = max(crossmax[len(F) + 1], 2 * r)
    print(dict(count), "columns of the ladders found:", dict(sorted(sizes.items())), "largest crossing by columns:", dict(sorted(crossmax.items())))


def random_2conn(n, rng):
    S = nx.cycle_graph(n)
    for _ in range(rng.randint(0, 2 * n)):
        S.add_edge(*rng.sample(range(n), 2))
    return S


def two_sum(G0, parts):
    """2-sum of G0 with parts = [(z, G, z')] as in Ding; G's vertices are renamed (i, v)."""
    S = G0.copy()
    inner = []
    for i, (z, G, w) in enumerate(parts):
        x, y = list(G0[z])
        u, v = list(G[w])
        name = {a: (i, a) for a in G}
        name[u], name[v] = x, y
        keep = G.copy()
        keep.remove_node(w)
        has = G.has_edge(u, v) or G0.has_edge(x, y)
        S.remove_node(z)
        S.add_nodes_from(name[a] for a in keep)
        S.add_edges_from((name[a], name[b]) for a, b in keep.edges)
        if S.has_edge(x, y):
            S.remove_edge(x, y)
        if has:
            S.add_edge(x, y)
        inner.append(name)
    return S, inner


def sums():
    rng, count, worst = random.Random(2), Counter(), Counter()
    while count["sums"] < 500:
        G0 = random_2conn(rng.randint(3, 5), rng)
        zs = []
        for j, e in enumerate(rng.sample(list(G0.edges), min(G0.number_of_edges(), rng.randint(1, 3)))):
            z = ("z", j)                            # subdivide or add a parallel path: degree 2, pairwise nonadjacent
            if rng.random() < .5:
                G0.remove_edge(*e)
            G0.add_edges_from(((e[0], z), (z, e[1])))
            zs.append(z)
        parts = []
        for z in zs:
            G = random_2conn(rng.randint(3, 5), rng)
            e = rng.choice(list(G.edges))
            if rng.random() < .5:
                G.remove_edge(*e)
            G.add_edges_from(((e[0], "w"), ("w", e[1])))
            parts.append((z, G, "w"))
        S, inner = two_sum(G0, parts)
        if len(S) > 13 or len(S) < 3:
            continue
        C0 = rng.sample(list(G0), len(G0))
        Cs = [rng.sample(list(G), len(G)) for _, G, _ in parts]
        order = []
        for v in C0:
            if v in zs:
                i = zs.index(v)
                z, G, w = parts[i]
                u = set(G[w]) | {w}
                # the order of G_i, cut open at w (cut elsewhere, the bound for "inside" fails by 2)
                cut = Cs[i].index(w)
                order += [inner[i][a] for a in Cs[i][cut:] + Cs[i][:cut] if a not in u]
            else:
                order.append(v)
        assert sorted(map(str, order)) == sorted(map(str, S))
        k0, ks = k_of(G0, C0), [k_of(G, C) for (_, G, _), C in zip(parts, Cs)]
        for A, B in bonds(S):
            split = []
            for i, (z, G, w) in enumerate(parts):
                x, y = list(G0[z])
                ins = {inner[i][a] for a in G if a != w} - {x, y}
                back = {b: a for a, b in inner[i].items()}
                if (x in A) != (y in A):
                    split.append(i)
                    # both sides meet G_i in connected sets
                    for Y in (A, B):
                        assert conn(S, (Y & ins) | (Y & {x, y}))
                    for side in (0, 1):
                        A1 = {back[v] for v in A & (ins | {x, y})} | ({w} if side else set())
                        assert conn(G, A1) and conn(G, set(G) - A1)
                else:
                    Y = B if x in A else A            # the side that avoids x and y
                    assert Y <= ins or not Y & ins
                    if Y <= ins:
                        A1 = {back[v] for v in Y}
                        assert conn(G, A1) and conn(G, set(G) - A1)
            inside = [i for i, (z, G, w) in enumerate(parts)
                      if any(Y <= {inner[i][a] for a in G if a != w} - set(G0[z]) for Y in (A, B))]
            if inside:
                assert cross(order, A) <= max(ks[i] for i in inside) and not split
            else:
                base = {v for v in G0 if v not in zs}
                A0 = A & base | {z for i, z in enumerate(zs) if i not in split and list(G0[z])[0] in A}
                B0 = B & base | {z for i, z in enumerate(zs) if i not in split and list(G0[z])[0] in B}
                assert conn(G0, A0) and conn(G0, B0)
                for i in split:                       # a K(2, s) minor
                    assert set(G0[zs[i]]) & A0 and set(G0[zs[i]]) & B0
                assert cross(order, A) <= k0 + sum(ks[i] + 2 for i in split)
                worst[len(split)] += 1
            count["bonds"] += 1
        count["sums"] += 1
    print(dict(count), "bonds by number of split parts:", dict(sorted(worst.items())))


def blocks():
    rng, count = random.Random(3), Counter()
    while count["graphs"] < 400:
        S = nx.Graph()
        S.add_node(0)
        while len(S) < rng.randint(5, 12):
            G = random_2conn(rng.randint(3, 5), rng) if rng.random() < .8 else nx.path_graph(2)
            at = rng.choice(list(S))
            off = len(S)
            name = {v: (at if v == 0 else off + v - 1) for v in G}
            S.add_edges_from((name[a], name[b]) for a, b in G.edges)
        bl = [frozenset(b) for b in nx.biconnected_components(S)]
        if len(S) > 13 or len(S) < 3:
            continue
        cyc = {b: rng.sample(sorted(b), len(b)) for b in bl}

        def expand(v, parent):
            """v followed by everything that hangs on v away from the block `parent`."""
            out = [v]
            for b in bl:
                if b != parent and v in b:
                    o = cyc[b]
                    i = o.index(v)
                    for u in o[i + 1:] + o[:i]:
                        out += expand(u, b)
            return out
        order = expand(0, None)
        assert sorted(order) == sorted(S)
        bound = max(k_of(S.subgraph(b), cyc[b]) for b in bl)
        for A, B in bonds(S):
            assert sum(1 for b in bl if b & A and b & B) == 1
            assert cross(order, A) <= bound
            count["bonds"] += 1
        count["graphs"] += 1
    print(dict(count))


def pieces():
    """A strip or fan (cycle 0, ..., n-1, chords between its two paths) glued at its corners to a random graph."""
    rng, count, maxpq = random.Random(4), Counter(), 0
    while count["graphs"] < 500:
        n = rng.randint(6, 10)
        fan = rng.random() < .4
        if fan:                                        # edges ab, ad of C with a common end 0; corners 0, 1, n-1
            corners = [0, 1, n - 1]
            ok = lambda e: e[0] == 0
            S0, quads = type_one(n, rng, lambda e: e[0] == 0)
        else:
            j = rng.randint(3, n - 3)                  # paths 0..j-1 and j..n-1; edges {j-1, j} and {n-1, 0}
            corners = [0, j - 1, j, n - 1]
            S0, quads = type_one(n, rng, lambda e: e[0] < j <= e[1])
        H = S0.copy()
        if not fan:
            for e in ((j - 1, j), (n - 1, 0)):
                if rng.random() < .5:
                    H.remove_edge(*e)
            if min(d for _, d in H.degree()) < 2:
                continue
        S = H.copy()
        core = corners + [("c", i) for i in range(rng.randint(0, 2))]
        for a, b in itertools.combinations(core, 2):
            if rng.random() < .6:
                S.add_edge(a, b)
        if len(S) > 12 or not nx.is_connected(S):
            continue
        for A, B in bonds(S):
            X, Y = A & set(range(n)), B & set(range(n))
            if not X or not Y:
                continue
            p, q = (nx.number_connected_components(H.subgraph(Z)) for Z in (X, Y))
            assert p <= len(corners) and q <= len(corners)
            maxpq = max(maxpq, p + q)
            r, p1, q1, F, regions, R = analyse(n, S0, quads, X)
            assert p1 <= p and q1 <= q and r <= len(F) + p + q - 1
            count["bonds"] += 1
        count["graphs"] += 1
        count["fans" if fan else "strips"] += 1
        count["with crossing pairs"] += bool(quads)
    print(dict(count), "largest p + q:", maxpq)


if __name__ == "__main__":
    {"blocks": blocks, "sums": sums, "type1": type1, "pieces": pieces}[sys.argv[1]]()
