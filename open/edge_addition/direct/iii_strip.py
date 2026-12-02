"""Tests of the counting lemmas of step III (DIRECT_III.md, Lemmas III.13-III.17) on random runs of pieces.

A run: q disjoint rails (paths), cuts 0..n (the vertex of each rail at each cut), piece j between cuts j and j+1
holding the rail segments between them and small off-rail components attached to rail vertices of the piece, and
random edges between rail vertices of a piece. Boundary of the run: cuts 0 and n. Partitions are good (at most
two components of A or B miss the boundary); they are grown at random and then pushed by a local search that
maximizes the number of bad blocks, so the search tries to break the lemmas.

Usage: python iii_strip.py pair|single|nosingle|claimA [instances]
"""
import random
import sys

import networkx as nx

from iii_lib import alt, event, sub_bg


class Run:
    def __init__(self, rng, kinds, n, p_move, p_rung, comps_per_piece, attach, p_extra=0.0):
        self.rng = rng
        self.q = q = len(kinds)
        self.n = n
        G = nx.Graph()
        nid = [0]

        def new():
            nid[0] += 1
            G.add_node(nid[0])
            return nid[0]
        self.rail = [[new()] for _ in range(q)]
        self.cutpos = [[0] for _ in range(q)]
        for j in range(n):
            for a in range(q):
                if kinds[a] == 'm' and rng.random() < p_move:
                    for _ in range(rng.randint(1, 2)):
                        v = new()
                        G.add_edge(self.rail[a][-1], v)
                        self.rail[a].append(v)
                self.cutpos[a].append(len(self.rail[a]) - 1)
        self.railof = {v: a for a in range(q) for v in self.rail[a]}
        self.cut = [[self.rail[a][self.cutpos[a][j]] for a in range(q)] for j in range(n + 1)]
        self.prv = [[self.rail[a][self.cutpos[a][j]:self.cutpos[a][j + 1] + 1] for a in range(q)] for j in range(n)]
        self.comps = []          # (piece, frozenset of vertices, frozenset of rails attached)
        for j in range(n):
            for a in range(q):
                for b in range(a + 1, q):
                    if rng.random() < p_rung:
                        G.add_edge(rng.choice(self.prv[j][a]), rng.choice(self.prv[j][b]))
            for _ in range(rng.randint(*comps_per_piece)):
                rs = attach(rng, j)
                if not rs:
                    continue
                vs = [new()]
                if rng.random() < .3:
                    vs.append(new())
                    G.add_edge(vs[0], vs[1])
                for a in rs:
                    for _ in range(rng.randint(1, 2)):
                        G.add_edge(rng.choice(vs), rng.choice(self.prv[j][a]))
                self.comps.append((j, frozenset(vs), frozenset(rs)))
            if rng.random() < p_extra:      # an extra rail-rail edge anywhere in the piece (may be a chord)
                pool = [v for a in range(q) for v in self.prv[j][a]]
                x, y = rng.sample(pool, 2) if len(pool) > 1 else (pool[0], pool[0])
                if x != y and not G.has_edge(x, y):
                    G.add_edge(x, y)
        self.G = G
        self.W = [set(v for a in range(q) for v in self.prv[j][a]) | set().union(*[c for (jj, c, _) in self.comps if jj == j] or [set()])
                  for j in range(n)]
        self.boundary = set(self.cut[0]) | set(self.cut[n])
        self.symbols()
        self.blocks()

    def symbols(self):
        q, n = self.q, self.n
        sym = [set() for _ in range(n)]
        for j in range(n):
            for a in range(q):
                if self.cutpos[a][j + 1] > self.cutpos[a][j]:
                    sym[j].add(('M', a))
            stay = set(self.cut[j]) & set(self.cut[j + 1])
            for u, v in self.G.subgraph(self.W[j]).edges():
                if u in self.railof and v in self.railof and self.railof[u] != self.railof[v]:
                    if not (u in stay and v in stay):
                        sym[j].add(('P',) + tuple(sorted((self.railof[u], self.railof[v]))))
        for j, c, rs in self.comps:
            for a in rs:
                for b in rs:
                    if a < b:
                        sym[j].add(('P', a, b))
        self.sym = sym
        self.allsym = set().union(*sym)
        self.moving = {a for a in range(q) if ('M', a) in self.allsym}
        self.H = nx.Graph()
        self.H.add_nodes_from(range(q))
        self.H.add_edges_from((s[1], s[2]) for s in self.allsym if s[0] == 'P')

    def blocks(self):
        bl, acc, start = [], set(), 0
        for j in range(self.n):
            acc |= self.sym[j]
            if acc >= self.allsym and self.allsym:
                bl.append((start, j))
                acc, start = set(), j + 1
        self.bl = bl
        self.rem = (start, self.n - 1) if start <= self.n - 1 else None
        self.bcut = [0] + [e + 1 for (_, e) in bl]          # block-boundary cuts

    def block_verts(self, s, e):
        return set().union(*self.W[s:e + 1])


def colour_comps(G, verts, col):
    """Components of A and B inside verts, as list of (colour, set)."""
    out = []
    for c in (0, 1):
        H = G.subgraph([v for v in verts if col[v] == c])
        out += [(c, set(x)) for x in nx.connected_components(H)]
    return out


def grow(rng, R, verts, extra):
    """A random partition: boundary vertices get random colours, plus up to `extra` random seeds; colours spread."""
    col = {}
    for v in R.boundary:
        col[v] = rng.randint(0, 1)
    for v in rng.sample(sorted(verts - R.boundary), min(extra, len(verts - R.boundary))):
        col[v] = rng.randint(0, 1)
    todo = set(verts) - set(col)
    while todo:
        front = [v for v in todo if any(u in col for u in R.G[v])]
        if not front:
            v = rng.choice(sorted(todo))
            col[v] = rng.randint(0, 1)
            todo.discard(v)
            continue
        rng.shuffle(front)
        for v in front[:max(1, len(front) // 3)]:
            col[v] = col[rng.choice([u for u in R.G[v] if u in col])]
            todo.discard(v)
    return col


def search(rng, R, verts, score, check, steps):
    """Local search over good partitions maximizing score; check() runs on every good partition visited."""
    col = grow(rng, R, verts, rng.randint(0, 2))
    best = None
    vl = sorted(verts)
    cur = None
    visited = 0
    for it in range(steps):
        new = dict(col)
        if it:
            v = rng.choice(vl)
            flip = [v] + ([u for u in R.G[v] if u in verts and rng.random() < .3])
            for u in flip:
                new[u] = 1 - col[v]
        cc = colour_comps(R.G, verts, new)
        exc = [c for c in cc if not (c[1] & R.boundary)]
        if len(exc) > 2:
            continue
        visited += 1
        s = score(new, cc, exc)
        check(new, cc, exc)
        if cur is None or s >= cur or rng.random() < .2:
            col, cur = new, s
            best = s if best is None else max(best, s)
    return best, visited


# ---------------------------------------------------------------- pair K = {a, b}

EVC = {}


def block_event(R, key, Kg, corners):
    cache = R.__dict__.setdefault('evc', {})
    if key not in cache:
        g, idx = sub_bg(R.G, Kg)
        (aL, bL), (aR, bR) = corners
        cache[key] = event(g, (idx[aL], idx[bL]), (idx[aR], idx[bR]))
    return cache[key]


def pair_parts(R, s, e, first):
    """a-part and b-part of the pieces s..e (rail vertices after the left cut, plus components)."""
    parts = []
    for a in (0, 1):
        lo = R.cutpos[a][s] + (0 if first else 1)
        hi = R.cutpos[a][e + 1]
        P = list(R.rail[a][lo:hi + 1])
        for j, c, rs in R.comps:
            if s <= j <= e and ((a == 0 and 0 in rs) or (a == 1 and rs == {1})):
                P += sorted(c)
        parts.append(P)
    return parts


def test_pair(instances):
    rng = random.Random(5)
    stats = dict(inst=0, parts=0, blocks=0, nonnice=0, by_pi=0, by_exc=0, by_ev=0, maxPi=0, maxC=0, maxNN=0,
                 maxNN_minus_E=0, Z=0, X=0)
    while stats['inst'] < instances:
        def attach(rng, j):
            x = rng.random()
            return [0] if x < .47 else [1] if x < .94 else [0, 1]
        R = Run(rng, ['m', 'm'], rng.randint(12, 30), .7, .6, (0, 2), attach, p_extra=.15)
        if R.allsym != {('M', 0), ('M', 1), ('P', 0, 1)} or len(R.bl) < 3:
            continue
        if any(len(R.block_verts(s, e)) > 13 for s, e in R.bl):
            continue
        stats['inst'] += 1
        V = set(R.G)
        r = len(R.bl)
        Kg = [R.block_verts(s, e) for s, e in R.bl]
        for g in Kg:
            assert nx.is_connected(R.G.subgraph(g)), "K_g not connected"
        corner = [(R.cut[c][0], R.cut[c][1]) for c in R.bcut]
        partorders = []
        for gi, (s, e) in enumerate(R.bl):
            pa, pb = pair_parts(R, s, e, gi == 0)
            rng.shuffle(pa)
            rng.shuffle(pb)
            partorders.append((pa, pb))
        if R.rem:
            pa, pb = pair_parts(R, R.rem[0], R.rem[1], False)
            partorders.append((pa, pb))
        nev = [block_event(R, g, Kg[g], (corner[g], corner[g + 1])) for g in range(r)]
        E = sum(1 for x in nev if x)

        def analyse(col, cc, exc):
            cid = {}
            for i, (c, S) in enumerate(cc):
                for v in S:
                    cid[v] = i
            Pi = [frozenset(cid[v] for v in corner[k]) for k in range(r + 1)]
            C = set().union(*Pi)
            # intervals
            for i in C:
                ks = [k for k in range(r + 1) if i in Pi[k]]
                assert ks == list(range(ks[0], ks[-1] + 1)), "interval"
            changes = [g for g in range(1, r + 1) if Pi[g - 1] != Pi[g]]
            nonnice, unexpl = [], []
            for g in range(r):
                pa, pb = partorders[g]
                (aL, bL), (aR, bR) = corner[g], corner[g + 1]
                nice = len({col[v] for v in pa} | {col[aL]}) == 1 and len({col[v] for v in pb} | {col[bL]}) == 1
                if nice:
                    continue
                nonnice.append(g)
                inner = Kg[g] - {aL, bL, aR, bR}
                if g + 1 in changes:
                    stats['by_pi'] += 1
                elif any(S <= inner for (_, S) in exc):
                    stats['by_exc'] += 1
                else:
                    ev = block_event(R, g, Kg[g], ((aL, bL), (aR, bR)))
                    if ev:
                        stats['by_ev'] += 1
                    else:
                        unexpl.append(g)
            assert not unexpl, ("unexplained non-nice blocks", unexpl)
            assert len(C) <= 6 and len(changes) <= 12, (len(C), changes)
            # alternation of the a- and b-sequences against the bound of Lemma III.17
            for side in (0, 1):
                seq = [v for po in partorders for v in po[side]]
                bad = set(nonnice) | ({r} if R.rem else set())
                bound = sum(alt(partorders[g][side], col) + 2 for g in bad)
                assert alt(seq, col) <= bound, ("alternation", alt(seq, col), bound)
            stats['parts'] += 1
            stats['blocks'] += r
            stats['nonnice'] += len(nonnice)
            stats['maxPi'] = max(stats['maxPi'], len(changes))
            stats['maxC'] = max(stats['maxC'], len(C))
            stats['maxNN'] = max(stats['maxNN'], len(nonnice))
            assert len(nonnice) <= 14 + E
            stats['maxNN_minus_E'] = max(stats['maxNN_minus_E'], len(nonnice) - E)
            return len(nonnice)

        def score(col, cc, exc):
            return analyse(col, cc, exc)
        search(rng, R, V, score, lambda *a: None, 800)
        stats['Z'] += nev.count('Z')
        stats['X'] += nev.count('X')
    print("pair K:", stats)


# ---------------------------------------------------------------- single K = {a} with trivial neighbour z

def test_single(instances, with_z=True):
    rng = random.Random(7 if with_z else 8)
    stats = dict(inst=0, parts=0, blocks=0, nonnice=0, T1=0, T2=0, T3=0, T4=0, maxT1=0, maxT23=0, maxT4=0,
                 maxruns=0, maxbadz=0)
    while stats['inst'] < instances:
        if with_z:
            def attach(rng, j):
                x = rng.random()
                return [0] if x < .55 else [1] if x < .75 else [0, 1]
            R = Run(rng, ['m', 't'], rng.randint(12, 34), .55, .25, (0, 2), attach)
            if R.allsym != {('M', 0), ('P', 0, 1)} or len(R.bl) < 3:
                continue
            z = R.rail[1][0]
        else:
            R = Run(rng, ['m'], rng.randint(12, 34), .6, 0, (0, 2), lambda rng, j: [0])
            if R.allsym != {('M', 0)} or len(R.bl) < 3:
                continue
            z = None
        stats['inst'] += 1
        V = set(R.G)
        r = len(R.bl)
        K = set(R.rail[0]) | set().union(*[c for (_, c, rs) in R.comps if 0 in rs] or [set()])
        zonly = [c for (_, c, rs) in R.comps if rs == {1}]
        assert not z or set().union(*[set(R.G[v]) for v in K]) - K <= {z}, "K exits"
        Kg = [R.block_verts(s, e) & K for s, e in R.bl]
        acorner = [R.cut[c][0] for c in R.bcut]
        parts = []
        for gi, (s, e) in enumerate(R.bl + ([R.rem] if R.rem else [])):
            lo = R.cutpos[0][s] + (0 if gi == 0 else 1)
            P = list(R.rail[0][lo:R.cutpos[0][e + 1] + 1])
            for j, c, rs in R.comps:
                if s <= j <= e and 0 in rs:
                    P += sorted(c)
            rng.shuffle(P)
            parts.append(P)

        def analyse(col, cc, exc):
            runs = 1 + sum(1 for j in range(R.n) if col[R.cut[j][0]] != col[R.cut[j + 1][0]])
            assert runs <= 7, ("colour runs", runs)
            stats['maxruns'] = max(stats['maxruns'], runs)
            zc = col[z] if z else None
            badz = [c for c in zonly if len({col[v] for v in c} | {zc}) > 1]
            stats['maxbadz'] = max(stats['maxbadz'], len(badz))
            assert len(badz) <= 2
            T = {1: [], 2: [], 3: [], 4: []}
            nonnice = []
            for g in range(r):
                aL, aR = acorner[g], acorner[g + 1]
                P = parts[g]
                if len({col[v] for v in P} | {col[aL]}) == 1:
                    continue
                nonnice.append(g)
                inner = Kg[g] - {aL, aR}
                if col[aL] != col[aR]:
                    T[1].append(g)
                    continue
                if any(S <= inner for (_, S) in exc):
                    T[2].append(g)
                    continue
                oc = col[aL]
                ocomps = [set(x) for x in nx.connected_components(R.G.subgraph([v for v in Kg[g] if col[v] == oc]))]
                if not any(aL in S and aR in S for S in ocomps):
                    assert z is None or oc != zc
                    T[3].append(g)
                    continue
                assert z is not None and oc != zc, ("unexplained", g)
                zcomps = [set(x) for x in nx.connected_components(R.G.subgraph([v for v in Kg[g] if col[v] == zc]))]
                assert zcomps and all(any(R.G.has_edge(v, z) for v in S) for S in zcomps) and len(ocomps) == 1, "T4"
                T[4].append((g, zcomps[0], ocomps[0]))
            assert len(T[1]) <= 6 and len(T[2]) + len(T[3]) <= 3, {k: len(v) for k, v in T.items()}
            if T[4]:   # the K(2, |T4|) model of Lemma III.16: hubs {z} and the rail with the T4 blocks replaced
                inT4 = set().union(*[Kg[g] for g, _, _ in T[4]])
                h2 = (set(R.rail[0]) - inT4) | set().union(*[o for _, _, o in T[4]])
                sets = [{z}, h2] + [Z for _, Z, _ in T[4]]
                for i in range(len(sets)):
                    assert nx.is_connected(R.G.subgraph(sets[i]))
                    for k in range(i):
                        assert not sets[i] & sets[k]
                for Z in sets[2:]:
                    assert any(R.G.has_edge(v, z) for v in Z) and any(R.G.has_edge(v, u) for v in Z for u in h2)
            seq = [v for P in parts for v in P]
            bad = set(nonnice) | ({r} if R.rem else set())
            assert alt(seq, col) <= sum(alt(parts[g], col) + 2 for g in bad)
            for k in T:
                stats['T%d' % k] += len(T[k])
            stats['maxT1'] = max(stats['maxT1'], len(T[1]))
            stats['maxT23'] = max(stats['maxT23'], len(T[2]) + len(T[3]))
            stats['maxT4'] = max(stats['maxT4'], len(T[4]))
            stats['parts'] += 1
            stats['blocks'] += r
            stats['nonnice'] += len(nonnice)
            return len(nonnice) - len(T[4])
        search(rng, R, V, analyse, lambda *a: None, 800)
    print("single K" + ("" if with_z else " without z") + ":", stats)


# ---------------------------------------------------------------- Claim A and the shape of the K's

def test_claimA(instances):
    rng = random.Random(9)
    stats = dict(inst=0, models=0, edge_symbol=0, shapes=0)
    while stats['inst'] < instances:
        q = rng.randint(2, 4)
        kinds = [rng.choice('mmt') for _ in range(q)]

        def attach(rng, j):
            k = 1 if rng.random() < .75 else 2 if rng.random() < .8 else 3
            return rng.sample(range(q), min(k, q))
        R = Run(rng, kinds, rng.randint(8, 30), .5, .2, (0, 2), attach, p_extra=.2)
        if not R.bl:
            continue
        stats['inst'] += 1
        trivial = set(range(q)) - R.moving
        # Lemma III.13: an edge between two rails, not both trivial, gives their symbol in the run
        for u, v in R.G.edges():
            if u in R.railof and v in R.railof and R.railof[u] != R.railof[v]:
                a, b = sorted((R.railof[u], R.railof[v]))
                if not (a in trivial and b in trivial):
                    assert ('P', a, b) in R.allsym, "edge without symbol"
                    stats['edge_symbol'] += 1
        r = len(R.bl)
        for b in R.moving:
            nb = sorted(R.H[b])
            if len(nb) < 2 or r < 3:
                continue
            a, c = nb[0], nb[1]
            sets = [set(R.rail[a]), set(R.rail[c])]
            for g in range(0, r, 2):
                s, e = R.bl[g]
                Z = set(R.rail[b][R.cutpos[b][s]:R.cutpos[b][e + 1] + 1])
                for x in (a, c):
                    y = tuple(sorted((x, b)))
                    js = [j for j in range(s, e + 1) if ('P',) + y in R.sym[j]]
                    j = js[0]
                    stay = set(R.cut[j]) & set(R.cut[j + 1])
                    found = None
                    for (jj, cs, rs) in R.comps:
                        if jj == j and x in rs and b in rs:
                            found = cs
                            break
                    if found is None:
                        ok = [(u, v) for u, v in R.G.subgraph(R.W[j]).edges()
                              if {R.railof.get(u), R.railof.get(v)} == {x, b} and not (u in stay and v in stay)]
                        assert ok
                        found = set()
                    Z |= found
                sets.append(Z)
            for i in range(len(sets)):
                assert nx.is_connected(R.G.subgraph(sets[i]))
                for k in range(i):
                    assert not sets[i] & sets[k], "Claim A sets overlap"
            for Z in sets[2:]:
                assert all(any(R.G.has_edge(v, u) for v in Z for u in h) for h in sets[:2])
            stats['models'] += 1
        # shape of the H-components of moving rails when every moving rail has at most one H-neighbour
        if all(R.H.degree(b) <= 1 for b in R.moving):
            for b in R.moving:
                nb = set(R.H[b])
                K = set(R.rail[b]) | set().union(*[c for (_, c, rs) in R.comps if b in rs] or [set()])
                out = set().union(*[set(R.G[v]) for v in K]) - K
                allowed = set().union(*[set(R.rail[x]) for x in nb] or [set()])
                assert out <= allowed, "K leaks"
                stats['shapes'] += 1
    print("Claim A:", stats)


if __name__ == "__main__":
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    {'pair': lambda: test_pair(k), 'single': lambda: test_single(k), 'nosingle': lambda: test_single(k, False),
     'claimA': lambda: test_claimA(k)}[sys.argv[1]]()
