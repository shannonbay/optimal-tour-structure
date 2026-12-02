"""Shared brute force for the step III tests (DIRECT_III.md): bitmask graphs, components, Z- and X-events.

Events follow lean/TourSuperclass/Events.lean. Terminals u = (u0, u1) on the left, w = (w0, w1) on the right.
Z-event: disjoint connected P0 ∋ u0, w_{σ(0)} and P1 ∋ u1, w_{σ(1)} (straight or swapped linkage) and a connected
Z off both touching both. X-event (four different terminals): disjoint connected L0 ∋ u0, L1 ∋ u1, R0 ∋ w0,
R1 ∋ w1, each L touching each R. Everything is inside the vertex set given (induced subgraph).
"""
from functools import lru_cache


class BG:
    """Graph on vertices 0..n-1 as bitmask adjacency, with tables of neighbourhoods and connectivity."""

    def __init__(self, n, edges):
        self.n = n
        self.adj = [0] * n
        for u, v in edges:
            if u != v:
                self.adj[u] |= 1 << v
                self.adj[v] |= 1 << u
        self.full = (1 << n) - 1

    def nb(self, m):
        r = 0
        while m:
            x = m & -m
            r |= self.adj[x.bit_length() - 1]
            m ^= x
        return r

    def comp(self, m, start_bit):
        """Component of the vertex start_bit (a one-bit mask) inside mask m."""
        seen = new = start_bit & m
        while new:
            new = self.nb(new) & m & ~seen
            seen |= new
        return seen

    def comps(self, m):
        out = []
        while m:
            c = self.comp(m, m & -m)
            out.append(c)
            m &= ~c
        return out

    def conn(self, m):
        return m != 0 and self.comp(m, m & -m) == m

    def touch(self, x, y):
        return bool(self.nb(x) & y)


def paths(g, s, t, forbid):
    """Masks of simple paths s -> t avoiding forbid (s = t gives the single vertex)."""
    if (forbid >> s) & 1 or (forbid >> t) & 1:
        return
    if s == t:
        yield 1 << s
        return
    stack = [(s, 1 << s)]
    while stack:
        v, m = stack.pop()
        nbrs = g.adj[v] & ~m & ~forbid
        while nbrs:
            x = nbrs & -nbrs
            nbrs ^= x
            y = x.bit_length() - 1
            if y == t:
                yield m | x
            else:
                stack.append((y, m | x))


def has_Z(g, u, w):
    for sw in (0, 1):
        w0, w1 = (w[0], w[1]) if not sw else (w[1], w[0])
        if len({u[0], w0} & {u[1], w1}):
            continue
        for P0 in paths(g, u[0], w0, (1 << u[1]) | (1 << w1)):
            for P1 in paths(g, u[1], w1, P0):
                rest = g.full & ~P0 & ~P1
                for c in g.comps(rest):
                    if g.touch(c, P0) and g.touch(c, P1):
                        return True
    return False


def conn_sets_containing(g, v, avoid):
    """All connected masks containing v and avoiding avoid (grown by search)."""
    start = 1 << v
    seen = {start}
    stack = [start]
    while stack:
        m = stack.pop()
        ext = g.nb(m) & ~m & ~avoid
        while ext:
            x = ext & -ext
            ext ^= x
            m2 = m | x
            if m2 not in seen:
                seen.add(m2)
                stack.append(m2)
    return list(seen)


def has_X(g, u, w):
    T = [u[0], u[1], w[0], w[1]]
    if len(set(T)) < 4:
        return False
    bit = [1 << x for x in T]
    allT = sum(bit)
    L0s = conn_sets_containing(g, T[0], allT & ~bit[0])
    R0s = conn_sets_containing(g, T[2], allT & ~bit[2])
    for L0 in L0s:
        nL0 = g.nb(L0)
        for R0 in R0s:
            if R0 & L0 or not (R0 & nL0):
                continue
            Q2 = g.full & ~L0 & ~R0
            nR0 = g.nb(R0)
            for L1 in conn_sets_containing(g, T[1], (g.full & ~Q2) | bit[3]):
                if not (L1 & nR0):
                    continue
                rest = Q2 & ~L1
                R1 = g.comp(rest, bit[3])
                if R1 & nL0 and g.touch(R1, L1):
                    return True
    return False


def event(g, u, w):
    if has_Z(g, u, w):
        return 'Z'
    if has_X(g, u, w):
        return 'X'
    return None


def sub_bg(G, verts):
    """Induced subgraph of networkx graph G on verts, as (BG, index map)."""
    verts = list(verts)
    idx = {v: i for i, v in enumerate(verts)}
    E = [(idx[a], idx[b]) for a, b in G.subgraph(verts).edges()]
    return BG(len(verts), E), idx


def alt(seq, side):
    """Path alternation of a sequence of vertices for the partition given by side (dict or set of A)."""
    c = [v in side for v in seq] if isinstance(side, (set, frozenset)) else [side[v] for v in seq]
    return sum(1 for x, y in zip(c, c[1:]) if x != y)
