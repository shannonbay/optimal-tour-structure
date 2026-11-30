"""Worst metric ratio (best tour in H) / C_min for fixed H, by LP (issue #21, TOUR_BLOCKING.md).

By the cut-game lemma only mixtures of arc cuts of C matter. One C per Aut(H) orbit.

Usage: python blocking_lp.py all N            every H on N <= 7 vertices, tabulated by m and max missing degree a
       python blocking_lp.py all N full       same, using the full metric LP instead of the lemma (N <= 6)
       python blocking_lp.py deg N a          edge-maximal missing graphs M with max degree <= a, a <= 2
       python blocking_lp.py m 8 m            every H on 8 vertices with m missing edges, m <= 5
"""
import itertools
import sys
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog


class Solver:
    def __init__(self, n, full=False):
        self.n, self.full = n, full
        self.edges = list(itertools.combinations(range(n), 2))
        self.idx = {}
        for i, (a, b) in enumerate(self.edges):
            self.idx[a, b] = self.idx[b, a] = i
        self.orders = [(0,) + p for p in itertools.permutations(range(1, n)) if p[0] < p[-1]]
        self.tours = np.array([[self.idx[t[i], t[(i + 1) % n]] for i in range(n)] for t in self.orders])
        self.key = {frozenset(t): i for i, t in enumerate(self.tours.tolist())}
        self.tri = []
        for a, b, c in itertools.permutations(range(n), 3):
            if a < c:
                r = np.zeros(len(self.edges) + 1)
                r[self.idx[a, c]], r[self.idx[a, b]], r[self.idx[b, c]] = 1, -1, -1
                self.tri.append(r)

    def cuts(self, order):
        n = self.n
        return np.array([[len({a, b} & set(order[i:j])) == 1 for a, b in self.edges]
                         for i, j in itertools.combinations(range(n), 2)], dtype=float)

    def game(self, order, T):
        """max over metrics of min_{tours in T} / w(C). Returns value and best single-cut value."""
        n, m = self.n, len(self.edges)
        if self.full:
            X = np.zeros((len(T), m))
            X[np.arange(len(T))[:, None], T] = 1
            A = np.vstack([np.hstack([-X, np.ones((len(T), 1))]), self.tri])
            eq = np.zeros((1, m + 1))
            eq[0, [self.idx[order[i], order[(i + 1) % n]] for i in range(n)]] = 1
            r = linprog([0] * m + [-1], A_ub=A, b_ub=np.zeros(len(A)), A_eq=eq, b_eq=[1], method="highs")
            assert r.status == 0
            return -r.fun, 0
        P = np.unique(self.cuts(order)[:, T].sum(2).T / 2, axis=0)
        q = P.shape[1]
        r = linprog([0] * q + [-1], A_ub=np.hstack([-P, np.ones((len(P), 1))]), b_ub=np.zeros(len(P)),
                    A_eq=[[1] * q + [0]], b_eq=[1], method="highs")
        assert r.status == 0
        return -r.fun, P.min(0).max()

    def rho(self, G):
        """G is the graph H. None if not Hamiltonian."""
        n = self.n
        ok = np.zeros(len(self.edges), bool)
        ok[[self.idx[e] for e in G.edges()]] = True
        inH = ok[self.tours].all(1)
        if not inH.any():
            return None
        T = self.tours[inH]
        auts = [[self.idx[a[u], a[v]] for u, v in self.edges]
                for a in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
        done, best = inH.copy(), (1.0, 1.0, None)
        for c in range(len(self.tours)):
            if done[c]:
                continue
            for a in auts:
                done[self.key[frozenset(a[e] for e in self.tours[c])]] = True
            v, s = self.game(self.orders[c], T)
            best = (max(best[0], v), max(best[1], s), self.orders[c] if v > best[0] + 1e-9 else best[2])
        return best


def frac(x):
    return Fraction(x).limit_denominator(60)


def run_all(n, full):
    S, by_m, by_a, mixed = Solver(n, full), {}, {}, 0
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() != n or not (n == 3 or G.number_of_edges() >= n):
            continue
        r = S.rho(G)
        if r is None:
            continue
        M = nx.complement(G)
        m, a = M.number_of_edges(), max(dict(M.degree()).values())
        mixed += r[0] > r[1] + 1e-7
        for d, key in ((by_m, m), (by_a, a)):
            if key not in d or r[0] > d[key][0] + 1e-9:
                d[key] = (r[0], r[1], sorted(M.edges()))
    for name, d in (("m", by_m), ("a", by_a)):
        for key in sorted(d):
            print(f"N={n} {name}={key}: rho={frac(d[key][0])} single cut={frac(d[key][1])} M={d[key][2]}")
    print(f"N={n}: mixed cuts beat every single cut for {mixed} graphs H", flush=True)


def run_deg(n, a):
    S = Solver(n)

    def parts(k, lo):
        if k == 0:
            yield []
        for c in range(lo, k + 1):
            for p in parts(k - c, c):
                yield [c] + p
    if a == 1:
        cands = [[2] * (n // 2) + [1] * (n % 2)]
    else:  # cycles, plus at most one K_1 or K_2
        cands = [p + [x] * (x > 0) for x in (0, 1, 2) for p in parts(n - x, 3)]
    for p in cands:
        G, at = nx.complete_graph(n), 0
        for c in p:
            for i in range(c if c > 2 else c - 1):
                G.remove_edge(at + i, at + (i + 1) % c)
            at += c
        r = S.rho(G)
        print(f"N={n} a={a} M components {p}:", r and (f"rho={frac(r[0])} single={frac(r[1])} C={r[2]}"), flush=True)


def run_m(n, m):
    S = Solver(n)
    graphs = [G for G in nx.graph_atlas_g() if G.number_of_edges() == m and min(dict(G.degree()).values()) > 0]
    # with at most 5 edges, missing graphs on 8 non-isolated vertices are forests; the rest are in the atlas
    trees = {2: [nx.path_graph(2)], 3: [nx.path_graph(3)], 4: [nx.path_graph(4), nx.star_graph(3)]}
    for parts in {4: [(2, 2, 2, 2)], 5: [(2, 2, 4), (2, 3, 3)]}.get(m, []):
        for choice in itertools.product(*(trees[c] for c in parts)):
            graphs.append(nx.disjoint_union_all(choice))
    assert n == 8 and m <= 5
    for M in graphs:
        G = nx.complete_graph(n)
        G.remove_edges_from(M.edges())
        r = S.rho(G)
        print(f"N={n} m={m} M={sorted(M.edges())}:", r and f"rho={frac(r[0])} single cut={frac(r[1])}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "all":
        run_all(int(sys.argv[2]), "full" in sys.argv)
    elif sys.argv[1] == "m":
        run_m(int(sys.argv[2]), int(sys.argv[3]))
    else:
        run_deg(int(sys.argv[2]), int(sys.argv[3]))
