"""Worst metric ratio (best tour in G'_k) / (optimal tour), by LP over weights (issue #5).

For fixed (F, C): maximize t subject to w metric, w(C) = 1, w(T) >= t for every tour T in F,
and w(H) >= w(F) for every feasible H. Feasible-H constraints are generated lazily from the
list of all feasible H, so the value is exact up to LP tolerance.

Usage: python gap_lp.py N k [max_edges_of_F]     (N <= 7; uses the networkx graph atlas)
"""
import itertools
import sys
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog


def setup(n, k):
    edges = list(itertools.combinations(range(n), 2))
    idx = {e: i for i, e in enumerate(edges)}
    E = lambda a, b: idx[(a, b) if a < b else (b, a)]
    tours = []
    for p in itertools.permutations(range(1, n)):
        if p[0] < p[-1]:
            t = (0,) + p
            tours.append(sum(1 << E(t[i], t[(i + 1) % n]) for i in range(n)))
    # all feasible edge sets, kept only if no single edge can be removed
    m = len(edges)
    masks = np.arange(1 << m, dtype=np.int64)
    ok = np.ones(1 << m, bool)
    pop = np.array([bin(i).count("1") for i in range(1 << 11)], dtype=np.int8)
    cnt = lambda a: pop[a & 2047] + pop[(a >> 11)]
    for v in range(n):
        star = sum(1 << E(v, u) for u in range(n) if u != v)
        ok &= cnt(masks & star) >= k
    ham = np.zeros(1 << m, bool)
    cand = masks[ok]
    h = np.zeros(len(cand), bool)
    for t in tours:
        h |= (cand & t) == t
    ham[cand[h]] = True
    feas = cand[h]
    minimal = np.ones(len(feas), bool)
    for i in range(m):
        has = (feas >> i) & 1 == 1
        minimal &= ~(has & ham[feas & ~(1 << i)])
    H = feas[minimal]
    A = ((H[:, None] >> np.arange(m)) & 1).astype(np.float64)
    tri = []
    for a, b, c in itertools.permutations(range(n), 3):
        if a < c:
            r = np.zeros(m + 1)
            r[E(a, c)], r[E(a, b)], r[E(b, c)] = 1, -1, -1
            tri.append(r)
    return edges, E, tours, A, np.array(tri), H


def vec(mask, m):
    return ((mask >> np.arange(m)) & 1).astype(float)


def solve(F, C, m, tours, A, tri):
    f = vec(F, m)
    inF = [np.append(-vec(t, m), 1.0) for t in tours if t & F == t]
    rows = [tri, np.array(inF)]
    rhs = [np.zeros(len(tri) + len(inF))]
    c = np.zeros(m + 1)
    c[-1] = -1
    Aeq = np.append(vec(C, m), 0.0)[None, :]
    while True:
        r = linprog(c, A_ub=np.vstack(rows), b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=[1.0],
                    bounds=(0, None), method="highs")
        if r.status != 0:
            return None, None
        w = r.x[:m]
        slack = A @ w - f @ w
        bad = np.argsort(slack)[:20]
        bad = bad[slack[bad] < -1e-9]
        if not len(bad):
            return r.x[-1], w
        rows.append(np.hstack([f[None, :] - A[bad], np.zeros((len(bad), 1))]))
        rhs.append(np.zeros(len(bad)))


def main(n, k, max_edges):
    edges, E, tours, A, tri, H = setup(n, k)
    m = len(edges)
    print(f"N={n} k={k}: {len(H)} edge-minimal feasible sets", flush=True)
    best = 0
    t0 = time.time()
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() != n or min(dict(G.degree()).values()) < k or G.number_of_edges() > max_edges:
            continue
        F = sum(1 << E(a, b) for a, b in G.edges())
        if not any(t & F == t for t in tours):
            continue
        auts = list(itertools.islice(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter(), 5040))
        perms = [[E(a[u], a[v]) for u, v in edges] for a in auts]
        seen, local = set(), 0
        for C in tours:
            if C & F == C or C in seen:
                continue
            bits = [i for i in range(m) if C >> i & 1]
            seen.update(sum(1 << p[i] for i in bits) for p in perms)
            t, w = solve(F, C, m, tours, A, tri)
            if t is None:
                continue
            local = max(local, t)
            if t > best + 1e-7:
                best = t
                print(f"  ratio {t:.6f} |F|={G.number_of_edges()} F={sorted(G.edges())} "
                      f"C={[edges[i] for i in bits]}\n    w={dict(zip(edges, np.round(w * 1e4).astype(int)))}", flush=True)
        print(f"  [{time.time()-t0:.0f}s] F with {G.number_of_edges()} edges, degrees "
              f"{sorted(dict(G.degree()).values())}: {local:.6f}", flush=True)
    print(f"N={n} k={k} max ratio (|F| <= {max_edges}): {best:.6f}")


if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2])
    main(n, k, int(sys.argv[3]) if len(sys.argv) > 3 else n * (n - 1) // 2)
