"""Tests of the set-up lemmas of step III (DIRECT_III.md, Lemmas III.1-III.10 and III.13) on random path decompositions.

For random connected graphs with a path decomposition (bags of size <= p) and random intervals U = G[i, j] with
lambda(i, j) = q: monotonicity of lambda, the greedy cuts, the separators c_j (either extreme minimum separator),
Left/Right, the pieces W_j, the rails, the row conditions (meet, contig), the edge-symbol lemma on every sub-run,
restriction of good partitions, and the extension of good partitions of W_j.
Usage: python iii_cuts.py [instances]
"""
import random
import sys

import networkx as nx


def flow(G, X, Y, side=0):
    """(max number of disjoint X-Y paths in G, a minimum separator, the paths). side 0/1: separator nearest X/Y."""
    D = nx.DiGraph()
    for v in G:
        D.add_edge((v, 0), (v, 1), capacity=1)
    for u, v in G.edges():
        D.add_edge((u, 1), (v, 0), capacity=len(G) + 1)
        D.add_edge((v, 1), (u, 0), capacity=len(G) + 1)
    for v in X:
        D.add_edge('s', (v, 0), capacity=len(G) + 1)
    for v in Y:
        D.add_edge((v, 1), 't', capacity=len(G) + 1)
    if not X or not Y:
        return 0, set(), []
    f, fl = nx.maximum_flow(D, 's', 't')
    if side == 0:
        seen, st = {'s'}, ['s']
        while st:
            u = st.pop()
            for v in set(D.successors(u)) | set(D.predecessors(u)):
                cap = (D[u][v]['capacity'] - fl[u][v] if D.has_edge(u, v) else 0) + (fl[v][u] if D.has_edge(v, u) else 0)
                if cap > 0 and v not in seen:
                    seen.add(v)
                    st.append(v)
        sep = {v for v in G if (v, 0) in seen and (v, 1) not in seen}
    else:
        seen, st = {'t'}, ['t']
        while st:
            u = st.pop()
            for v in set(D.successors(u)) | set(D.predecessors(u)):
                cap = (D[v][u]['capacity'] - fl[v][u] if D.has_edge(v, u) else 0) + (fl[u][v] if D.has_edge(u, v) else 0)
                if cap > 0 and v not in seen:
                    seen.add(v)
                    st.append(v)
        sep = {v for v in G if (v, 1) in seen and (v, 0) not in seen}
    nxt = {}
    for u in fl:
        for v, x in fl[u].items():
            if x > 0 and isinstance(u, tuple) and isinstance(v, tuple) and u[1] == 1 and v[1] == 0:
                nxt.setdefault(u[0], []).append(v[0])
    P = []
    for v in X:
        if fl['s'].get((v, 0), 0) > 0:
            path = [v]
            while not fl[(path[-1], 1)].get('t', 0) > 0:
                path.append(nxt[path[-1]].pop())
            P.append(path)
    assert len(sep) == f == len(P), (len(sep), f, len(P))
    return f, sep, P


def random_pd(rng, p, N):
    kmin = rng.randint(1, p - 1)
    bags, cur, c = [], list(range(rng.randint(kmin, p))), 0
    c = len(cur)
    G = nx.Graph()
    G.add_nodes_from(cur)
    for _ in range(N):
        bags.append(set(cur))
        keep = rng.sample(cur, rng.randint(min(kmin, len(cur)), len(cur))) if rng.random() < .85 else list(cur)
        room = p - len(keep)
        new = list(range(c, c + rng.randint(0 if len(keep) > 1 else 1, max(1, room)))) if room > 0 else []
        c += len(new)
        cur = keep + new
    bags.append(set(cur))
    for B in bags:
        for a in B:
            for b in B:
                if a < b and rng.random() < .45:
                    G.add_edge(a, b)
    G.add_nodes_from(range(c))
    comps = [sorted(x) for x in nx.connected_components(G)]
    for x, y in zip(comps, comps[1:]):       # connect along shared bags if possible, else via a common bag pair
        u = x[-1]
        Bi = next(i for i, B in enumerate(bags) if u in B)
        w = next((v for v in bags[Bi] if v in y), None)
        if w is None:
            return None
        G.add_edge(u, w)
    if not nx.is_connected(G):
        return None
    return G, bags


def good_count(G, verts, A, bd):
    return sum(1 for X in (A & verts, verts - A) for cc in nx.connected_components(G.subgraph(X)) if not cc & bd)


def grow(rng, G, verts, bd, extra):
    col = {v: rng.randint(0, 1) for v in bd if v in verts}
    for v in rng.sample(sorted(verts), min(extra, len(verts))):
        col.setdefault(v, rng.randint(0, 1))
    todo = set(verts) - set(col)
    while todo:
        front = [v for v in todo if any(u in col for u in G[v] if u in verts)]
        if not front:
            v = rng.choice(sorted(todo))
            col[v] = rng.randint(0, 1)
            todo.discard(v)
            continue
        v = rng.choice(front)
        col[v] = col[rng.choice([u for u in G[v] if u in col and u in verts])]
        todo.discard(v)
    return {v for v in verts if col[v]}


def main():
    want = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(21)
    st = dict(inst=0, q=[0] * 6, cuts=0, pieces=0, runs=0, edge_symbol=0, restrict=0, restrict_int=0, extend=0, mono=0)
    while st['inst'] < want:
        p = rng.randint(3, 5)
        out = random_pd(rng, p, rng.randint(10, 30))
        if out is None:
            continue
        G, bags = out
        Nb = len(bags)                       # bags B_1..B_Nb are bags[0..Nb-1]
        S = [set()] + [bags[k - 1] & bags[k] for k in range(1, Nb)] + [set()]   # S_0..S_Nb

        def span(i, j):
            return set(S[i]) if i == j else set().union(*bags[i:j])        # B_{i+1}..B_j

        lam_cache = {}

        def lam(i, j):
            if (i, j) not in lam_cache:
                lam_cache[(i, j)] = len(S[i]) if i == j else flow(G.subgraph(span(i, j)), S[i], S[j])[0]
            return lam_cache[(i, j)]
        if rng.random() < .8:
            i0 = rng.randint(1, max(1, Nb // 4))
            j0 = rng.randint(min(Nb - 1, 3 * Nb // 4), Nb - 1)
        else:
            i0 = rng.randint(0, Nb - 2)
            j0 = rng.randint(i0 + 2, Nb) if i0 + 2 <= Nb else Nb
        if j0 - i0 < 2:
            continue
        q = lam(i0, j0)
        if q == 0 and rng.random() < .8:
            continue
        for i1 in range(i0, j0 + 1):            # Lemma III.3: lambda does not drop on sub-intervals
            for j1 in range(i1, j0 + 1):
                st['mono'] += 1
                assert lam(i1, j1) >= q
        side = rng.randint(0, 1)
        U = span(i0, j0)
        GU = G.subgraph(U)
        bdU = S[i0] | S[j0]
        st['inst'] += 1
        st['q'][q] += 1
        idx = [i0]                                # Lemma III.4: greedy cuts
        while True:
            nx_ = next((k for k in range(idx[-1] + 1, j0 + 1) if lam(idx[-1], k) <= q), None)
            if nx_ is None:
                break
            assert lam(idx[-1], nx_) == q
            if nx_ - 1 > idx[-1]:
                assert lam(idx[-1], nx_ - 1) >= q + 1
            idx.append(nx_)
        if j0 > idx[-1]:
            assert lam(idx[-1], j0) >= q + 1
        L = len(idx) - 1
        assert L >= 1
        c, Left, beta, mpaths = [None], [None], [None], [None]
        for jj in range(1, L + 1):
            bj = span(idx[jj - 1], idx[jj])
            f, sep, P = flow(G.subgraph(bj), S[idx[jj - 1]], S[idx[jj]], side)
            assert f == q
            Lf = (span(i0, idx[jj - 1]) if jj > 1 else set(S[i0])) - sep
            for cc in nx.connected_components(G.subgraph(bj - sep)):
                if cc & S[idx[jj - 1]]:
                    Lf |= cc
            c.append(sep)
            Left.append(Lf)
            beta.append(bj)
            mpaths.append(P)
            st['cuts'] += 1
        Right = [None] + [U - Left[jj] - c[jj] for jj in range(1, L + 1)]
        for jj in range(1, L + 1):               # Lemma III.5
            assert not any(G.has_edge(x, y) for x in Left[jj] for y in Right[jj])
            assert S[i0] <= Left[jj] | c[jj] and S[j0] <= Right[jj] | c[jj]
            if jj < L:
                assert Left[jj] <= Left[jj + 1] and c[jj] <= Left[jj + 1] | c[jj + 1]
                assert Right[jj + 1] <= Right[jj] and c[jj + 1] <= Right[jj] | c[jj]
        fq, _, rails = flow(GU, S[i0], S[j0])
        assert fq == q
        x = {}                                   # Lemma III.6: rails meet each cut once, in order
        for a, Pth in enumerate(rails):
            pos = []
            for jj in range(1, L + 1):
                hits = [k for k, v in enumerate(Pth) if v in c[jj]]
                assert len(hits) == 1
                pos.append(hits[0])
            assert pos == sorted(pos)
            for jj in range(1, L + 1):
                x[(a, jj)] = Pth[pos[jj - 1]]
        W = [None] + [c[jj] | c[jj + 1] | (Right[jj] & Left[jj + 1]) for jj in range(1, L)]
        head = Left[1] | c[1]
        tail = Right[L] | c[L]
        assert head | tail | set().union(*W[1:]) == U
        for jj in range(1, L):                   # Lemma III.7
            st['pieces'] += 1
            assert W[jj] <= beta[jj] | beta[jj + 1]
            inner = W[jj] - c[jj] - c[jj + 1]
            assert all(u in W[jj] for v in inner for u in G[v] if u in U)
            for a, Pth in enumerate(rails):
                k1, k2 = Pth.index(x[(a, jj)]), Pth.index(x[(a, jj + 1)])
                assert set(Pth[k1:k2 + 1]) <= W[jj] and not (set(Pth) - set(Pth[k1:k2 + 1])) & W[jj]
            for j2 in range(jj + 1, L):
                assert W[jj] & W[j2] <= c[jj + 1] & c[j2]
            # rows for a pair of rails (Lemma III.8): Q_j = W_j minus the other rails' cut vertices
        for a in range(q):
            for b in range(a + 1, q):
                Qp = [W[jj] - {x[(y, k)] for y in range(q) if y not in (a, b) for k in (jj, jj + 1)} for jj in range(1, L)]
                for k in range(len(Qp) - 1):
                    assert Qp[k] & Qp[k + 1] <= {x[(a, k + 2)], x[(b, k + 2)]}
                for k in range(len(Qp)):
                    for k2 in range(k + 1, len(Qp)):
                        for v in Qp[k] & Qp[k2]:
                            assert all(v in Qp[k3] for k3 in range(k, k2 + 1))
        railof = {v: a for a, Pth in enumerate(rails) for v in Pth}

        def syms(jj):
            out = {('M', a) for a in range(q) if x[(a, jj)] != x[(a, jj + 1)]}
            stay = c[jj] & c[jj + 1]
            Wj = W[jj]
            for u, v in G.subgraph(Wj).edges():
                if u in railof and v in railof and railof[u] != railof[v] and not (u in stay and v in stay):
                    out.add(('P',) + tuple(sorted((railof[u], railof[v]))))
            off = Wj - set(railof)
            for cc in nx.connected_components(G.subgraph(off)):
                att = {railof[u] for v in cc for u in G[v] if u in railof and u in Wj}
                for a in att:
                    for b in att:
                        if a < b:
                            out.add(('P', a, b))
            return out
        sy = [None] + [syms(jj) for jj in range(1, L)]
        for s0 in range(1, L):                   # Lemma III.13 on every sub-run
            for e0 in range(s0, L):
                st['runs'] += 1
                Y = set().union(*W[s0:e0 + 1])
                allsym = set().union(*sy[s0:e0 + 1])
                triv = {a for a in range(q) if ('M', a) not in allsym}
                for u, v in G.subgraph(Y).edges():
                    if u in railof and v in railof and railof[u] != railof[v]:
                        a, b = sorted((railof[u], railof[v]))
                        if not (a in triv and b in triv):
                            st['edge_symbol'] += 1
                            assert ('P', a, b) in allsym
        for _ in range(6):                       # Lemma III.2: restriction; Lemma III.10: extension
            A = grow(rng, G, U, bdU, rng.randint(0, 2))
            if good_count(G, U, A, bdU) > 2:
                continue
            for s0 in range(1, L):
                e0 = rng.randint(s0, L - 1)
                Y = set().union(*W[s0:e0 + 1])
                assert good_count(G, Y, A, c[s0] | c[e0 + 1]) <= 2
                st['restrict'] += 1
            i1 = rng.randint(i0, j0)
            j1 = rng.randint(i1, j0)
            assert good_count(G, span(i1, j1), A, S[i1] | S[j1]) <= 2
            st['restrict_int'] += 1
        for jj in range(1, L):
            Wj = W[jj]
            for _ in range(4):
                A = grow(rng, G, Wj, c[jj] | c[jj + 1], rng.randint(0, 2))
                if good_count(G, Wj, A, c[jj] | c[jj + 1]) > 2:
                    continue
                Uj = beta[jj] | beta[jj + 1]
                bd = S[idx[jj - 1]] | S[idx[jj + 1]]
                col = {v: (v in A) for v in Wj}
                for Pth in mpaths[jj]:            # initial segments up to c_j, coloured like their end in c_j
                    k = next(k for k, v in enumerate(Pth) if v in c[jj])
                    for v in Pth[:k]:
                        assert v not in Wj
                        col[v] = col[Pth[k]]
                for Pth in mpaths[jj + 1]:        # final segments from c_{j+1}
                    k = next(k for k, v in enumerate(Pth) if v in c[jj + 1])
                    for v in Pth[k + 1:]:
                        assert v not in Wj
                        col[v] = col[Pth[k]]
                todo = Uj - set(col)
                while todo:
                    front = [v for v in todo if any(u in col for u in G[v] if u in Uj)]
                    if not front:
                        v = min(todo)
                        col[v] = True
                    else:
                        v = rng.choice(front)
                        col[v] = col[rng.choice([u for u in G[v] if u in col and u in Uj])]
                    todo.discard(v)
                A2 = {v for v in Uj if col[v]}
                assert A2 & Wj == A
                assert good_count(G, Uj, A2, bd) <= good_count(G, Wj, A, c[jj] | c[jj + 1])
                st['extend'] += 1
    print("III.1-III.10 and III.13 on random path decompositions:", st)


if __name__ == "__main__":
    main()
