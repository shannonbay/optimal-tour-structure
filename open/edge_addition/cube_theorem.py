"""The cube theorem of SPECIAL_METRICS.md, run literally and checked.

A closed walk through all vertices of a connected graph S becomes a Hamiltonian cycle of S^3 that is no longer.
Usage: python cube_theorem.py
"""
import random
from collections import Counter, defaultdict

import networkx as nx


def spanning(n, edges, ids):
    """Rooted spanning forest of the edges `ids`: head[id] = the child, and whether `ids` is acyclic."""
    adj = defaultdict(list)
    for i in ids:
        a, b = edges[i]
        adj[a].append((b, i))
        adj[b].append((a, i))
    seen, head, trees = set(), {}, 0
    for r in range(n):
        if r not in seen:
            trees += 1
            seen.add(r)
            stack = [r]
            while stack:
                v = stack.pop()
                for w, i in adj[v]:
                    if w not in seen:
                        seen.add(w)
                        head[i] = w
                        stack.append(w)
    return head, trees


def find_cycle(n, edges, ids):
    """Edge ids of a cycle among `ids`, or None."""
    G = nx.MultiGraph()
    for i in ids:
        G.add_edge(*edges[i], key=i)
    try:
        return [k for _, _, k, *_ in nx.find_cycle(G)]
    except nx.NetworkXNoCycle:
        return None


def cube_cycle(n, walk):
    edges = [(a, b) for a, b in zip(walk, walk[1:] + walk[:1])]
    ids = set(range(len(edges)))
    while True:  # step 1: drop cycles
        head1, trees = spanning(n, edges, ids)
        assert trees == 1
        c = find_cycle(n, edges, ids - set(head1))
        if c is None:
            break
        ids -= set(c)
    head2, _ = spanning(n, edges, ids - set(head1))
    head = {**head1, **head2}
    assert set(head) == ids and len(ids) <= 2 * n - 2
    # step 2: the pairs
    own, out, inn = {}, {}, defaultdict(list)
    tails = defaultdict(list)
    for i in ids:
        a, b = edges[i]
        inn[head[i]].append(i)
        tails[a if head[i] == b else b].append(i)
    for v in range(n):
        assert len(inn[v]) <= 2
        if len(inn[v]) == 2:
            e, f = inn[v]
            own[e], own[f] = f, e
        for e, f in zip(tails[v][::2], tails[v][1::2]):
            out[e], out[f] = f, e
    colour = {}

    def run(e):  # e gets A; then B for its own partner, A for that one's tail partner, ...
        while e is not None and e not in colour:
            colour[e] = "A"
            f = own.get(e)
            if f is None:
                return
            assert f not in colour
            colour[f] = "B"
            e = out.get(f)

    for e in ids:  # paths that start at an edge without a tail partner or without an own partner
        if e not in own:
            colour[e] = "A"
    for e in ids:
        if e not in own and e in out and out[e] not in colour:
            run(out[e])
    for e in ids:
        if e not in out and e not in colour:
            run(e)
    for e in ids:
        if e not in colour:
            run(e)
    A = {e for e in ids if colour[e] == "A"}
    for v in range(n):
        assert sum(e in A for e in inn[v]) <= 1
        inc = [e for e in ids if v in edges[e]]
        assert 2 * sum(e not in A for e in inc) <= len(inc)
    # step 3: transitions without B-B, merged to one circuit
    partner = {}
    for v in range(n):
        inc = sorted((e for e in ids if v in edges[e]), key=lambda e: e not in A)
        for x, y in zip(inc, inc[::-1]):
            partner[v, x] = y

    def trail(v, e):
        pos, start = [], (v, e)
        while True:  # leave v by e
            pos.append((v, e))
            a, b = edges[e]
            v = b if v == a else a
            e = partner[v, e]
            if (v, e) == start:
                return pos

    while True:
        e0 = min(ids)
        T = trail(edges[e0][0], e0)
        used = {e for _, e in T}
        if used == ids:
            break
        v, x = next((v, e) for e in used for v in edges[e] if any(f not in used and v in edges[f] for f in ids))
        u = next(f for f in ids if f not in used and v in edges[f])
        y, w = partner[v, x], partner[v, u]
        if (x not in A and w not in A) or (y not in A and u not in A):
            u, w = w, u
        for p, q in ((x, w), (y, u)):
            assert p in A or q in A
            partner[v, p], partner[v, q] = q, p
    # step 4: select
    m, chosen = len(T), {}
    for p, (v, e) in enumerate(T):
        if e in A:
            h = head[e]
            assert h not in chosen
            chosen[h] = p if h == v else (p + 1) % m
            assert T[chosen[h]][0] == h
    for p, (v, _) in enumerate(T):
        chosen.setdefault(v, p)
    pos = sorted(chosen.values())
    gap = max(b - a for a, b in zip(pos, pos[1:] + [pos[0] + m]))
    assert gap <= 3, gap
    return [T[p][0] for p in pos], [edges[e] for e in ids]


def main():
    rng, gaps = random.Random(36), Counter()
    for it in range(3000):
        n = rng.randint(3, 40)
        kind = it % 4
        S = (nx.random_labeled_tree(n, seed=rng.random() and it) if kind == 0 else nx.gnm_random_graph(n, rng.randint(n, 4 * n), seed=it)
             if kind == 1 else nx.complete_graph(min(n, 12)) if kind == 2 else nx.barabasi_albert_graph(n, 2, seed=it))
        if not nx.is_connected(S):
            continue
        n = len(S)
        for a, b in S.edges:
            S[a][b]["weight"] = rng.randint(1, 50)
        walk, reps = [], rng.randint(1, 3)
        order = [v for _ in range(reps) for v in rng.sample(range(n), n)]
        for a, b in zip(order, order[1:] + order[:1]):
            if a != b:
                walk += nx.shortest_path(S, a, b)[:-1]
        w = sum(S[a][b]["weight"] for a, b in zip(walk, walk[1:] + walk[:1]))
        T, M = cube_cycle(n, walk)
        d = dict(nx.all_pairs_dijkstra_path_length(S))
        assert sorted(T) == list(range(n))
        hop = dict(nx.all_pairs_shortest_path_length(S))
        steps = list(zip(T, T[1:] + T[:1]))
        assert all(hop[a][b] <= 3 for a, b in steps)
        assert sum(d[a][b] for a, b in steps) <= sum(S[a][b]["weight"] for a, b in M) <= w
        gaps[max(hop[a][b] for a, b in steps)] += 1
    print("walks turned into Hamiltonian cycles of the cube, by largest hop distance:", dict(gaps))


if __name__ == "__main__":
    main()
