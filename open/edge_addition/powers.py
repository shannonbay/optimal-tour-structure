"""Brute-force checks for SPECIAL_METRICS.md, and the weaker theorem with power 3D - 2.

Usage: python powers.py walk       random bounded-degree graphs and closed walks
       python powers.py euclid     greedy spanners of random points; compares with the optimal tour
       python powers.py exact      least power with an optimal tour, for random bounded-degree weighted graphs
       python powers.py cube       cube conjecture: all connected graphs with 5 to 7 vertices, several weightings,
                                   and random larger sparse ones
"""
import itertools
import math
import random
import sys

import networkx as nx


def reduce_walk(walk):
    """Keep every edge at most twice: same parity, still connected. Returns an Euler circuit (cyclic list)."""
    count = {}
    for a, b in zip(walk, walk[1:] + walk[:1]):
        e = (min(a, b), max(a, b))
        count[e] = count.get(e, 0) + 1
    M = nx.MultiGraph()
    for (a, b), c in count.items():
        for _ in range(2 - c % 2):
            M.add_edge(a, b)
    return [a for a, _ in nx.eulerian_circuit(M)]


def shortcut(circuit, D):
    """Choose one occurrence of every vertex so that the gaps are at most 3 D - 2 steps (D >= 2)."""
    m, k = len(circuit), D
    count = {}
    for v in circuit:
        count[v] = count.get(v, 0) + 1
    assert max(count.values()) <= D
    t = m // k
    blocks = [list(range(i * k, (i + 1) * k if i < t - 1 else m)) for i in range(t)]
    chosen = {}
    if t:
        B = nx.Graph()
        B.add_nodes_from((("b", i) for i in range(t)), bipartite=0)
        for i, K in enumerate(blocks):
            B.add_edges_from((("b", i), ("v", circuit[p])) for p in K)
        match = nx.bipartite.maximum_matching(B, [("b", i) for i in range(t)])
        for i, K in enumerate(blocks):
            v = match[("b", i)][1]  # Hall's condition holds
            chosen[v] = next(p for p in K if circuit[p] == v)
    for p, v in enumerate(circuit):
        chosen.setdefault(v, p)
    pos = sorted(chosen.values())
    gaps = [b - a for a, b in zip(pos, pos[1:] + [pos[0] + m])]
    assert max(gaps) <= max(3 * k - 2, 1), (m, k, max(gaps))
    return [circuit[p] for p in pos], max(gaps)


def walk_test():
    rng, worst = random.Random(34), {}
    for _ in range(4000):
        n, D = rng.randint(3, 60), rng.randint(2, 6)
        S = nx.Graph([(i, i + 1) for i in range(n - 1)]) if rng.random() < .3 else nx.Graph()
        S.add_node(0)
        for v in range(1, n):
            if v not in S:
                S.add_edge(v, rng.choice([u for u in S if S.degree(u) < D]))
        for _ in range(rng.randint(0, n)):
            a, b = rng.sample(range(n), 2)
            if S.degree(a) < D and S.degree(b) < D:
                S.add_edge(a, b)
        order = rng.sample(range(n), n)
        walk = []
        for a, b in zip(order, order[1:] + order[:1]):
            walk += nx.shortest_path(S, a, b)[:-1]
        c = reduce_walk(walk)
        assert set(c) == set(range(n)) and len(c) <= len(walk)
        D = max(d for _, d in S.degree())
        T, gap = shortcut(c, D)
        assert sorted(T) == list(range(n))
        # every step of T is within `gap` hops in S
        assert all(nx.shortest_path_length(S, a, b) <= gap for a, b in zip(T, T[1:] + T[:1]))
        worst[D] = max(worst.get(D, 0), gap)
    print("4000 graphs; largest gap by maximum degree:", dict(sorted(worst.items())))


def tsp(D):
    n = len(D)
    best = {(1, 0): (0, None)}
    for size in range(2, n + 1):
        for sub in itertools.combinations(range(1, n), size - 1):
            mask = 1 | sum(1 << x for x in sub)
            for x in sub:
                prev = mask & ~(1 << x)
                best[mask, x] = min((best[prev, y][0] + D[y][x], y) for y in [0, *sub] if y != x and (prev, y) in best)
    full = (1 << n) - 1
    val, x = min((best[full, x][0] + D[x][0], x) for x in range(1, n))
    path, mask = [], full
    while x is not None:
        path.append(x)
        mask, x = mask & ~(1 << x), best[mask, x][1]
    return val, path[::-1]


def euclid():
    rng = random.Random(34)
    for t in (1.1, 1.5, 2.0):
        ratios, gaps, degs, plain = [], [], [], 0
        for _ in range(40):
            n = 9
            P = [(rng.random(), rng.random() * rng.choice((1, .05))) for _ in range(n)]
            D = [[math.dist(p, q) for q in P] for p in P]
            S = nx.Graph()
            S.add_nodes_from(range(n))
            for w, a, b in sorted((D[a][b], a, b) for a, b in itertools.combinations(range(n), 2)):
                if nx.single_source_dijkstra_path_length(S, a).get(b, math.inf) > t * w:
                    S.add_edge(a, b, weight=w)
            opt, tour = tsp(D)
            walk = []
            for a, b in zip(tour, tour[1:] + tour[:1]):
                walk += nx.dijkstra_path(S, a, b)[:-1]
            d = max(x for _, x in S.degree())
            T, gap = shortcut(reduce_walk(walk), d)
            L = sum(D[a][b] for a, b in zip(T, T[1:] + T[:1]))
            assert L <= t * opt + 1e-9
            ratios.append(L / opt)
            gaps.append(gap)
            degs.append(d)
            plain += any(all(S.has_edge(a, b) for a, b in zip((0,) + p, p + (0,))) for p in itertools.permutations(range(1, n)))
        print(f"t={t}: tour/opt at most {max(ratios):.3f}, mean {sum(ratios) / 40:.3f}; largest gap {max(gaps)}, largest "
              f"degree {max(degs)}; the spanner itself has a Hamiltonian cycle in {plain} of 40", flush=True)


def held_karp(D, allowed):
    """Independent of `tsp`: cheapest tour that uses only allowed pairs."""
    n = len(D)
    f = {(1, 0): 0}
    for mask in range(1, 1 << n, 2):
        for x in range(n):
            if (mask, x) in f:
                for y in range(n):
                    if not mask >> y & 1 and allowed[x][y]:
                        key = (mask | 1 << y, y)
                        f[key] = min(f.get(key, math.inf), f[mask, x] + D[x][y])
    full = (1 << n) - 1
    return min((f[full, x] + D[x][0] for x in range(1, n) if (full, x) in f and allowed[x][0]), default=math.inf)


def exact():
    rng, count, bad = random.Random(34), {}, 0
    for _ in range(600):
        n, D = rng.randint(5, 10), rng.randint(2, 4)
        S = nx.Graph()
        S.add_node(0)
        for v in range(1, n):
            S.add_edge(v, rng.choice([u for u in S if S.degree(u) < D][-rng.choice((1, 3, 9)):]))
        for _ in range(rng.randint(0, n)):
            a, b = rng.sample(range(n), 2)
            if S.degree(a) < D and S.degree(b) < D:
                S.add_edge(a, b)
        for a, b in S.edges:
            S[a][b]["weight"] = rng.choice((1, rng.randint(1, 20)))
        d = dict(nx.all_pairs_dijkstra_path_length(S))
        hop = dict(nx.all_pairs_shortest_path_length(S))
        W = [[d[a][b] for b in range(n)] for a in range(n)]
        opt = held_karp(W, [[True] * n] * n)
        h = next(h for h in range(1, n) if held_karp(W, [[hop[a][b] <= h for b in range(n)] for a in range(n)]) == opt)
        top = max(x for _, x in S.degree())
        bad += h > 3 * top - 2
        count[top, h] = count.get((top, h), 0) + 1
    print("600 graphs, (maximum degree, least power): count", dict(sorted(count.items())), "violations", bad)


def cube():
    rng = random.Random(35)
    from networkx.generators.atlas import graph_atlas_g

    def check(S):
        S = nx.convert_node_labels_to_integers(S)
        n = len(S)
        d = dict(nx.all_pairs_dijkstra_path_length(S))
        hop = dict(nx.all_pairs_shortest_path_length(S))
        W = [[d[a][b] for b in range(n)] for a in range(n)]
        near = [[hop[a][b] <= 3 for b in range(n)] for a in range(n)]
        if all(map(all, near)):
            return False
        assert held_karp(W, [[True] * n] * n) == held_karp(W, near), list(S.edges(data="weight"))
        return True

    tested = 0
    for S in graph_atlas_g():
        if len(S) >= 5 and nx.is_connected(S):
            for choices in ((1,), (1, 100), (1, 2, 3), tuple(range(1, 50))):
                for a, b in S.edges:
                    S[a][b]["weight"] = rng.choice(choices)
                tested += check(S)
    print("small graphs: tested", tested, "(cube not complete); no violation", flush=True)
    tested = 0
    for _ in range(600):
        n = rng.randint(8, 12)
        S = nx.path_graph(n)
        for _ in range(rng.randint(1, 4)):   # long cycles that share vertices
            a, b = rng.sample(range(n), 2)
            S.add_edge(a, b)
        for v in rng.sample(range(n - 1), rng.randint(0, n // 3)):
            if S.has_edge(v, v + 1):
                S.remove_edge(v, v + 1)
        if not nx.is_connected(S):
            continue
        choices = rng.choice(((1,), (1, 100), tuple(range(1, 30))))
        for a, b in S.edges:
            S[a][b]["weight"] = rng.choice(choices)
        tested += check(S)
    print("larger sparse graphs: tested", tested, "; no violation", flush=True)


if __name__ == "__main__":
    {"walk": walk_test, "euclid": euclid, "exact": exact, "cube": cube}[sys.argv[1]]()
