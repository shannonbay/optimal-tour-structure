"""How few pairs contain an optimal tour for EVERY weighting of S? (Heuristic estimate.)

Usage: python universal.py | python universal.py outerplanar | python universal.py converse
       | python universal.py k2n | python universal.py wheels
For sampled weightings, pairs of S^3 are removed greedily while every sample keeps an optimal tour. The
result is only good for the samples, so it is an estimate from below of what this greedy order needs.
"""
import itertools
import random
import sys

import networkx as nx


def held_karp(W, ok):
    n = len(W)
    nb = [[y for y in range(1, n) if ok[x][y]] for x in range(n)]
    f = [{} for _ in range(1 << n)]
    f[1][0] = 0
    for mask in range(1, 1 << n, 2):
        for x, v in f[mask].items():
            for y in nb[x]:
                if not mask >> y & 1:
                    g = f[mask | 1 << y]
                    if v + W[x][y] < g.get(y, 1 << 60):
                        g[y] = v + W[x][y]
    return min((v + W[x][0] for x, v in f[-1].items() if x and ok[x][0]), default=1 << 60)


def estimate(S, samples, rng):
    S = nx.convert_node_labels_to_integers(S)
    n = len(S)
    cube = nx.power(S, 3)
    ok = [[cube.has_edge(a, b) for b in range(n)] for a in range(n)]
    data = []
    for _ in range(samples):
        choices = rng.choice(((1, 50), (1, 2, 3), tuple(range(1, 40)), (1, 10, 100)))
        for a, b in S.edges:
            S[a][b]["w"] = rng.choice(choices)
        d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
        W = [[d[a][b] for b in range(n)] for a in range(n)]
        data.append((W, held_karp(W, ok)))
    pairs = list(cube.edges)
    rng.shuffle(pairs)
    hop = dict(nx.all_pairs_shortest_path_length(S))
    pairs.sort(key=lambda e: -hop[e[0]][e[1]])
    keep = cube.number_of_edges()
    hard = []      # samples that refused a removal are tried first
    for a, b in pairs:
        ok[a][b] = ok[b][a] = False
        order = sorted(range(len(data)), key=lambda i: -hard.count(i)) if hard else range(len(data))
        bad = next((i for i in order if held_karp(data[i][0], ok) > data[i][1]), None)
        if bad is None:
            keep -= 1
        else:
            hard.append(bad)
            ok[a][b] = ok[b][a] = True
    left = [e for e in itertools.combinations(range(n), 2) if ok[e[0]][e[1]]]
    return n, S.number_of_edges(), cube.number_of_edges(), keep, [sum(hop[a][b] == h for a, b in left) for h in (1, 2, 3)]


def main():
    rng = random.Random(34)
    fan = nx.path_graph(7)
    fan.add_edges_from((7, i) for i in range(7))
    spider = nx.Graph([(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
    fams = {"path": nx.path_graph(8), "star": nx.star_graph(7), "spider": spider, "cycle": nx.cycle_graph(8), "fan": fan,
            "wheel": nx.wheel_graph(8), "grid 2x4": nx.grid_2d_graph(2, 4), "cubic": nx.cubical_graph(),
            "K(3,5)": nx.complete_bipartite_graph(3, 5), "K(2,6)": nx.complete_bipartite_graph(2, 6),
            "theta": nx.Graph([(0, 1), (1, 2), (2, 7), (0, 3), (3, 4), (4, 7), (0, 5), (5, 6), (6, 7)])}
    for name, S in fams.items():
        print(name, "(N, edges of S, pairs of the cube, pairs kept, by hop distance):", estimate(S, 250, rng), flush=True)


def outerplanar():
    """The boundary order is optimal for every weighting of a connected outerplanar graph."""
    rng, tested, trees = random.Random(7), 0, 0
    while tested < 400:
        n = rng.randint(4, 10)
        chords = []
        for e in rng.sample(list(itertools.combinations(range(n), 2)), n * (n - 1) // 2):
            if all(not (a < e[0] < b < e[1] or e[0] < a < e[1] < b) for a, b in chords):
                chords.append(e)
        S = nx.Graph(chords)                      # a maximal outerplanar graph with boundary 0, ..., n-1
        drop = rng.random()
        for e in rng.sample(list(S.edges), S.number_of_edges()):
            if rng.random() < drop:
                S.remove_edge(*e)
                if not nx.is_connected(S):
                    S.add_edge(*e)
        for a, b in S.edges:
            S[a][b]["w"] = rng.choice((1, 50, rng.randint(1, 40)))
        d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
        W = [[d[a][b] for b in range(n)] for a in range(n)]
        for a, b, c, e in itertools.combinations(range(n), 4):
            assert W[a][c] + W[b][e] >= max(W[a][b] + W[c][e], W[a][e] + W[b][c])
        assert sum(W[i][(i + 1) % n] for i in range(n)) == held_karp(W, [[True] * n] * n)
        tested += 1
        trees += nx.is_tree(S)
    print("400 connected outerplanar graphs (", trees, "of them trees): the boundary order is optimal")


def converse():
    """All connected graphs with 4 to 7 vertices: some tour optimal for all weightings with weights 1 and 1000
    (7 vertices: for 150 sampled ones) exactly when the graph is outerplanar (planar with an apex added)."""
    import numpy as np
    from networkx.generators.atlas import graph_atlas_g
    rng, count = random.Random(5), {}
    for S in graph_atlas_g():
        n = len(S)
        if n < 4 or not nx.is_connected(S):
            continue
        A = S.copy()
        A.add_edges_from(("apex", v) for v in S)
        outer = nx.check_planarity(A)[0]
        P = [(0, *p) for p in itertools.permutations(range(1, n)) if p[0] < p[-1]]
        P = np.array(P)
        alive = np.ones(len(P), bool)
        E = list(S.edges)
        W = itertools.product((1, 1000), repeat=len(E)) if len(E) <= 9 and n < 7 else (
            [rng.choice((1, 1000)) for _ in E] for _ in range(150))
        for w in W:
            D = np.full((n, n), 10 ** 7)
            np.fill_diagonal(D, 0)
            for (a, b), x in zip(E, w):
                D[a, b] = D[b, a] = x
            for m in range(n):
                D = np.minimum(D, D[:, m:m + 1] + D[m:m + 1, :])
            L = D[P, np.roll(P, -1, axis=1)].sum(axis=1)
            alive &= L == L.min()
            if not alive.any():
                break
        count[n, outer, bool(alive.any())] = count.get((n, outer, bool(alive.any())), 0) + 1
    print("(N, outerplanar, a tour survived all weightings): number of graphs", count)
    assert all(o == a for _, o, a in count)


def k2n():
    """K(2,n): for links a, b and leaf i at u, every optimal tour uses ai or bi; without both, 3/2."""
    for n in (3, 4, 5, 6):
        u, v, N = n, n + 1, n + 2
        for exact in (True, False):
            worst = 99
            for i in range(n):
                for a, b in itertools.combinations([x for x in range(n) if x != i], 2):
                    S = nx.Graph()
                    for x in range(n):
                        wu, wv = (1, 1) if x in (a, b) else (1, 10) if x == i else (10, 1)
                        if not exact:
                            wu, wv = (1000, 1000) if x in (a, b) else (1, 10000) if x == i else (10000, 1)
                        S.add_edge(x, u, w=wu)
                        S.add_edge(x, v, w=wv)
                    d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
                    W = [[d[p][q] for q in range(N)] for p in range(N)]
                    opt = held_karp(W, [[True] * N] * N)
                    ok = [[True] * N for _ in range(N)]
                    for x in (a, b):
                        ok[x][i] = ok[i][x] = False
                    worst = min(worst, held_karp(W, ok) / opt)
            print(f"K(2,{n}) {'weights 1, 10' if exact else 'nearly 0 leaves'}: without ai and bi the best tour is at least "
                  f"{worst:.4f} times the optimum, for every a, b, i", flush=True)
            assert worst > (1 if exact else 1.49)
    # an independent set of s leaves forces a factor s - 1, for any set of pairs
    rng, tested = random.Random(2), {}
    for _ in range(300):
        n = rng.randint(3, 7)
        N, q = n + 2, rng.random()
        ok = [[False] * N for _ in range(N)]
        for a, b in itertools.combinations(range(N), 2):
            if b >= n or rng.random() < q:
                ok[a][b] = ok[b][a] = True
        I = next(c for k in range(n, 0, -1) for c in itertools.combinations(range(n), k)
                 if not any(ok[a][b] for a, b in itertools.combinations(c, 2)))
        if len(I) == n:
            continue
        S = nx.Graph()
        for x in range(n):
            S.add_edge(x, n, w=0 if x in I else 1)
            S.add_edge(x, n + 1, w=1 if x in I else 0)
        d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
        W = [[d[p][r] for r in range(N)] for p in range(N)]
        opt, best = held_karp(W, [[True] * N] * N), held_karp(W, ok)
        assert opt == 2 and best >= 2 * len(I) - 2
        if best < 1 << 50:
            tested[len(I)] = tested.get(len(I), 0) + 1
    print("random pair sets with a tour, by independence number s (factor at least s - 1 in all):", tested)


def k2t(S):
    """Largest t such that S has a K(2, t) minor, by brute force."""
    S = nx.convert_node_labels_to_integers(S)
    n = len(S)
    nb = [sum(1 << y for y in S[x]) for x in range(n)]
    conn, N = [False] * (1 << n), [0] * (1 << n)
    for m in range(1, 1 << n):
        x = (m & -m).bit_length() - 1
        N[m] = N[m & (m - 1)] | nb[x]
        seen, new = 1 << x, 1 << x
        while new:
            new = N[new] & m & ~seen if new else 0
            seen |= new
        conn[m] = seen == m
    best = 0
    for A in range(1, 1 << n):
        if not conn[A]:
            continue
        rest = ((1 << n) - 1) & ~A
        B = rest
        while B:
            if conn[B] and A < B:
                R = rest & ~B
                touch = []
                m = R
                while m:
                    if conn[m] and N[m] & A and N[m] & B:
                        touch.append(m)
                    m = (m - 1) & R
                touch = [m for m in touch if not any(o != m and o & m == o for o in touch)]

                def pack(i, used):
                    return max((1 + pack(j + 1, used | touch[j]) for j in range(i, len(touch)) if not touch[j] & used), default=0)
                best = max(best, pack(0, 0))
            B = (B - 1) & rest
    return best


def two_wheels(b, join=0):
    S = nx.Graph()
    for k in (0, 1):
        for i in range(b):
            S.add_edge((k, i), (k, (i + 1) % b))
            S.add_edge((k, i), "v")
    for i in range(join):
        S.add_edge((0, i), (1, (-i) % b))
    return S


def one_wheel():
    """Random weightings of one wheel: rim and spokes contain an optimal tour."""
    rng, bad = random.Random(37), 0
    for _ in range(3000):
        b = rng.randint(3, 8)
        S = nx.Graph()
        c = rng.choice(((1, 50), (1, 2, 3), tuple(range(1, 40)), (1, 10, 100)))
        for i in range(b):
            S.add_edge(i, (i + 1) % b, w=rng.choice(c))
            S.add_edge(i, b, w=rng.choice(c))
        d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
        W = [[d[p][q] for q in range(b + 1)] for p in range(b + 1)]
        rim = sum(W[i][(i + 1) % b] for i in range(b))
        best = rim + min(W[i][b] + W[b][(i + 1) % b] - W[i][(i + 1) % b] for i in range(b))
        bad += best > held_karp(W, [[True] * (b + 1)] * (b + 1))
    print("3000 weighted wheels with 4 to 9 vertices: rim order with the hub inserted is not optimal in", bad)


def wheels():
    """Two wheels with a common hub: for all i, j every optimal tour uses a pair in {i, i+1} x {j, j+1}."""
    one_wheel()
    for b, join in ((3, 0), (4, 0), (4, 1), (4, 3), (5, 0)):
        S = two_wheels(b, join)
        V = list(S)
        N, worst = len(V), 99
        for i, j in itertools.product(range(b), repeat=2):
            for x, y in S.edges:
                if y == "v" or x == "v":
                    k, p = x if y == "v" else y
                    S[x][y]["w"] = 1 if (p - (i, j)[k]) % b in (0, 1) else 50
                else:
                    S[x][y]["w"] = 1 if x[0] == y[0] else 50
            d = dict(nx.all_pairs_dijkstra_path_length(S, weight="w"))
            W = [[d[p][q] for q in V] for p in V]
            opt = held_karp(W, [[True] * N] * N)
            assert opt == 2 * (b - 1) + 4
            bad = {frozenset(((0, (i + s) % b), (1, (j + t) % b))) for s in (0, 1) for t in (0, 1)}
            ok = [[frozenset((p, q)) not in bad for q in V] for p in V]
            worst = min(worst, held_karp(W, ok) / opt)
            if b == 5 and i:
                break
        print(f"rims of {b}, {join} joining edges: without those pairs at least {worst:.4f} times the optimum;",
              "largest K(2,t) minor:", k2t(S) if N <= 9 else "not computed", flush=True)
        assert worst > 1


if __name__ == "__main__":
    {"outerplanar": outerplanar, "converse": converse, "k2n": k2n, "wheels": wheels}.get("".join(sys.argv[1:]), main)()
