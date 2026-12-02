"""Test 6: (a) Lemma H: twisting a random subset of quads gives one cycle. (b) end to end: random and adversarial
weights on small type-I S; ratio (best tour using only pairs of P0, metric closure) / opt <= 2."""
import sys, os, random, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(int(sys.argv[1]))
# (a)
bad = 0; cnt = 0; maxq = 0
for it in range(400):
    S, n = strip_graph(random_cells(rng, rng.randint(2, 25), 5), rng, ears=rng.randint(0, 4), ear_cells=lambda r: random_cells(r, 5, 3))
    Q = crossed_quads(S, n); maxq = max(maxq, len(Q))
    for rep in range(5):
        F = nx.cycle_graph(n)
        for (a, c, b, d) in Q:
            if rng.random() < 0.5:
                F.remove_edge(a, c); F.remove_edge(b, d); F.add_edge(a, b); F.add_edge(c, d)
        cnt += 1
        if not (all(F.degree(v) == 2 for v in F) and nx.is_connected(F)): bad += 1
print("(a) twist subsets:", cnt, "bad", bad, "max quads", maxq, flush=True)

def hk(n, D, allowed):
    """Held-Karp over Hamiltonian cycles using only allowed pairs (set of frozensets) or all if None."""
    INF = float('inf'); full = 1 << n
    dp = [[INF] * n for _ in range(full)]; dp[1][0] = 0
    ok = lambda i, j: allowed is None or frozenset((i, j)) in allowed
    for m in range(1, full, 2):
        for j in range(n):
            v = dp[m][j]
            if v == INF: continue
            for k in range(1, n):
                if not m >> k & 1 and ok(j, k):
                    nv = v + D[j][k]
                    if nv < dp[m | 1 << k][k]: dp[m | 1 << k][k] = nv
    return min(dp[full - 1][j] + D[j][0] for j in range(1, n) if ok(j, 0))

worst = 0; cnt = 0
for it in range(int(sys.argv[2])):
    n = rng.randint(5, 9)
    S = random_type_one(n, rng, p_cross=1.0, p_keep=rng.choice([0.6, 1.0]), hub_bias=0.6)
    allowed = {frozenset(e) for e in pool_P0(S, n).edges()}
    def ratio(w):
        H = S.copy()
        for (u, v) in H.edges(): H[u][v]['w'] = w[frozenset((u, v))]
        D = dict(nx.all_pairs_dijkstra_path_length(H, weight='w'))
        Dm = [[D[i][j] for j in range(n)] for i in range(n)]
        return hk(n, Dm, allowed) / hk(n, Dm, None)
    # adversarial: tree weighting, then hill-climb weights
    T = random_tree(S, rng)
    w = {frozenset(e): (rng.random() + 0.01 if T.has_edge(*e) else 50.0) for e in S.edges()}
    best = ratio(w)
    for step in range(30):
        w2 = dict(w); e = rng.choice(list(w2)); w2[e] = max(1e-3, w2[e] * rng.choice([0.3, 0.7, 1.5, 3.0]))
        r = ratio(w2)
        if r >= best: best, w = r, w2
    cnt += 1
    if best > worst: worst = best; print("ratio", round(best, 4), n, flush=True)
print("(b) instances", cnt, "max ratio", worst)
