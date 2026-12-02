"""Test 5: number of cycles of the twisted 2-factor F_T, and max T-cut crossing of F_T (should be <= 2)."""
import sys, os, random
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(int(sys.argv[1])); worst_cyc = 0; worst_cr = 0; cnt = 0
for it in range(int(sys.argv[2])):
    if rng.random() < 0.4:
        n = rng.randint(6, 30); S = random_type_one(n, rng, p_cross=1.0, p_keep=rng.choice([0.7, 1.0]), hub_bias=0.6)
    else:
        S, n = strip_graph(random_cells(rng, rng.randint(2, 12), 4), rng, ears=rng.randint(0, 3),
                           ear_cells=lambda r: random_cells(r, 4, 3))
    for rep in range(5):
        T = random_tree(S, rng) if rep % 2 else star_biased_tree(S, rng, [v for v in S if S.degree(v) > 3])
        dist = dict(nx.all_pairs_shortest_path_length(T)); D = lambda x, y: dist[x][y]
        F, tw = twisted_factor(S, n, T, D)
        assert all(F.degree(v) == 2 for v in F)
        cyc = nx.number_connected_components(F)
        cr = congestion(T, F)  # max over T-edges of F-edges crossing
        cnt += 1
        if cyc > worst_cyc: worst_cyc = cyc; print("cycles", cyc, n, sorted(S.edges()), sorted(T.edges()), flush=True)
        if cr > worst_cr: worst_cr = cr; print("cross", cr, n, flush=True)
print("cases", cnt, "max cycles", worst_cyc, "max crossing", worst_cr)
