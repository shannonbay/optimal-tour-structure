"""Test 7: repo's zigzag strip (pools/strip.py, imported read-only), relabelled to its reference cycle
p_0..p_{n-1}, q_{n-1}..q_0; F_T one cycle and crossing <= 2 for random, hub-star and hill-climbed T."""
import sys, os, random
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from common import *
from strip import strip
rng = random.Random(7); worst = 0; cnt = 0
for U in (4, 8, 16, 32):
    for L in (2, 4, 6):
        G, H = strip(U, L); m = U * (L + 1)
        order = [('p', i) for i in range(m)] + [('q', i) for i in range(m - 1, -1, -1)]
        lab = {v: k for k, v in enumerate(order)}; S = nx.relabel_nodes(G, lab); n = len(order)
        assert is_type_one(S, n)
        hubs = {lab[h] for h in H}
        def score(T):
            dist = dict(nx.all_pairs_shortest_path_length(T)); F, _ = twisted_factor(S, n, T, lambda x, y: dist[x][y])
            assert nx.is_connected(F) and all(F.degree(v) == 2 for v in F)
            return congestion(T, F)
        for rep in range(4):
            T = random_tree(S, rng) if rep % 2 else star_biased_tree(S, rng, hubs)
            s, _ = climb(S, None, T, 30 if n <= 140 else 8, rng, score=score); cnt += 1
            worst = max(worst, s)
        print(U, L, n, "quads", len(crossed_quads(S, n)), "worst so far", worst, flush=True)
print("cases", cnt, "max crossing of F_T", worst)
