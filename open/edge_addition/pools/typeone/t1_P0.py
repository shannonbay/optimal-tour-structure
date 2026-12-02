"""Test 1: pool P0 = C + crossed chords on random type-I graphs; hill-climb T to maximise exact best congestion."""
import sys, os, random, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n_lo, n_hi = 8, 14
worst = 0; t0 = time.time(); cnt = 0
while time.time() - t0 < float(sys.argv[2] if len(sys.argv) > 2 else 120):
    n = rng.randint(n_lo, n_hi)
    S = random_type_one(n, rng, p_cross=rng.choice([0.3, 0.7, 1.0]), p_keep=rng.choice([0.6, 1.0]),
                        hub_bias=rng.choice([0.2, 0.8]))
    P = pool_P0(S, n)
    hubs = [v for v in S if S.degree(v) >= 4]
    T = random_tree(S, rng) if rng.random() < 0.5 else star_biased_tree(S, rng, hubs)
    k, T = climb(S, P, T, 40, rng)
    cnt += 1
    if k > worst:
        worst = k
        print(f"n={n} k={k} edges={sorted(S.edges())} T={sorted(T.edges())}", flush=True)
print("instances", cnt, "worst", worst)
