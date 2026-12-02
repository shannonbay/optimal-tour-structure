"""Test 2: pool P0 = C + crossed chords on random ladder strips with fans (hubs) and ears; hill-climb T."""
import sys, os, random, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
seed = int(sys.argv[1]); budget = float(sys.argv[2]); L = int(sys.argv[3]); iters = int(sys.argv[4])
rng = random.Random(seed); worst = 0; t0 = time.time(); cnt = 0
while time.time() - t0 < budget:
    S, n = strip_graph(random_cells(rng, L, 5), rng, ears=rng.randint(0, 2), ear_cells=lambda r: random_cells(r, 3, 4))
    P = pool_P0(S, n)
    hubs = [v for v in S if S.degree(v) >= 4]
    T = random_tree(S, rng) if rng.random() < 0.5 else star_biased_tree(S, rng, hubs)
    k, T = climb(S, P, T, iters, rng); cnt += 1
    if k > worst:
        worst = k
        print(f"n={n} k={k} S={sorted(S.edges())} T={sorted(T.edges())}", flush=True)
print("instances", cnt, "worst", worst, "time", time.time() - t0)
