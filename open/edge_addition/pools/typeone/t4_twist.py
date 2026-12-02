"""Test 4: for every bond (A,B) of small type-I S: |C ∩ δA| - 2*(#quads whose diagonals are monochromatic, split
ab|cd).  Also for every T (random + climbed): #cycles of twisted 2-factor F_T and max crossing of F_T over T-cuts."""
import sys, os, random
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(int(sys.argv[1])); worst = 0; cnt = 0
for it in range(int(sys.argv[2])):
    if rng.random() < 0.4:
        n = rng.randint(6, 13); S = random_type_one(n, rng, p_cross=1.0, p_keep=rng.choice([0.7, 1.0]), hub_bias=0.6)
    else:
        S, n = strip_graph(random_cells(rng, rng.randint(2, 6), 3))
        if n > 16: continue
    Q = crossed_quads(S, n); cnt += 1
    for r in range(1, 2 ** (n - 1)):
        A = {v for v in range(n) if r >> v & 1}
        B = set(range(n)) - A
        if not nx.is_connected(S.subgraph(A)) or not nx.is_connected(S.subgraph(B)): continue
        cr = sum(((v in A) != (((v + 1) % n) in A)) for v in range(n))
        used = sum(1 for (a, c, b, d) in Q if ((a in A) == (b in A)) and ((c in A) == (d in A)) and ((a in A) != (c in A)))
        val = cr - 2 * used
        if val > worst:
            worst = val; print(n, val, cr, used, sorted(S.edges()), sorted(A), flush=True)
print("graphs", cnt, "worst", worst)
