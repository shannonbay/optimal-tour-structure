"""Test 3: for small type-I graphs, enumerate all bonds (A,B) of S; max components of P0[A] (P0 = C + crossed)."""
import sys, os, random, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(int(sys.argv[1])); worst = 0; cnt=0
for it in range(int(sys.argv[2])):
    if rng.random()<0.5:
        n = rng.randint(6, 13); S = random_type_one(n, rng, p_cross=1.0, p_keep=rng.choice([0.7,1.0]), hub_bias=0.6)
    else:
        S, n = strip_graph(random_cells(rng, rng.randint(2,4), 4))
        if n > 15: continue
    P = pool_P0(S, n); cnt+=1
    for r in range(1, 2 ** (n - 1)):
        A = [v for v in range(n) if r >> v & 1]; B = [v for v in range(n) if not r >> v & 1]
        if not nx.is_connected(S.subgraph(A)) or not nx.is_connected(S.subgraph(B)): continue
        c = nx.number_connected_components(P.subgraph(A))
        if c > worst:
            worst = c; print(n, c, sorted(S.edges()), A, flush=True)
print("graphs", cnt, "worst comps", worst)
