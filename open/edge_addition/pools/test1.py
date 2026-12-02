import random, networkx as nx, numpy as np, sys, time
from phi import *
rng = random.Random(1)
# 1. single tour = wheel rim order with hub inserted; Phi should equal max crossing over tree cuts
W = nx.wheel_graph(8)  # hub 0, rim 1..7
C = [0,1,2,3,4,5,6,7]
G = {tuple(sorted((C[i], C[(i+1)%8]))) for i in range(8)}
best=0
for _ in range(40):
    T = random_tree(W, rng); v,_ = phi_T(W, T, G); best=max(best,v)
print("wheel single tour, max Phi_T over 40 trees", best)
# 2. cube
for S in [nx.wheel_graph(9), nx.complete_bipartite_graph(2,6), nx.grid_2d_graph(3,3)]:
    S = nx.convert_node_labels_to_integers(S)
    G = cube_pairs(S); vals=[phi_T(S, random_tree(S,rng), G)[0] for _ in range(10)]
    print("cube", max(vals))
# 3. Theorem A upper bound: random weights, ratio of best tour in G to opt <= Phi_MST
from itertools import permutations
def ratio(S, G, w):
    for (u,v),x in zip(S.edges(), w): S[u][v]['w']=x
    d = dict(nx.all_pairs_dijkstra_path_length(S, weight='w'))
    n=len(S); nodes=list(S)
    full=[[j for j in range(n) if j!=i] for i in range(n)]
    cost=[[d[nodes[i]][nodes[j]] for j in range(n)] for i in range(n)]
    pos={v:i for i,v in enumerate(nodes)}
    adj=[[] for _ in range(n)]
    for a,b in G: adj[pos[a]].append(pos[b]); adj[pos[b]].append(pos[a])
    opt,_=hk_tour(n,cost,full); best,_=hk_tour(n,cost,adj)
    T=nx.minimum_spanning_tree(S,weight='w')
    # Phi bound at this specific weight: sum_e w_e cross / w(T) >= ratio; check  best <= min_H sum w cross
    P,m=tree_paths(T,nodes)
    idx=list(T.edges())
    wt=np.array([T[a][b]['w'] for a,b in idx])
    tc=[[sum(wt[e] for e in P[nodes[i],nodes[j]]) if i!=j else 0 for j in range(n)] for i in range(n)]
    tb,_=hk_tour(n,tc,adj)
    return best/opt, tb/wt.sum(), best<=tb+1e-9, opt>=wt.sum()-1e-9
S = nx.convert_node_labels_to_integers(nx.complete_bipartite_graph(2,5))
G = {tuple(sorted(e)) for e in S.edges()} | {(2,3),(3,4),(4,5),(5,6)}
bad=0
for _ in range(200):
    w=[rng.choice([rng.random(), 0.01, 5*rng.random()]) for _ in S.edges()]
    r,b,ok1,ok2=ratio(S,G,w)
    if not(ok1 and ok2 and r<=b+1e-9): bad+=1
print("Theorem A check failures:", bad)
