"""Many hubs in one block: hub u, hubs x_1..x_m on a path, each x_i with a fan-chain of crossed gadgets
ending at x_{i+1}. Measure the T-congestion of the Theorem-G construction (global R_0 by Kruskal on
T-distance) as m grows, for adversarial-ish trees."""
import random, networkx as nx
from theoremG import chain_gadget, check, build_W, congestion, srt
from collections import defaultdict
def ffx(m, d, cols=1):
    S=nx.Graph(); H={'u'}
    for i in range(m):
        x=('x',i); H.add(x); S.add_edge('u',x)
        us=[('w',i,j) for j in range(d)]
        chain_gadget(S,x,us,cols,('g',i))
        S.add_edge(us[-1],('x',(i+1)%m))
        if i+1<m: S.add_edge(x,('x',i+1))
    return S,H
def build_W2(S,H,T,z):
    # like build_W but R_0 by Kruskal preferring short T-paths
    L=[v for v in S if v not in H]
    W,st=build_W(S,H,T,z)
    # rebuild: drop R_0 edges and attachments, redo R_0 greedily
    F=T.subgraph(L); base=nx.Graph(); base.add_nodes_from(S); base.add_edges_from(F.edges())
    for a,b in W.edges():
        if a in H or b in H: continue
        if not F.has_edge(a,b): pass
    dT=lambda a,b: nx.shortest_path_length(T,a,b)
    # keep R_x edges (those between leaf comps at same hub) = W edges among L not in F whose T-path length is short? simpler: recompute all by Kruskal
    cand=sorted(((dT(a,b),a,b) for a,b in S.edges() if a not in H and b not in H and not F.has_edge(a,b)), key=lambda t:t[0])
    uf={v:v for v in L}
    def find(v):
        uf.setdefault(v,v)
        while uf[v]!=v: uf[v]=uf[uf[v]]; v=uf[v]
        return v
    for a,b in F.edges(): uf[find(a)]=find(b)
    W2=base.copy()
    for _,a,b in cand:
        if find(a)!=find(b): uf[find(a)]=find(b); W2.add_edge(a,b)
    for x in H: uf.setdefault(x,x)
    for a,b in st["attach_pool"]:
        if find(a)!=find(b): uf[find(a)]=find(b); W2.add_edge(a,b)
    assert nx.is_tree(W2)
    return W2
rng=random.Random(5)
for m in (3,6,12,24):
    S,H=ffx(m,4)
    z={x: next((v for v in S[x] if v not in H), next(v for v in S if v not in H)) for x in H}
    w1=w2=0
    for trial in range(20):
        for a,b in S.edges():
            S[a][b]['r']=rng.random()*(0.01 if (a in H or b in H) and (trial%2 or rng.random()<.5) else 1)
        T=nx.minimum_spanning_tree(S,weight='r')
        c1,st=check(S,H,T,z); w1=max(w1,c1)
        w2=max(w2,congestion(T,build_W2(S,H,T,z)))
    print("m",m,"N",len(S),"Theorem-G construction",w1,"Kruskal-by-T-distance",w2,flush=True)
