"""Type-I zigzag strip: paths p_0..p_n, q_0..q_n; unit u = indices [s, s+L]; even units: hub p_s joined to
q_s..q_{s+L}; odd units: hub q_s joined to p_s..p_{s+L}; between units a crossing pair p_{e}q_{e+1}, q_e p_{e+1}.
Type-I (so no K_{2,5} minor), U hubs, X_U minor.  Theorem-G construction (theoremG.build_W, and a Kruskal
variant) under random, hub-star and hill-climbed trees."""
import sys, os, random
sys.dont_write_bytecode=True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from theoremG import build_W, congestion
from collections import defaultdict
def strip(U,L):
    S=nx.Graph(); n=U*(L+1)
    nx.add_path(S,[('p',i) for i in range(n)]); nx.add_path(S,[('q',i) for i in range(n)])
    S.add_edge(('p',0),('q',0)); S.add_edge(('p',n-1),('q',n-1))
    H=set()
    for u in range(U):
        s=u*(L+1); a,b=('p','q') if u%2==0 else ('q','p')
        H.add((a,s))
        for j in range(s,s+L+1): S.add_edge((a,s),(b,j))
        e=s+L
        if u<U-1: S.add_edge(('p',e),('q',e+1)); S.add_edge(('q',e),('p',e+1))
    return S,H
def W_kruskal(S,H,T):
    L=[v for v in S if v not in H]
    F=T.subgraph(L)
    dist=lambda a,b: nx.shortest_path_length(T,a,b)
    W=nx.Graph(); W.add_nodes_from(S); W.add_edges_from(F.edges())
    uf={v:v for v in S}
    def find(v):
        while uf[v]!=v: uf[v]=uf[uf[v]]; v=uf[v]
        return v
    for a,b in F.edges(): uf[find(a)]=find(b)
    cand=sorted(((dist(a,b),str(a),str(b),a,b) for a,b in S.edges() if a not in H and b not in H and not F.has_edge(a,b)))
    for _,_,_,a,b in cand:
        if find(a)!=find(b): uf[find(a)]=find(b); W.add_edge(a,b)
    comp={v:i for i,c in enumerate(nx.connected_components(S.subgraph(L))) for v in c}
    for x in sorted(H,key=str):
        seen=set()
        for v in sorted(S[x],key=str):
            if v in H or comp[v] not in seen:
                if v not in H: seen.add(comp[v])
                if find(x)!=find(v): uf[find(x)]=find(v); W.add_edge(x,v)
    assert nx.is_tree(W)
    return W
def score(S,H,T,which):
    W = build_W(S,H,T,None)[0] if which==0 else W_kruskal(S,H,T)
    return congestion(T,W)
def climb(S,H,T,which,iters,rng):
    best=score(S,H,T,which); E=list(S.edges())
    for it in range(iters):
        a,b=rng.choice(E)
        if T.has_edge(a,b): continue
        p=nx.shortest_path(T,a,b); i=rng.randrange(len(p)-1)
        T2=T.copy(); T2.remove_edge(p[i],p[i+1]); T2.add_edge(a,b)
        s=score(S,H,T2,which)
        if s>=best: T,best=T2,s
    return best
if __name__=='__main__':
    rng=random.Random(4)
    for U in (4,8,16,32):
        S,H=strip(U,4)
        res=[0,0]
        for which in (0,1):
            for t in range(9):
                for a,b in S.edges():
                    r=rng.random()
                    if t%3==1 and (a in H or b in H): r*=0.01
                    if t%3==2 and (a in H or b in H) and rng.random()<0.5: r*=0.01
                    S[a][b]['r']=r
                T=nx.minimum_spanning_tree(S,weight='r')
                res[which]=max(res[which],score(S,H,T,which))
            if U<=16:
                T=nx.minimum_spanning_tree(S,weight='r')
                res[which]=max(res[which],climb(S,H,T,which,150 if U<16 else 60,rng))
        print("U",U,"N",S.number_of_nodes(),"hubs",len(H),"comps of S-H",nx.number_connected_components(S.subgraph([v for v in S if v not in H])),
              "max congestion: build_W",res[0],"Kruskal",res[1],flush=True)
