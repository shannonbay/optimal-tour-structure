"""Theorem G construction: given S, heavy set H (S - H connected) and spanning tree T,
build W = (T - H) + R_x forests + R_0 + attachments inside the pool P, check W is a spanning tree
in P and measure its T-congestion (max number of W-edges whose T-path uses one T-edge)."""
import random, networkx as nx, sys
from collections import defaultdict
def srt(a,b): return tuple(sorted((a,b), key=str))
def pool(S, H, z):
    P = {srt(a,b) for a,b in S.edges() if a not in H and b not in H}
    P |= {srt(x, z[x]) for x in H}
    return P
def build_W(S, H, T, z):
    L = [v for v in S if v not in H]
    F = T.subgraph(L)
    comps = list(nx.connected_components(F))
    cid = {v:i for i,c in enumerate(comps) for v in c}
    att = defaultdict(set)  # component -> heavy T-neighbours
    for a,b in T.edges():
        if (a in H) != (b in H):
            v,x = (a,b) if b in H else (b,a)
            att[cid[v]].add(x)
    W = nx.Graph(); W.add_nodes_from(S); W.add_edges_from(F.edges())
    stats = {"maxdegQx":0, "cx":{}}
    # R_x
    for x in H:
        leaves = {i for i in range(len(comps)) if att[i] == {x}}
        Q = nx.Graph(); Q.add_nodes_from(leaves)
        rep = {}
        for a,b in S.edges():
            if a in H or b in H: continue
            i,j = cid[a],cid[b]
            if i!=j and i in leaves and j in leaves and not Q.has_edge(i,j):
                Q.add_edge(i,j); rep[i,j]=rep[j,i]=(a,b)
        if leaves:
            stats["maxdegQx"] = max(stats["maxdegQx"], max(d for _,d in Q.degree()))
        stats["cx"][x] = nx.number_connected_components(Q) if leaves else 0
        for i,j in nx.minimum_spanning_tree(Q).edges():
            W.add_edge(*rep[i,j])
    # R_0: connect pieces with light S-edges
    k0 = 0
    for a,b in S.edges():
        if a in H or b in H: continue
        if not nx.has_path(W.subgraph(L), a, b):
            W.add_edge(a,b); k0 += 1
    # attach heavy vertices and join components of S - H through them (fixed representatives)
    comp = {v:i for i,c in enumerate(nx.connected_components(S.subgraph(L))) for v in c}
    uf = {}
    def find(v):
        uf.setdefault(v, v)
        while uf[v] != v: uf[v] = uf[uf[v]]; v = uf[v]
        return v
    for a,b in W.edges(): uf[find(a)] = find(b)
    cand = []
    for x in sorted(H, key=str):
        seen = set()
        for v in sorted(S[x], key=str):
            if v in H: cand.append((x, v))
            elif comp[v] not in seen: seen.add(comp[v]); cand.append((x, v))
    stats["attach_pool"] = cand
    for a,b in cand:
        if find(a) != find(b): uf[find(a)] = find(b); W.add_edge(a,b)
    stats["R0"]=k0
    return W, stats
def congestion(T, W):
    idx = {frozenset(e):0 for e in T.edges()}
    for a,b in W.edges():
        p = nx.shortest_path(T, a, b)
        for u,v in zip(p,p[1:]): idx[frozenset((u,v))]+=1
    return max(idx.values())
def check(S, H, T, z):
    W, st = build_W(S, H, T, z)
    P = pool(S, H, z) | {srt(a,b) for a,b in st["attach_pool"]}
    assert nx.is_tree(W) and len(W)==len(S)
    assert all(srt(a,b) in P for a,b in W.edges())
    return congestion(T, W), st
# families
def chain_gadget(S, hub, us, gadget_cols, tag):
    for j,u in enumerate(us): S.add_edge(hub,u)
    for j in range(len(us)-1):
        prev=[us[j]]
        for c in range(gadget_cols):
            col=[(tag,j,c,0),(tag,j,c,1)]
            S.add_edges_from((p,q) for p in prev for q in col)
            prev=col
        S.add_edges_from((p,us[j+1]) for p in prev)
def fam(kind, d, cols=2):
    S=nx.Graph()
    if kind=="one":
        us=[('u',j) for j in range(d)]; chain_gadget(S,'x',us,cols,'g'); H={'x'}
    elif kind=="two":
        us=[('u',j) for j in range(d)]; vs=[('v',j) for j in range(d)]
        chain_gadget(S,'x',us,cols,'g'); chain_gadget(S,'y',vs,cols,'h')
        # join the chains at both ends through small crossed pieces
        S.add_edges_from([(us[0],vs[0]),(us[-1],vs[-1]),(us[0],vs[-1])])
        H={'x','y'}
    elif kind=="three":
        S=nx.Graph(); H=set()
        chains=[]
        for h in range(3):
            us=[('u',h,j) for j in range(d)]; chain_gadget(S,('x',h),us,cols,('g',h)); H.add(('x',h)); chains.append(us)
        for h in range(3):
            S.add_edge(chains[h][-1], chains[(h+1)%3][0])
    return S,H
if __name__=='__main__':
 rng=random.Random(3)
 for kind in ("one","two","three"):
     for d in (5,10,20,40):
         S,H=fam(kind,d)
         z={x: next(v for v in S[x] if v not in H) for x in H}
         worst=0; wst=None
         for trial in range(30):
             mode=trial%3
             for u,v in S.edges():
                 if mode==0: S[u][v]['r']=rng.random()
                 elif mode==1: S[u][v]['r']=rng.random()*(0.01 if (u in H or v in H) else 1)  # star-heavy trees
                 else: S[u][v]['r']=rng.random()*(0.01 if (u in H or v in H) and rng.random()<0.5 else 1)
             T=nx.minimum_spanning_tree(S,weight='r')
             c,st=check(S,H,T,z)
             if c>worst: worst,wst=c,st
         print(kind,"d",d,"N",len(S),"worst congestion",worst,"stats",wst,flush=True)
