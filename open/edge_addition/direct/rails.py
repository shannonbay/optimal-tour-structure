# Part III skeleton: greedy blocks, q-separators, pieces, rails; restriction of good partitions.
import networkx as nx, random
rnd=random.Random(3)
def flow(G,S,T):
    """(number of disjoint paths, a minimum separator) between vertex sets"""
    D=nx.DiGraph(); D.add_node('s');D.add_node('t')
    for v in G: D.add_edge((v,0),(v,1),capacity=1)
    for u,v in G.edges(): D.add_edge((u,1),(v,0)); D.add_edge((v,1),(u,0))
    for v in S: D.add_edge('s',(v,0))
    for v in T: D.add_edge((v,1),'t')
    f,fl=nx.maximum_flow(D,'s','t'); _,(R,_)=nx.minimum_cut(D,'s','t')
    return f,{v for v in G if (v,0) in R and (v,1) not in R},fl
tests=pieces=0
while tests<400:
    p=rnd.randint(2,5); N=rnd.randint(4,14); bags=[]; cur=list(range(rnd.randint(1,p))); c=len(cur); G=nx.Graph(); G.add_nodes_from(cur)
    for _ in range(N):
        bags.append(list(cur))
        for a in cur:
            for b in cur:
                if a<b and rnd.random()<.5: G.add_edge(a,b)
        keep=rnd.sample(cur,rnd.randint(1,len(cur))) if rnd.random()<.8 else list(cur)
        new=list(range(c,c+rnd.randint(0 if len(keep)>1 else 1,max(1,p-len(keep))))) if len(keep)<p else []
        c+=len(new); G.add_nodes_from(new); cur=keep+new
    bags.append(list(cur))
    for a in cur:
        for b in cur:
            if a<b and rnd.random()<.6: G.add_edge(a,b)
    B=[set(b) for b in bags]; S=[B[0]&B[1]]+[B[i]&B[i+1] for i in range(1,len(B)-1)]
    S=[B[i]&B[i+1] for i in range(len(B)-1)]   # S[i] between bag i and i+1
    n=len(S)-1
    if n<2: continue
    sub=lambda i,j: G.subgraph(set().union(*B[i+1:j+1])|S[i] if j>i else S[i])
    lam=lambda i,j: len(S[i]) if i==j else flow(sub(i,j),S[i],S[j])[0]
    H=sub(0,n); q,_,fl=flow(H,S[0],S[n])
    if q==0: continue
    idx=[0]
    while True:
        j=next((j for j in range(idx[-1]+1,n+1) if lam(idx[-1],j)<=q),None)
        if j is None: break
        if j-1>idx[-1]: assert lam(idx[-1],j-1)>=q+1
        idx.append(j)
    if n>idx[-1]: assert lam(idx[-1],n)>=q+1
    assert len(idx)>1
    cs,Ls=[],[]
    for a,b in zip(idx,idx[1:]):
        f,X,_=flow(sub(a,b),S[a],S[b]); assert f==q==len(X)
        K=sub(a,b).subgraph(set(sub(a,b))-X); L=set(sub(0,a) if a else S[0])-X
        for comp in nx.connected_components(K):
            if comp&S[a]: L|=comp
        cs.append(X);Ls.append(L)
    V=set(H)
    # rails
    nxt={}
    for u in fl:
        for v,x in fl[u].items():
            if x and isinstance(u,tuple) and isinstance(v,tuple) and u[0]!=v[0]: nxt[u[0]]=v[0]
    rails=[]
    for v in S[0]:
        if fl['s'].get((v,0)):
            P=[v]
            while not fl[(P[-1],1)].get('t'): P.append(nxt[P[-1]])
            rails.append(P)
    assert len(rails)==q
    for X,L in zip(cs,Ls):
        R=V-X-L
        assert not any(G.has_edge(u,v) for u in L for v in R) and S[0]<=L|X and S[n]<=R|X
        for P in rails: assert len(set(P)&X)==1
    for j in range(len(cs)-1):
        W=cs[j]|cs[j+1]|((V-cs[j]-Ls[j])&Ls[j+1]); pieces+=1
        assert Ls[j]<=Ls[j+1] and cs[j]<=Ls[j+1]|cs[j+1]
        assert W<=set(sub(idx[j],idx[j+1]))|set(sub(idx[j+1],idx[j+2]))
        for P in rails:
            a=[i for i,v in enumerate(P) if v in cs[j]][0];b=[i for i,v in enumerate(P) if v in cs[j+1]][0]
            assert a<=b and set(P[a:b+1])<=W and not (set(P)-set(P[a:b+1]))&W
    # restriction of good partitions
    for _ in range(10):
        A={v for v in V if rnd.random()<.6}
        def miss(U,bd): return sum(1 for X in (A,V-A) for comp in nx.connected_components(G.subgraph(X&U)) if not comp&bd)
        i=rnd.randint(0,n-1); j=rnd.randint(i+1,n)
        assert miss(set(sub(i,j)),S[i]|S[j])<=miss(V,S[0]|S[n])
    tests+=1
print('III skeleton: stretches',tests,'pieces',pieces)
