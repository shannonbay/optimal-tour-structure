"""One-round 2-sum lemma for pools: test of the construction and of the per-edge inequalities.
G0 with virtual edges e_i = x_i y_i; children G_i (2-connected, containing e_i), interiors disjoint.
W0 = T0, Wi = Ti (pools P0 = E(G0), Pi = E(Gi), k = 1).  Construction:
  U = W0 + for each i: (Wi - x_i - y_i) + DFS chain (T_i preorder from x_i) of Z_i = W_i-neighbours of x_i,y_i in I_i
      + anchor chains: children anchored at x_i, fixed proxy p_i, chain (v, p_i1), (p_i1, p_i2), ...
Claims: U connected, inside the pool; for a T-edge g with J(g) = #open children whose x_i,y_i are separated by
the fundamental cut of g:  load_U(g) <= 2k+4+J(k+4) (g in a child region), <= k+J(k+4) (g in G0).
Pool degree: v in G0: deg_P0(v)+1; v interior: <= 3*Delta_i + 1."""
import random, networkx as nx
from collections import defaultdict
def srt(a,b): return (a,b) if str(a)<str(b) else (b,a)
def xladder(L):  # crossed ladder with columns (v,j),(w,j), plus edge v0-w0 as virtual
    G=nx.Graph()
    for j in range(L-1):
        for a in ('v','w'):
            for b in ('v','w'): G.add_edge((a,j),(b,j+1))
    G.add_edge(('v',0),('w',0)); G.add_edge(('v',L-1),('w',L-1))
    return G,('v',0),('w',0)
def fan(L):
    G=nx.Graph(); nx.add_path(G,[('p',j) for j in range(L)]); G.add_edges_from(('c',('p',j)) for j in range(L))
    return G,'c',('p',0)
def wheel(L):
    G=nx.Graph()
    for j in range(L): G.add_edge('h',('r',j)); G.add_edge(('r',j),('r',(j+1)%L))
    return G,'h',('r',0)
def build(G0, kids, rng, pdel=0.5):
    """kids: list of (Gi, xl, yl, x, y). Returns S, data."""
    S=nx.Graph(); S.add_edges_from(G0.edges())
    data=[]
    deleted=set()
    for i,(Gi,xl,yl,x,y) in enumerate(kids):
        mp={u:(i,u) for u in Gi}; mp[xl]=x; mp[yl]=y
        I={mp[u] for u in Gi if u not in (xl,yl)}
        Gm=nx.relabel_nodes(Gi,mp)
        assert Gm.has_edge(x,y) and G0.has_edge(x,y)
        S.add_edges_from(e for e in Gm.edges() if set(e)!={x,y})
        data.append(dict(G=Gm,x=x,y=y,I=I))
        if rng.random()<pdel: deleted.add(frozenset((x,y)))
    for e in deleted:
        a,b=tuple(e)
        if S.has_edge(a,b): S.remove_edge(a,b)
    assert nx.is_connected(S)
    return S,data
def run(S,G0,data,T,check=True):
    V0=set(G0)
    tp={}
    closed=[]
    for d in data:
        p=nx.shortest_path(T,d['x'],d['y'])
        closed.append(len(p)>2 and all(u in d['I'] for u in p[1:-1]))
    T0=nx.Graph(); T0.add_nodes_from(V0)
    T0.add_edges_from((a,b) for a,b in T.edges() if a in V0 and b in V0)
    for d,c in zip(data,closed):
        if c: T0.add_edge(d['x'],d['y'])
    assert nx.is_tree(T0) and set(T0)==V0
    U=nx.Graph(); U.add_nodes_from(S); U.add_edges_from(T0.edges())   # W0 = T0
    P=set(srt(a,b) for a,b in G0.edges())
    anch=defaultdict(list)
    for i,(d,c) in enumerate(zip(data,closed)):
        x,y,I=d['x'],d['y'],d['I']
        R=I|{x,y}
        Ti=nx.Graph(); Ti.add_nodes_from(R)
        Ti.add_edges_from((a,b) for a,b in T.edges() if a in R and b in R and {a,b}!={x,y})
        if not c: Ti.add_edge(x,y)
        assert nx.is_tree(Ti), (c,)
        Wi=Ti
        U.add_edges_from((a,b) for a,b in Wi.edges() if a in I and b in I)
        pre={u:j for j,u in enumerate(nx.dfs_preorder_nodes(Ti,x))}
        Z=sorted({u for u in list(Wi[x])+list(Wi[y]) if u in I}, key=lambda u:pre[u])
        U.add_edges_from(zip(Z,Z[1:]))
        # pool part
        Gi=d['G']
        P|={srt(a,b) for a,b in Gi.edges() if a in I and b in I}
        N=sorted({u for u in list(Gi[x])+list(Gi[y]) if u in I}, key=str)
        P|={srt(N[a],N[b]) for a in range(len(N)) for b in range(a+1,len(N))}
        d['p']=min((u for u in Gi[x] if u in I), key=str)
        anch[x].append(i)
    for v,lst in anch.items():
        seq=[v]+[data[i]['p'] for i in lst]
        U.add_edges_from(zip(seq,seq[1:])); P|={srt(a,b) for a,b in zip(seq,seq[1:])}
    assert nx.is_connected(U)
    assert all(srt(a,b) in P for a,b in U.edges())
    W=nx.minimum_spanning_tree(U)
    # loads
    load=defaultdict(int)
    for a,b in U.edges():
        p=nx.shortest_path(T,a,b)
        for e in zip(p,p[1:]): load[frozenset(e)]+=1
    # J(g)
    region={}
    for i,d in enumerate(data):
        for u in d['I']: region[u]=i
    worst_ratio=0; maxJ=0; maxload=0
    for a,b in T.edges():
        g=frozenset((a,b))
        Tg=T.copy(); Tg.remove_edge(a,b); side=nx.node_connected_component(Tg,a)
        J=sum(1 for d,c in zip(data,closed) if not c and ((d['x'] in side)!=(d['y'] in side)))
        k=1
        inchild = (a in region) or (b in region)
        bound = 2*k+4+J*(k+4) if inchild else k+J*(k+4)
        assert load[g]<=bound, (load[g],bound,J,inchild)
        maxJ=max(maxJ,J); maxload=max(maxload,load[g])
    Pg=nx.Graph(); Pg.add_edges_from(P)
    for v in V0:
        assert Pg.degree(v)<=G0.degree(v)+1
    for d in data:
        Dl=max(dd for _,dd in d['G'].degree())
        for u in d['I']: assert Pg.degree(u)<=3*Dl+1
    Wl=defaultdict(int)
    for a,b in W.edges():
        p=nx.shortest_path(T,a,b)
        for e in zip(p,p[1:]): Wl[frozenset(e)]+=1
    return maxload, max(Wl.values()), maxJ, sum(closed)
def trees(S,rng,num,hubs):
    for t in range(num):
        for a,b in S.edges():
            r=rng.random()
            if t%3==1 and (a in hubs or b in hubs): r*=0.01
            if t%3==2 and (a in hubs or b in hubs) and rng.random()<0.5: r*=0.01
            S[a][b]['r']=r
        yield nx.minimum_spanning_tree(S,weight='r')
if __name__=='__main__':
    rng=random.Random(7)
    tot=0; res=defaultdict(lambda:[0,0,0])
    for inst in range(24):
        fam=inst%3
        if fam==0:   # G0 = wheel; crossed ladders on spokes, fans on rim edges
            n=rng.randint(4,14); G0,h,_=wheel(n); kids=[]
            for j in range(n):
                if rng.random()<0.8:
                    Gi,xl,yl=xladder(rng.randint(2,6)); kids.append((Gi,xl,yl,h,('r',j)))
                if rng.random()<0.6:
                    Gi,xl,yl=fan(rng.randint(3,12)); kids.append((Gi,xl,yl,('r',j),('r',(j+1)%n)))
            hubs={h}|{('r',j) for j in range(n)}
        elif fam==1: # G0 = crossed ladder with column edges; wheels on columns, fans on ladder edges
            L=rng.randint(3,10); G0=nx.Graph()
            for j in range(L-1):
                for a in 'vw':
                    for b in 'vw': G0.add_edge((a,j),(b,j+1))
            for j in range(L): G0.add_edge(('v',j),('w',j))
            kids=[]
            for j in range(L):
                for rep in range(rng.randint(0,2)):
                    Gi,xl,yl=wheel(rng.randint(3,15)); kids.append((Gi,xl,yl,('v',j),('w',j)))
            for a,b in list(G0.edges()):
                if rng.random()<0.3:
                    Gi,xl,yl=fan(rng.randint(3,8)); kids.append((Gi,xl,yl,a,b))
            hubs=set()
        else:        # G0 = fan with centre c; children on all fan edges (both kinds)
            n=rng.randint(4,20); G0,c,_=fan(n); kids=[]
            for a,b in list(G0.edges()):
                r=rng.random()
                if r<0.4: Gi,xl,yl=xladder(rng.randint(2,5)); kids.append((Gi,xl,yl,a,b))
                elif r<0.7: Gi,xl,yl=wheel(rng.randint(3,9)); kids.append((Gi,xl,yl,a,b))
            hubs={c}
        S,data=build(G0,kids,rng)
        for d in data:
            hubs|={u for u in d['I'] if d['G'].degree(u)>5}
        for T in trees(S,rng,6,hubs):
            mu,mw,J,nc=run(S,G0,data,T)
            r=res[fam]; r[0]=max(r[0],mu); r[1]=max(r[1],mw); r[2]=max(r[2],J); tot+=1
        print("inst",inst,"fam",fam,"N",S.number_of_nodes(),"children",len(data),flush=True)
    print("cases",tot)
    for fam,(mu,mw,J) in sorted(res.items()):
        print("family",fam,"max load of U",mu,"max load of W",mw,"max J",J)
