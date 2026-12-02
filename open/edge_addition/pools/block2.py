"""Block Lemma' (D-independent): test.
Pool: in each non-root block B with parent cut vertex v_B, drop pairs of P_B at v_B, add all pairs among
N_{P_B}(v_B); at each cut vertex v with child blocks B_1..B_r (fixed order), pairs (v,p_B1),(p_Bi,p_B(i+1)).
W: per block, W_B - v_B plus a chain of the W_B-neighbours of v_B in DFS preorder of T cap B from v_B,
plus the cut-vertex chains. Claim: W spanning tree in pool, congestion <= k + 4, pool degree <= 2*Delta + 2.
Here P_B = E(B), W_B = T cap B (k = 1)."""
import random, sys, networkx as nx
from collections import defaultdict
def srt(a,b): return (a,b) if str(a)<str(b) else (b,a)
def setup(S, root):
    blocks=[frozenset(b) for b in nx.biconnected_components(S)]
    cut=set(nx.articulation_points(S))
    # block tree BFS from block containing root
    bt=nx.Graph()
    for i,b in enumerate(blocks):
        for v in b:
            if v in cut: bt.add_edge(('B',i),('C',v))
        bt.add_node(('B',i))
    r=next(i for i,b in enumerate(blocks) if root in b)
    par={}; order=[]
    for u,w in nx.bfs_edges(bt,('B',r)):
        if w[0]=='B': par[w[1]]=u[1]   # parent cut vertex
    children=defaultdict(list)
    for i,v in sorted(par.items()): children[v].append(i)
    proxy={i: min((u for u in blocks[i] if u!=par[i]), key=str) for i in par}
    return blocks, par, children, proxy
def pool(S, blocks, par, children, proxy):
    P=set()
    for i,b in enumerate(blocks):
        Bg=S.subgraph(b)
        v=par.get(i)
        for a,c in Bg.edges():
            if v is None or v not in (a,c): P.add(srt(a,c))
        if v is not None:
            nb=sorted(Bg[v], key=str)
            for x in range(len(nb)):
                for y in range(x+1,len(nb)): P.add(srt(nb[x],nb[y]))
    for v,ch in children.items():
        P.add(srt(v,proxy[ch[0]]))
        for x,y in zip(ch,ch[1:]): P.add(srt(proxy[x],proxy[y]))
    return P
def buildW(S,T,blocks,par,children,proxy):
    W=nx.Graph(); W.add_nodes_from(S)
    for i,b in enumerate(blocks):
        TB=T.subgraph(b)
        assert nx.is_tree(TB)
        v=par.get(i)
        if v is None: W.add_edges_from(TB.edges()); continue
        W.add_edges_from((a,c) for a,c in TB.edges() if v not in (a,c))
        pre=list(nx.dfs_preorder_nodes(TB,v)); pos={u:j for j,u in enumerate(pre)}
        z=sorted(TB[v], key=lambda u:pos[u])
        W.add_edges_from(zip(z,z[1:]))
    for v,ch in children.items():
        W.add_edge(v,proxy[ch[0]])
        W.add_edges_from((proxy[x],proxy[y]) for x,y in zip(ch,ch[1:]))
    return W
def cong(T,W):
    c=defaultdict(int)
    for a,b in W.edges():
        p=nx.shortest_path(T,a,b)
        for e in zip(p,p[1:]): c[frozenset(e)]+=1
    return max(c.values())
def wheel(S,hub,n,tag):
    rim=[(tag,j) for j in range(n)]
    for j in range(n): S.add_edge(hub,rim[j]); S.add_edge(rim[j],rim[(j+1)%n])
    return rim
def randgraph(rng, nb):
    S=nx.Graph(); S.add_node(0); verts=[0]; cnt=[0]
    for k in range(nb):
        v=rng.choice(verts) if rng.random()<0.5 else rng.choice(verts[:3])
        kind=rng.choice(['wheel','cycle','k4','fan','edge'])
        tag=('b',k)
        if kind=='wheel':
            n=rng.randint(3,25); rim=wheel(S,v,n,tag) if rng.random()<0.5 else None
            if rim is None:
                # v on the rim
                hub=(tag,'h'); rim=[v]+[(tag,j) for j in range(1,n)]
                for j in range(n): S.add_edge(hub,rim[j]); S.add_edge(rim[j],rim[(j+1)%n])
                rim=rim[1:]+[hub]
            verts+=rim
        elif kind=='cycle':
            n=rng.randint(3,10); c=[v]+[(tag,j) for j in range(1,n)]
            nx.add_cycle(S,c); verts+=c[1:]
        elif kind=='k4':
            c=[v]+[(tag,j) for j in range(1,4)]
            S.add_edges_from((c[a],c[b]) for a in range(4) for b in range(a+1,4)); verts+=c[1:]
        elif kind=='fan':
            n=rng.randint(2,20); p=[(tag,j) for j in range(n)]
            nx.add_path(S,p); S.add_edges_from((v,u) for u in p); verts+=p
        else:
            u=(tag,0); S.add_edge(v,u); verts.append(u)
    return S
def trees(S,rng,num):
    deg=dict(S.degree())
    for t in range(num):
        mode=t%3
        for a,b in S.edges():
            r=rng.random()
            if mode==1: r*=0.01 if max(deg[a],deg[b])>6 else 1     # stars at hubs
            elif mode==2: r*=0.01 if max(deg[a],deg[b])>6 and rng.random()<0.5 else 1
            S[a][b]['r']=r
        yield nx.minimum_spanning_tree(S,weight='r')
if __name__=='__main__':
    rng=random.Random(11)
    # reviewer's example: wheel with n rim vertices and pendant edge at the hub, rooted at the pendant
    for n in (5,10,20,40,80):
        S=nx.Graph(); rim=wheel(S,'h',n,'w'); S.add_edge('h','p')
        bl,par,ch,px=setup(S,'p'); P=pool(S,bl,par,ch,px)
        T=nx.star_graph(0); T=nx.Graph(); T.add_edges_from(('h',r) for r in rim); T.add_edge('h','p')
        W=buildW(S,T,bl,par,ch,px)
        assert nx.is_tree(W) and W.number_of_nodes()==S.number_of_nodes() and all(srt(a,b) in P for a,b in W.edges())
        D=max(d for _,d in S.degree())
        print("wheel+pendant n",n,"hub-star T congestion",cong(T,W),"| old construction gives",n, flush=True)
    worst=0; cases=0; degratio=0
    for g in range(150):
        S=randgraph(rng, rng.randint(3,25))
        root=0
        bl,par,ch,px=setup(S,root); P=pool(S,bl,par,ch,px)
        Pg=nx.Graph(); Pg.add_edges_from(P)
        Delta=max(d for _,d in S.degree())   # degree of the block pools P_B = E(B)
        dP=max(d for _,d in Pg.degree())
        assert dP<=2*Delta+2, (dP,Delta)
        degratio=max(degratio, dP/Delta)
        for T in trees(S,rng,6):
            W=buildW(S,T,bl,par,ch,px)
            assert nx.is_tree(W) and W.number_of_nodes()==S.number_of_nodes()
            assert all(srt(a,b) in P for a,b in W.edges())
            c=cong(T,W); worst=max(worst,c); cases+=1
            assert c<=5, c
    print("random block graphs:",cases,"(graph,tree) cases; max congestion",worst,"(bound k+4=5); max deg(P)/Delta",round(degratio,2))
