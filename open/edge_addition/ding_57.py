"""Examples for DING_57.md, 1.2: replacing a strip by the 8-cycle J (A) loses internal 3-connectedness, (B) lengthens
a fan from 7 to 8. Written apart from the script of that audit."""
import networkx as nx
def int3(G):
    """obtained from a simple 3-connected graph by subdividing each edge at most once"""
    H=nx.Graph(G); two=[v for v in H if H.degree(v)==2]
    if min(d for _,d in H.degree())<2: return False
    for v in two:
        a,b=H[v]
        if H.degree(a)==2 or H.degree(b)==2 or H.has_edge(a,b): return False
        H.remove_node(v); H.add_edge(a,b)
    return len(H)>=4 and nx.node_connectivity(H)>=3
def strip(L):                       # P,Q paths; crossing end cells, no edge p0q0; rungs between
    E=[(('p',i),('p',i+1)) for i in range(L)]+[(('q',i),('q',i+1)) for i in range(L)]
    E+=[(('p',0),('q',1)),(('q',0),('p',1))]+[(('p',i),('q',i)) for i in range(2,L+1)]
    return E
J=[(('p',0),('p',1)),(('p',1),('p',2)),(('p',2),('p',99)),(('q',0),('q',1)),(('q',1),('q',2)),(('q',2),('q',99)),
   (('p',0),('q',0)),(('p',1),('q',1)),(('p',2),('q',2)),(('p',99),('q',99))]
def ends(E,L):
    f=lambda v:(v[0],99) if v[1]==L else v
    return [(f(u),f(v)) for u,v in E]
a,b,c,d=('p',0),('q',0),('p',99),('q',99)
def fanlen(G,x,interior_free=()):
    """longest path in N(x)-neighbourhood chain: rim path with inner vertices of degree <=3 whose nbrs are rim/x"""
    best=0
    def ext(path):
        nonlocal best
        chords=sum(1 for v in path[1:-1] if G.has_edge(x,v))
        if G.has_edge(x,path[0]) and G.has_edge(x,path[-1]): best=max(best,chords)
        last=path[-1]
        if len(path)==1 or set(G[last])<= {x,path[-2]}|set(G[last])-{x,path[-2]} and len(set(G[last])-{x,path[-2]})==1:
            for w in G[last]:
                if w!=x and w not in path: ext(path+[w])
    for s in G: 
        if s!=x: ext([s])
    return best
K=[('k',i) for i in range(5)]
blob=[(u,v) for i,u in enumerate(K) for v in K[:i]]
for L in (9,15,40):
    out=blob+[(a,K[0]),(a,K[1]),(b,K[1]),(b,K[2]),(c,K[3]),(d,K[4]),('w',a),('w',b)]
    G=nx.Graph(ends(strip(L),L)+out); G1=nx.Graph(J+out)
    print("A",L,"G int3",int3(G),"| G' int3",int3(G1))
    R=[('r',i) for i in range(1,10)]
    for n in (7,):
        out=blob+[(R[i],R[i+1]) for i in range(8)]+[(a,r) for r in R]+[(R[0],K[0]),(a,K[1]),(R[-1],b),(b,K[2]),(c,K[3]),(d,K[4])]
        G=nx.Graph(ends(strip(L),L)+out); G1=nx.Graph(J+out)
        print("B",L,"G int3",int3(G),"| G' int3",int3(G1),"fan at a:",fanlen(G,a),"->",fanlen(G1,a), "elsewhere max",max(fanlen(G,x) for x in G if x!=a))
