import random, networkx as nx, sys
from phi import *
rng = random.Random(7)
def srt(a,b): return tuple(sorted((a,b), key=str))
def avoid_pairs(S, x):
    """pairs joined by an S-path of length <= 3 with no inner vertex x"""
    G=set()
    for a in S:
        for p in S[a]:
            G.add(srt(a,p))
            if p==x: continue
            for q in S[p]:
                if q!=a: G.add(srt(a,q))
                if q==x or q==a: continue
                for b in S[q]:
                    if b not in (a,p): G.add(srt(a,b))
    return G
def cube_of(P, nodes):
    H=nx.Graph(); H.add_nodes_from(nodes); H.add_edges_from(P)
    d=dict(nx.all_pairs_shortest_path_length(H,cutoff=3))
    return {srt(a,b) for a in H for b in d[a] if a!=b}
def fan_gadgets(d, cyclic=False, gadget="crossed"):
    S=nx.Graph(); x='x'
    for j in range(d): S.add_edge(x,('u',j))
    rng_=range(d) if cyclic else range(d-1)
    for j in rng_:
        u,v=('u',j),('u',(j+1)%d)
        if gadget=="crossed":
            a,b=('a',j),('b',j)
            S.add_edges_from([(u,a),(u,b),(a,v),(b,v),(a,b)])
        else:
            S.add_edge(u,v)
    return S
def report(name,S,G,starts=8,steps=40):
    v,T=worst_tree(S,G,rng,starts,steps)
    print(f"{name}: N={len(S)} |G|={len(G)} worst Phi_T found={v:.3f}", flush=True)
# Theorem F, direct G_x
for cyc in (False, True):
    S=fan_gadgets(4 if not cyc else 3, cyc)
    report(f"fan of crossed gadgets cyclic={cyc}, G_x", S, avoid_pairs(S,'x'))
    # pool: S - x edges plus one spoke
    P={srt(*e) for e in S.edges() if 'x' not in e} | {srt('x',('u',0))}
    report(f"   same, pool cube", S, cube_of(P, S.nodes()))
# two wheels, pool rims + one spoke each
S=nx.Graph()
for k in (0,1):
    for i in range(5):
        S.add_edge((k,i),(k,(i+1)%5)); S.add_edge((k,i),'v')
P={srt(*e) for e in S.edges() if 'v' not in e} | {srt('v',(0,0)), srt('v',(1,0))}
report("two wheels b=5, pool cube", S, cube_of(P,S.nodes()))
# windmill with chain pool
S=nx.Graph(); P=set()
for i in range(5):
    S.add_edges_from([('v',('a',i)),('v',('b',i)),(('a',i),('b',i))]); P.add(srt(('a',i),('b',i)))
    if i<4: P.add(srt(('b',i),('a',i+1)))
P.add(srt('v',('a',0)))
report("windmill 5 blades, chain pool cube", S, cube_of(P,S.nodes()))
