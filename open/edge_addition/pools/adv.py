import random, networkx as nx, sys
from ffx import ffx, build_W2
from theoremG import check, congestion
from theoremG import fam
rng=random.Random(11)
def climb(S,H,z,iters,f):
    for a,b in S.edges(): S[a][b]['r']=rng.random()
    T=nx.minimum_spanning_tree(S,weight='r'); val=f(T)
    E=list(S.edges())
    for _ in range(iters):
        e=rng.choice(E)
        if T.has_edge(*e): continue
        T2=T.copy(); T2.add_edge(*e)
        cyc=nx.find_cycle(T2,source=e[0]); g=rng.choice([c for c in cyc if set(c)!=set(e)])
        T2.remove_edge(*g)
        v=f(T2)
        if v>=val: T,val=T2,v
    return val
which=sys.argv[1]
for m in (3,6,12):
    if which=="ffx": S,H=ffx(m,3)
    else: S,H=fam("two" if m==3 else "three", 2*m)
    z={x: next((v for v in S[x] if v not in H), next(v for v in S if v not in H)) for x in H}
    f1=lambda T: check(S,H,T,z)[0]
    f2=lambda T: congestion(T,build_W2(S,H,T,z))
    print(which,"m",m,"N",len(S),"adversarial: G-construction",max(climb(S,H,z,250,f1) for _ in range(2)),
          "Kruskal",max(climb(S,H,z,250,f2) for _ in range(2)),flush=True)
