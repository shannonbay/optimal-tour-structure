# brute-force tests of the event lemmas: Core, E (3-connected torso), F (strip block)
import networkx as nx, itertools, random, sys
from networkx.generators.atlas import graph_atlas_g
def conn(adj,m):
    if not m: return False
    s=m&-m; 
    while True:
        n=s
        for v in range(len(adj)):
            if s>>v&1: n|=adj[v]
        n&=m
        if n==s: return s==m
        s=n
def nb(adj,m):
    r=0
    for v in range(len(adj)):
        if m>>v&1:r|=adj[v]
    return r
def adjm(n,E):
    a=[0]*n
    for u,v in E:a[u]|=1<<v;a[v]|=1<<u
    return a
def csets(adj,n):
    return [m for m in range(1,1<<n) if conn(adj,m)]
def event(adj,n,a,b,c,d):
    """left terminals a,b; right c,d (may meet). Z or X event?"""
    C=csets(adj,n)
    for r1,r2 in ((c,d),(d,c)):
        H1=[m for m in C if m>>a&1 and m>>r1&1 and not m>>b&1 and not m>>r2&1]
        H2=[m for m in C if m>>b&1 and m>>r2&1 and not m>>a&1 and not m>>r1&1]
        for x in H1:
            for y in H2:
                if x&y: continue
                rest=(1<<n)-1&~x&~y; nx_,ny=nb(adj,x),nb(adj,y)
                while rest:
                    s=rest&-rest
                    while True:
                        t=(s|nb(adj,s))&rest
                        if t==s:break
                        s=t
                    if s&nx_ and s&ny: return 'Z'
                    rest&=~s
    if len({a,b,c,d})==4:
        S=[[m for m in C if [m>>v&1 for v in (a,b,c,d)]==[int(v==u) for v in (a,b,c,d)]] for u in (a,b,c,d)]
        for A1 in S[0]:
            na=nb(adj,A1)
            for B1 in S[1]:
                if A1&B1: continue
                n2=nb(adj,B1)
                for A2 in S[2]:
                    if A2&(A1|B1) or not A2&na or not A2&n2: continue
                    for B2 in S[3]:
                        if not B2&(A1|B1|A2) and B2&na and B2&n2: return 'X'
    return None
def paths(G,s,t): return list(nx.all_simple_paths(G,s,t)) if s!=t else [[s]]
def testE():
    k=0; cnt={}
    for G in graph_atlas_g():
        n=G.number_of_nodes()
        if n<4 or nx.node_connectivity(G)<3: continue
        for e,f in itertools.combinations(list(G.edges()),2):
            for ff in (f,):
                adj=adjm(n,[g for g in G.edges() if set(g) not in (set(e),set(f))])
                r=event(adj,n,e[0],e[1],f[0],f[1]); assert r,(n,list(G.edges()),e,f)
                cnt[r]=cnt.get(r,0)+1;k+=1
    print('E: pairs of edges of 3-connected graphs N<=7',k,cnt,flush=True)
def testF(N,seed):
    rnd=random.Random(seed); cnt={}; hyp=0
    while hyp<N:
        n=rnd.randint(5,8); p=rnd.uniform(.2,.5)
        # planted straight linkage with random sparse extras
        a,b,c,d=0,1,2,3
        o=list(range(4,n)); rnd.shuffle(o); i=rnd.randint(0,len(o)); P,Q=o[:i],o[i:]
        pa=[a]+P+[c]; pb=[b]+Q+[d]
        if rnd.random()<.4 and len(Q)>1: pb=[b]+Q[:-1]+[d]
        E={tuple(sorted(x)) for pp in (pa,pb) for x in zip(pp,pp[1:])}
        for x in itertools.combinations(range(n),2):
            if rnd.random()<p*.5: E.add(x)
        adj=adjm(n,E)
        if not conn(adj,(1<<n)-1): continue
        full=(1<<n)-1; Pa=sum(1<<v for v in pa); Pb=sum(1<<v for v in pb)
        found=False
        for A in range(1<<n):
            B=full&~A
            if not(A>>a&1 and B>>b&1): continue
            if not conn(adj,A) or not conn(adj,B): continue
            straight=A>>c&1 and B>>d&1 and (Pa&B or Pb&A)
            swap=B>>c&1 and A>>d&1
            if straight or swap: found=True;break
        if not found: continue
        hyp+=1; r=event(adj,n,a,b,c,d); assert r,(n,E,pa,pb,bin(A)); cnt[r]=cnt.get(r,0)+1
    print('F: strip blocks with hypothesis',hyp,cnt,flush=True)
testE(); testF(3000,1); testF(3000,2)
