import networkx as nx, random, itertools
rnd=random.Random(7)
# --- Lemma K exit step
def testK(N):
    cfg=foot=0
    while cfg<N:
        # graph: path 0..p-1, W = one vertex w with few feet, M vertices, few chords
        p=rnd.randint(6,11); w=p; n=p+1; G=nx.path_graph(p)
        for v in [0,p-1]+rnd.sample(range(p),rnd.randint(1,3)): G.add_edge(w,v)
        for _ in range(rnd.randint(1,4)):
            m=n;n+=1; s=rnd.randint(0,p-3); L=rnd.randint(2,min(p-1-s,4))
            for v in {s,s+L,s+rnd.randint(1,L-1)}: G.add_edge(m,v)
        for _ in range(rnd.randint(1,7)):
            u=rnd.randint(0,p-3); G.add_edge(u,min(p-1,u+rnd.randint(2,5)))
        if nx.node_connectivity(G)<3: continue
        P=list(range(p)); comps=[c for c in nx.connected_components(G.subgraph(range(p,n)))]
        W=next(c for c in comps if w in c); feet=sorted(v for v in P if any(x in W for x in G[v]))
        att=[sorted({v for x in c for v in G[x] if v<p}) for c in comps if c!=W]
        br=att+[sorted(e) for e in G.edges() if max(e)<p and abs(e[0]-e[1])>1]
        for a in att:
            assert len(a)>=3
            if any(a[0]<f<a[-1] for f in feet): foot+=1; continue
            lo=max([f for f in feet if f<=a[0]],default=-1); hi=min([f for f in feet if f>=a[-1]],default=p)
            ok=any(any(lo<u<hi and min(u,v)<f<max(u,v) for u in b for v in b for f in feet) for b in br)
            assert ok,(G.edges(),a,feet); cfg+=1
    print('K exit step:',cfg,'gap components;',foot,'over a foot',flush=True)
# --- part I: trees of 2-sums
def pieces():
    W=[nx.complete_graph(4),nx.wheel_graph(5),nx.wheel_graph(6),nx.circular_ladder_graph(3),nx.complete_bipartite_graph(3,3)]
    T=nx.complete_graph(3); return W,T
def alt(seq,A): return sum((x in A)!=(y in A) for x,y in zip(seq,seq[1:]))
def build(k):
    W,T=pieces(); nodes=[]; cnt=[0]
    for i in range(k):
        H=T if rnd.random()<.6 else rnd.choice(W)
        vs=list(H.nodes()); E=list(H.edges())
        if i==0: par=None;m={}
        else:
            par=rnd.randrange(max(0,i-3),i) if rnd.random()<.6 else rnd.randrange(i)
            f=rnd.choice(nodes[par]['E']); e=rnd.choice(E)
            if rnd.random()<.5: f=f[::-1]
            m={e[0]:f[0],e[1]:f[1]}
        for v in vs:
            if v not in m: m[v]=cnt[0];cnt[0]+=1
        nodes.append(dict(V=[m[v] for v in vs],E=[(m[a],m[b]) for a,b in E],par=par,ad=None if par is None else f,tri=len(vs)==3,ch=[]))
        if par is not None: nodes[par]['ch'].append(i)
    virt={frozenset(x['ad']) for x in nodes if x['ad']}
    G=nx.Graph()
    for x in nodes:
        for e in x['E']:
            if frozenset(e) not in virt or rnd.random()<.4: G.add_edge(*e)
    return nodes,G
def sigma(nodes,i,x,y):
    N=nodes[i]; nodes[i]['lr']=(x,y); base=[v for v in N['V'] if v not in(x,y)]
    if not N['tri']: rnd.shuffle(base)   # any torso order is allowed
    after={v:[] for v in base}; before={v:[] for v in base}; start=[]
    pos={x:-1,y:len(base)}; pos.update({v:j for j,v in enumerate(base)})
    for c in N['ch']:
        u,v=sorted(nodes[c]['ad'],key=lambda z:pos[z])
        s=sigma(nodes,c,u,v)
        if {u,v}=={x,y}: start+=s
        elif u==x: before[v]+=s
        else: after[u]+=s
    out=start
    for v in base: out=out+before[v]+[v]+after[v]
    N['s']=out; return out
def testI(N):
    bonds=light=0; bigleaf=0
    while bonds<N:
        nodes,G=build(rnd.randint(2,12)); n=G.number_of_nodes()
        if n>15 or not nx.is_connected(G) or not nx.is_biconnected(G): continue
        e=rnd.choice(nodes[0]['E']); sigma(nodes,0,*e)
        for x in nodes:
            x['beyond']=set(x['s'])
        V=list(G.nodes())
        for _ in range(60):
            A={rnd.choice(V)}; k=rnd.randint(1,n-1)
            while len(A)<k:
                A.add(rnd.choice(list({z for a in A for z in G[a]}-A)))
            B=set(V)-A
            if not nx.is_connected(G.subgraph(B)): continue
            bonds+=1
            T=[i for i,x in enumerate(nodes) if set(x['V'])&A and set(x['V'])&B]
            assert T
            deg={i:0 for i in T}; tops=0
            for i in T:
                p=nodes[i]['par']
                if p in deg:
                    u,v=nodes[i]['ad']; assert (u in A)!=(v in A); deg[i]+=1;deg[p]+=1
                else: tops+=1
            assert tops==1
            # leaves -> K_{2,leaves}: branch sets
            lv=[i for i in T if deg[i]==1]
            if len(lv)>=3:
                Z=[]
                for i in lv:
                    j=i if nodes[i]['par'] in deg else next(c for c in nodes[i]['ch'] if c in deg)
                    a,b=nodes[j]['ad']
                    side=nodes[i]['beyond'] if j==i else set(V)-nodes[j]['beyond']-{a,b}
                    assert side
                    Z.append(set(next(iter(nx.connected_components(G.subgraph(side))))))
                U=set().union(*Z)
                assert sum(map(len,Z))==len(U)
                HA,HB=A-U,B-U
                for H in(HA,HB):
                    assert nx.is_connected(G.subgraph(H)) and all(any(y in H for z in X for y in G[z]) for X in Z)
                bigleaf=max(bigleaf,len(lv))
            for i in T:
                x=nodes[i]
                if not x['tri'] or deg[i]!=2 or x['par'] not in deg: continue
                c=[c for c in x['ch'] if c in deg][0]
                if set(nodes[c]['ad'])==set(x['ad']): continue
                l,r=x['lr']; l2,r2=nodes[c]['lr']
                assert alt([l]+x['s']+[r],A)==alt([l2]+nodes[c]['s']+[r2],A); light+=1
            for i in T:   # general node inequality
                x=nodes[i]; l,r=x['lr']; ch=[c for c in x['ch'] if c in deg]
                base=[l]+[v for v in x['s'] if v in x['V']]+[r]
                a=alt([l]+x['s']+[r],A)
                assert a<=alt(base,A)+sum(alt([nodes[c]['lr'][0]]+nodes[c]['s']+[nodes[c]['lr'][1]],A)+2 for c in ch)
    print('I: bonds',bonds,'light nodes',light,'max leaves',bigleaf)
testK(2000); testI(20000)
