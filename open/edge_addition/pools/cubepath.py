"""Lemma C test: for every tree T (n <= 10) and a != b, T^3 has a Hamiltonian a-b path
crossing every edge of the a-b path once and every other edge twice (optimal in every tree metric)."""
import networkx as nx, itertools, sys
def hk_path(n, D, adj, a, b):
    INF=10**9
    dp=[dict() for _ in range(1<<n)]
    dp[1<<a][a]=0
    for m in range(1<<n):
        for j,c in dp[m].items():
            for k in adj[j]:
                if not m>>k&1:
                    m2=m|1<<k; c2=c+D[j][k]
                    if c2<dp[m2].get(k,INF): dp[m2][k]=c2
    return dp[(1<<n)-1].get(b,INF)
cases=bad=0
for n in range(3, int(sys.argv[1])+1):
    for T in nx.nonisomorphic_trees(n):
        D=dict(nx.all_pairs_shortest_path_length(T))
        Dm=[[D[i][j] for j in range(n)] for i in range(n)]
        adj=[[j for j in range(n) if j!=i and Dm[i][j]<=3] for i in range(n)]
        for a in range(n):
            for b in range(a+1,n):
                cases+=1
                if hk_path(n,Dm,adj,a,b)!=2*(n-1)-Dm[a][b]:
                    bad+=1
                    if bad<5: print("fail",n,list(T.edges()),a,b)
print("cases",cases,"failures",bad)
