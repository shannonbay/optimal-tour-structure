import networkx as nx
import itertools
import math
import random

def get_similarity_stats(n, model="metric", seed=0):
    # 1. Generate Graph
    if model == "metric":
        random.seed(seed)
        pts = {i: (random.random(), random.random()) for i in range(n)}
        G = nx.complete_graph(n)
        for u, v in G.edges():
            G[u][v]['weight'] = math.hypot(pts[u][0]-pts[v][0], pts[u][1]-pts[v][1])
    else:
        G = nx.complete_graph(n)
        random.seed(seed)
        for u, v in G.edges(): G[u][v]['weight'] = random.randint(1, 50)

    # 2. Find Optimal Tour (C_min)
    nodes = list(G.nodes())
    min_tour = float('inf')
    best_tour_edges = set()
    for perm in itertools.permutations(nodes[1:]):
        tour = [0] + list(perm) + [0]
        edges = set(tuple(sorted((tour[i], tour[i+1]))) for i in range(n))
        w = sum(G[u][v]['weight'] for u, v in edges)
        if w < min_tour:
            min_tour = w
            best_tour_edges = edges

    # 3. Find Optimal 3-Factor (F3)
    # Using a slightly more efficient check for N=6
    min_f3 = float('inf')
    best_f3_edges = set()
    for subset in itertools.combinations(list(G.edges()), (n * 3) // 2):
        deg = {i: 0 for i in nodes}
        for u, v in subset:
            deg[u] += 1; deg[v] += 1
        if all(d == 3 for d in deg.values()):
            w = sum(G[u][v]['weight'] for u, v in subset)
            if w < min_f3:
                min_f3 = w
                best_f3_edges = set(tuple(sorted(e)) for e in subset)

    # 4. Calculate Overlap
    intersection = best_tour_edges.intersection(best_f3_edges)
    overlap_pct = len(intersection) / len(best_tour_edges)
    
    return overlap_pct

if __name__ == "__main__":
    # Test N=6 across 20 Metric seeds
    results = [get_similarity_stats(6, "metric", s) for s in range(20)]
    avg_overlap = sum(results) / len(results)
    print(f"Average Overlap (C_min vs F3) in Metric Space: {avg_overlap:.1%}")
    print(f"Perfect Containment count: {results.count(1.0)} out of 20")
