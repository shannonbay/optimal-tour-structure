import networkx as nx
import itertools
import math
import random

def test_matching_exclusion(n, model="metric", seed=0):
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
        for u, v in G.edges(): 
            G[u][v]['weight'] = random.randint(1, 100)

    # 2. Find Optimal Tour (C_min)
    nodes = list(G.nodes())
    min_tour_cost = float('inf')
    best_tours = []
    # Exhaustive for small N
    for perm in itertools.permutations(nodes[1:]):
        tour = [0] + list(perm) + [0]
        edges = set(tuple(sorted((tour[i], tour[i+1]))) for i in range(n))
        w = sum(G[u][v]['weight'] for u, v in edges)
        if w < min_tour_cost - 1e-12:
            min_tour_cost = w
            best_tours = [edges]
        elif abs(w - min_tour_cost) <= 1e-12:
            best_tours.append(edges)

    # 3. Find Maximum Weight Perfect Matching (MWPM)
    # Note: We use max_weight_matching with maxcardinality=True
    mwpm_edges = nx.max_weight_matching(G, maxcardinality=True, weight='weight')
    # Normalize edges to sorted tuples for comparison
    mwpm_set = set(tuple(sorted(e)) for e in mwpm_edges)

    # 4. Check Intersection (Conjecture: Intersection should be empty)
    # We check if ANY optimal tour is disjoint from the MWPM
    existential_disjoint = False
    for tour in best_tours:
        if tour.isdisjoint(mwpm_set):
            existential_disjoint = True
            break
    
    return existential_disjoint, len(best_tours)

if __name__ == "__main__":
    # Run Batch
    Ns = [4, 6, 8]
    seeds = 50
    print(f"{'N':<4} | {'Model':<10} | {'Disjoint Rate':<15}")
    print("-" * 35)

    for n in Ns:
        for model in ["uniform", "metric"]:
            successes = 0
            for s in range(seeds):
                is_disjoint, count = test_matching_exclusion(n, model, s)
                if is_disjoint:
                    successes += 1

            print(f"{n:<4} | {model:<10} | {successes}/{seeds} ({successes/seeds:.1%})")
