import itertools
import random
import networkx as nx

def generate_complete_graph(n, weight_range=(1, 10), seed=None):
    """Generate a complete weighted graph with n nodes."""
    if seed is not None:
        random.seed(seed)
    G = nx.complete_graph(n)
    for u, v in G.edges():
        G[u][v]['weight'] = random.randint(*weight_range)
    return G

def hamiltonian_cycles(G):
    """Enumerate all Hamiltonian cycles in G (brute force)."""
    nodes = list(G.nodes())
    start = nodes[0]
    cycles = []
    for perm in itertools.permutations(nodes[1:]):
        cycle = [start] + list(perm) + [start]
        cost = sum(G[cycle[i]][cycle[i+1]]['weight'] for i in range(len(cycle)-1))
        cycles.append((cycle, cost))
    return cycles

def min_degree_k_graph(G, k):
    """
    Compute the minimum-degree-k graph:
    - Find cheapest Hamiltonian cycle
    - Add edges until min degree >= k
    """
    cycles = hamiltonian_cycles(G)
    best_cycle, best_cost = min(cycles, key=lambda x: x[1])
    H = nx.Graph()
    H.add_nodes_from(G.nodes())
    # add cycle edges
    for i in range(len(best_cycle)-1):
        u, v = best_cycle[i], best_cycle[i+1]
        H.add_edge(u, v, weight=G[u][v]['weight'])
    # augment until min degree >= k
    while min(dict(H.degree()).values()) < k:
        # add cheapest missing edge
        missing_edges = [(u, v, G[u][v]['weight']) for u, v in G.edges() if not H.has_edge(u, v)]
        u, v, w = min(missing_edges, key=lambda x: x[2])
        H.add_edge(u, v, weight=w)
    return H

def test_engulfment(G, k):
    """Check if E(G'_{k-1}) ⊆ E(G'_k)."""
    Gk_1 = min_degree_k_graph(G, k-1)
    Gk   = min_degree_k_graph(G, k)
    edges_k_1 = set(Gk_1.edges())
    edges_k   = set(Gk.edges())
    return edges_k_1.issubset(edges_k)

# Example run
if __name__ == "__main__":
    N = 11
    G = generate_complete_graph(N, weight_range=(1, 20), seed=42)
    for k in range(3, 11):  # test k=3,4
        result = test_engulfment(G, k)
        print(f"Engulfment holds for k={k}? {result}")
