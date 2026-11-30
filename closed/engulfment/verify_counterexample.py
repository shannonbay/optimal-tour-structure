# verify_counterexample_with_costs.py
import json
import itertools
import math
from pathlib import Path
import networkx as nx

def load_instance(path="instance.json"):
    with open(path, "r") as f:
        data = json.load(f)
    weights = {}
    for k, w in data["graph_weights"].items():
        a, b = k.strip("()").split(",")
        u = int(a.strip()); v = int(b.strip())
        weights[(u, v)] = w
        weights[(v, u)] = w
    return weights, data.get("result", {})

def build_graph(weights):
    nodes = sorted({u for u,_ in weights.keys()})
    G = nx.Graph()
    G.add_nodes_from(nodes)
    for (u, v), w in list(weights.items()):
        if u < v:
            G.add_edge(u, v, weight=w)
    return G

def all_hamiltonian_cycles(G):
    nodes = list(G.nodes())
    start = nodes[0]
    seen = set()
    cycles = []
    for perm in itertools.permutations(nodes[1:]):
        tour = [start] + list(perm) + [start]
        edges = tuple(sorted(tuple(sorted((tour[i], tour[i+1]))) for i in range(len(tour)-1)))
        key = tuple(sorted(edges))
        if key in seen:
            continue
        seen.add(key)
        cost = sum(G[u][v]['weight'] for u, v in edges)
        cycles.append((set(edges), cost, tour))
    cycles.sort(key=lambda x: x[1])
    return cycles

def enumerate_augmentations_for_cycle_exact(G, cycle_edges, k, best_weight=float('inf')):
    all_edges = [tuple(sorted(e)) for e in G.edges()]
    cycle_set = set(tuple(sorted(e)) for e in cycle_edges)
    remaining = [e for e in all_edges if e not in cycle_set]
    best_weight_found = best_weight
    best_edge_sets = []
    for r in range(len(remaining)+1):
        for subset in itertools.combinations(remaining, r):
            edges = cycle_set | set(subset)
            deg = {v:0 for v in G.nodes()}
            for u, v in edges:
                deg[u] += 1; deg[v] += 1
            if min(deg.values()) < k:
                continue
            weight = sum(G[u][v]['weight'] for u, v in edges)
            if weight < best_weight_found - 1e-12:
                best_weight_found = weight
                best_edge_sets = [set(edges)]
            elif abs(weight - best_weight_found) <= 1e-12:
                best_edge_sets.append(set(edges))
    return best_weight_found, best_edge_sets

def min_closed_walk_cost_in_subgraph(G, edge_set):
    """
    Minimum closed walk cost visiting every vertex at least once inside subgraph H.
    Uses all-pairs shortest paths in H and permutes visit orders (fix start).
    """
    H = nx.Graph()
    H.add_nodes_from(G.nodes())
    for u, v in edge_set:
        H.add_edge(u, v, weight=G[u][v]['weight'])
    if not nx.is_connected(H):
        return math.inf
    dist = dict(nx.all_pairs_dijkstra_path_length(H, weight='weight'))
    nodes = list(G.nodes())
    start = nodes[0]
    min_cost = math.inf
    for perm in itertools.permutations(nodes[1:]):
        order = [start] + list(perm)
        cost = 0
        feasible = True
        for i in range(len(order)):
            u = order[i]
            v = order[(i+1) % len(order)]
            try:
                d = dist[u][v]
            except KeyError:
                feasible = False
                break
            cost += d
            if cost >= min_cost:
                feasible = False
                break
        if feasible and cost < min_cost:
            min_cost = cost
    return min_cost

def min_hamiltonian_cycle_cost_in_subgraph(G, edge_set):
    """
    Minimum Hamiltonian cycle cost using only edges present in edge_set.
    Returns math.inf if no Hamiltonian cycle exists inside the subgraph.
    """
    nodes = list(G.nodes())
    start = nodes[0]
    edges_allowed = set(tuple(sorted(e)) for e in edge_set)
    min_cost = math.inf
    found = False
    for perm in itertools.permutations(nodes[1:]):
        tour = [start] + list(perm) + [start]
        edges = [tuple(sorted((tour[i], tour[i+1]))) for i in range(len(tour)-1)]
        if all(e in edges_allowed for e in edges):
            cost = sum(G[u][v]['weight'] for u, v in edges)
            if cost < min_cost:
                min_cost = cost
                found = True
    return min_cost if found else math.inf

def print_edges(edges):
    return ", ".join(sorted([f"{u}-{v}" for u,v in edges]))

def main():
    weights, result = load_instance(Path(__file__).resolve().parent / "instance.json")
    G = build_graph(weights)
    print(f"Nodes: {list(G.nodes())}\n")
    cycles = all_hamiltonian_cycles(G)
    min_cost = cycles[0][1]
    min_cycles = [c for c in cycles if c[1] == min_cost]
    print(f"Found {len(cycles)} unique Hamiltonian cycles. Minimum cycle cost = {min_cost}")
    for idx, (edges, cost, tour) in enumerate(min_cycles, 1):
        print(f"\nMinimum Hamiltonian cycle #{idx}: tour order = {tour}")
        print(f"Edges: {print_edges(edges)}")
        print(f"Cycle cost: {cost}")

    # exact G'_3 search
    k = 3
    global_best = float('inf')
    global_edge_sets = []
    for cycle_edges, cycle_cost, tour in cycles:
        best_weight, edge_sets = enumerate_augmentations_for_cycle_exact(G, cycle_edges, k, best_weight=global_best)
        if edge_sets:
            if best_weight < global_best - 1e-12:
                global_best = best_weight
                global_edge_sets = edge_sets.copy()
            elif abs(best_weight - global_best) <= 1e-12:
                for s in edge_sets:
                    if s not in global_edge_sets:
                        global_edge_sets.append(s)
    if global_best == float('inf'):
        print("\nNo feasible G'_3 found.")
        return

    print(f"\nExact G'_3 total subgraph weight = {global_best}")
    print(f"Number of distinct optimal G'_3 edge-sets found: {len(global_edge_sets)}")
    for i, s in enumerate(global_edge_sets, 1):
        print(f"\nG'_3 optimum #{i}:")
        print(f"Edges: {print_edges(s)}")
        # containment relative to first min cycle
        contains_first_min_cycle = min_cycles[0][0].issubset(s)
        print(f"Contains the first minimum Hamiltonian cycle? {contains_first_min_cycle}")
        # augmentation breakdown relative to the minimum Hamiltonian cycle
        base = min_cycles[0][0]
        added = s - base
        removed = base - s
        print(f"Edges added relative to min cycle: {print_edges(added) if added else 'None'}")
        print(f"Edges removed relative to min cycle: {print_edges(removed) if removed else 'None'}")
        cycle_cost = sum(G[u][v]['weight'] for u,v in base)
        augment_cost = sum(G[u][v]['weight'] for u,v in added)
        total = sum(G[u][v]['weight'] for u,v in s)
        print(f"Breakdown: cycle cost = {cycle_cost}, augmentation cost = {augment_cost}, total = {total}")

        # --- NEW: compute optimal closed-walk and Hamiltonian cycle costs inside this G'_3 ---
        closed_walk_cost = min_closed_walk_cost_in_subgraph(G, s)
        ham_cycle_cost = min_hamiltonian_cycle_cost_in_subgraph(G, s)
        if closed_walk_cost == math.inf:
            print("Min closed-walk cost inside G'_3: infeasible (subgraph disconnected)")
        else:
            print(f"Min closed-walk cost inside G'_3 (allows revisits): {closed_walk_cost}")
        if ham_cycle_cost == math.inf:
            print("Min Hamiltonian cycle cost inside G'_3: none (no Hamiltonian cycle using only subgraph edges)")
        else:
            print(f"Min Hamiltonian cycle cost inside G'_3 (strict tour): {ham_cycle_cost}")

    # final containment check
    print("\nFinal containment check between the unique min cycle and each G'_3 optimum:")
    for i, s in enumerate(global_edge_sets, 1):
        contains = min_cycles[0][0].issubset(s)
        print(f"G'_3 optimum #{i} contains min cycle: {contains}")

if __name__ == "__main__":
    main()
