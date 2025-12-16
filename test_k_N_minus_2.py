# test_k_N_minus_2.py
import itertools
import random
import math
import time
import networkx as nx
from itertools import combinations

def generate_complete_graph(n, weight_range=(1, 20), seed=None):
    if seed is not None:
        random.seed(seed)
    G = nx.complete_graph(n)
    for u, v in G.edges():
        G[u][v]['weight'] = random.randint(*weight_range)
    return G

def canonical_hamiltonian_cycles(G):
    """
    Enumerate Hamiltonian cycles as sets of unordered edges.
    Returns list of (edge_set, cost, tour_order).
    """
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

def enumerate_augmentations_for_cycle_exact(G, cycle_edges, k, best_weight=float('inf'), max_enumerations=None):
    """
    Exhaustively enumerate subsets of remaining edges to find all augmentations
    that produce min degree >= k and minimal total weight.
    Returns (best_weight, list_of_edge_sets, enumerations, aborted_flag).
    """
    all_edges = [tuple(sorted(e)) for e in G.edges()]
    cycle_set = set(tuple(sorted(e)) for e in cycle_edges)
    remaining = [e for e in all_edges if e not in cycle_set]
    best_weight_found = best_weight
    best_edge_sets = []
    enumerations = 0

    for r in range(len(remaining)+1):
        for subset in combinations(remaining, r):
            enumerations += 1
            if max_enumerations is not None and enumerations > max_enumerations:
                return best_weight_found, best_edge_sets, enumerations, True
            edges = cycle_set | set(subset)
            deg = {v:0 for v in G.nodes()}
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            if min(deg.values()) < k:
                continue
            weight = sum(G[u][v]['weight'] for u, v in edges)
            if weight < best_weight_found - 1e-12:
                best_weight_found = weight
                best_edge_sets = [set(edges)]
            elif abs(weight - best_weight_found) <= 1e-12:
                best_edge_sets.append(set(edges))
    return best_weight_found, best_edge_sets, enumerations, False

def find_all_exact_Gk(G, k, max_enumerations_per_cycle=None):
    cycles = canonical_hamiltonian_cycles(G)
    global_best = float('inf')
    global_edge_sets = []
    total_enumerations = 0
    aborted = False
    for idx, (cycle_edges, cycle_cost, tour) in enumerate(cycles):
        best_weight, edge_sets, enumerations, aborted_cycle = enumerate_augmentations_for_cycle_exact(
            G, cycle_edges, k, best_weight=global_best, max_enumerations=max_enumerations_per_cycle
        )
        total_enumerations += enumerations
        if aborted_cycle:
            aborted = True
            break
        if edge_sets:
            if best_weight < global_best - 1e-12:
                global_best = best_weight
                global_edge_sets = edge_sets.copy()
            elif abs(best_weight - global_best) <= 1e-12:
                for s in edge_sets:
                    if s not in global_edge_sets:
                        global_edge_sets.append(s)
    stats = {'cycles_examined': len(cycles), 'total_enumerations': total_enumerations, 'aborted': aborted}
    if global_best == float('inf'):
        return None, [], stats
    return global_best, global_edge_sets, stats

def min_closed_walk_cost_in_subgraph(G, edge_set):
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

def test_conjecture_k_N_minus_2(G, max_enumerations_per_cycle=None):
    N = G.number_of_nodes()
    k = N - 2
    out = {'N': N, 'k': k}
    # enumerate all optimal Hamiltonian cycles of G (all optimal tours)
    cycles = canonical_hamiltonian_cycles(G)
    if not cycles:
        out['error'] = 'No Hamiltonian cycles'
        return out
    min_cycle_cost = cycles[0][1]
    optimal_tours = [(edges, cost) for (edges, cost, tour) in cycles if abs(cost - min_cycle_cost) <= 1e-12]
    out['optimal_tour_cost'] = min_cycle_cost
    out['optimal_tour_count'] = len(optimal_tours)

    # enumerate all optimal G'_{k} (k = N-2)
    w_k, sets_k, stats_k = find_all_exact_Gk(G, k, max_enumerations_per_cycle)
    out['Gk_weight'] = w_k
    out['Gk_count'] = len(sets_k)
    out['stats_Gk'] = stats_k

    if w_k is None:
        out['error'] = 'No feasible G_k found'
        return out

    # containment checks: for each optimal tour, check against each optimal G_k
    containment_matrix = []
    any_containment = False
    all_containment = True
    for t_idx, (t_edges, t_cost) in enumerate(optimal_tours, 1):
        row = []
        for g_idx, g_edges in enumerate(sets_k, 1):
            contains = t_edges.issubset(g_edges)
            row.append(contains)
            if contains:
                any_containment = True
        # if this tour is not contained in every G_k, then universal fails for this tour
        if not all(row):
            all_containment = False
        containment_matrix.append(row)

    out['existential_containment'] = any_containment
    out['universal_containment'] = all_containment
    out['containment_matrix'] = containment_matrix

    # compute closed-walk and strict Hamiltonian costs inside each G_k optimum
    out['Gk_closed_walk_costs'] = [min_closed_walk_cost_in_subgraph(G, s) for s in sets_k]
    out['Gk_hamiltonian_costs'] = [min_hamiltonian_cycle_cost_in_subgraph(G, s) for s in sets_k]

    # also compute closed-walk cost of the optimal tour(s) (should equal min_cycle_cost)
    out['optimal_tour_closed_walk_costs'] = [min_closed_walk_cost_in_subgraph(G, t_edges) for t_edges, _ in optimal_tours]

    # include representative edge lists for human inspection
    out['optimal_tours_edges'] = [sorted(list(e)) for e, _ in optimal_tours]
    out['Gk_edge_sets'] = [sorted(list(s)) for s in sets_k]

    return out

if __name__ == "__main__":
    # small example run; adjust N, seed, and max_enumerations_per_cycle as needed
    N = 7
    seed = 42
    G = generate_complete_graph(N, weight_range=(1, 20), seed=seed)
    print(f"[start] N={N}, seed={seed}, testing conjecture for k=N-2")
    start = time.time()
    result = test_conjecture_k_N_minus_2(G, max_enumerations_per_cycle=5_000_000)
    elapsed = time.time() - start
    print(f"[done] elapsed {elapsed:.2f}s\n")
    # pretty print key diagnostics
    for key in ('N','k','optimal_tour_cost','optimal_tour_count','Gk_weight','Gk_count',
                'existential_containment','universal_containment'):
        print(f"{key}: {result.get(key)}")
    print("\nContainment matrix (rows = optimal tours, cols = optimal G_k):")
    for row in result.get('containment_matrix', []):
        print(row)
    print("\nOptimal tour edge-sets (representative):")
    for i, edges in enumerate(result.get('optimal_tours_edges', []), 1):
        print(f"Tour #{i}: {edges}")
    print("\nG_k optimal edge-sets (representative):")
    for j, edges in enumerate(result.get('Gk_edge_sets', []), 1):
        print(f"G_k #{j}: {edges}")
    print("\nG_k closed-walk costs:", result.get('Gk_closed_walk_costs'))
    print("G_k Hamiltonian costs inside subgraphs:", result.get('Gk_hamiltonian_costs'))
    print("Optimal tour closed-walk costs:", result.get('optimal_tour_closed_walk_costs'))
