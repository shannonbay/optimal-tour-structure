# exact_augmentation_harness.py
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
    Canonicalize by fixing start node and ignoring orientation.
    Returns list of (edge_set, cost).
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
        cycles.append((set(edges), cost))
    return cycles

def enumerate_augmentations_for_cycle_exact(G, cycle_edges, k, best_weight=float('inf'), max_enumerations=None):
    """
    Exhaustively enumerate subsets of remaining edges to find all augmentations
    that produce min degree >= k and minimal total weight.
    Returns (best_weight, list_of_edge_sets).
    Prunes by current weight > best_weight. Optionally limits enumerations.
    """
    all_edges = [tuple(sorted(e)) for e in G.edges()]
    cycle_set = set(tuple(sorted(e)) for e in cycle_edges)
    remaining = [e for e in all_edges if e not in cycle_set]
    best_weight_found = best_weight
    best_edge_sets = []
    enumerations = 0

    # iterate subsets in increasing size for earlier pruning
    for r in range(len(remaining)+1):
        for subset in combinations(remaining, r):
            enumerations += 1
            if max_enumerations is not None and enumerations > max_enumerations:
                return best_weight_found, best_edge_sets, enumerations, True
            edges = cycle_set | set(subset)
            # quick lower bound: cycle cost + sum of smallest (k - deg(v)) positive deficits across vertices
            # compute degrees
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
    """
    For given G and k, find all exact minimum-degree-k graphs G'_k (edge sets).
    Returns (best_weight, list_of_edge_sets, stats).
    """
    cycles = canonical_hamiltonian_cycles(G)
    global_best = float('inf')
    global_edge_sets = []
    total_enumerations = 0
    aborted = False

    for idx, (cycle_edges, cycle_cost) in enumerate(cycles):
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
                # merge unique edge sets
                for s in edge_sets:
                    if s not in global_edge_sets:
                        global_edge_sets.append(s)
    stats = {'cycles_examined': len(cycles), 'total_enumerations': total_enumerations, 'aborted': aborted}
    if global_best == float('inf'):
        return None, [], stats
    return global_best, global_edge_sets, stats

def min_closed_walk_cost_in_subgraph(G, edge_set):
    """
    Compute minimum cost closed walk that visits every vertex at least once inside subgraph H.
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

def test_engulfment_all_optima(G, k, max_enumerations_per_cycle=None):
    """
    Compute all exact G'_{k-1} and G'_k (all optima), then test:
      - existential nesting: does there exist G'_{k-1} and G'_k with E(G'_{k-1}) subset E(G'_k)?
      - universal nesting: do all pairs satisfy nesting?
    Returns a dict with details.
    """
    w1, sets1, stats1 = find_all_exact_Gk(G, k-1, max_enumerations_per_cycle)
    w2, sets2, stats2 = find_all_exact_Gk(G, k,   max_enumerations_per_cycle)
    out = {'Gk-1_weight': w1, 'Gk_weight': w2, 'Gk-1_count': len(sets1), 'Gk_count': len(sets2),
           'stats_Gk-1': stats1, 'stats_Gk': stats2}
    if w1 is None or w2 is None:
        out['error'] = 'No feasible solution for one of the k values'
        return out
    # existential check
    exists_nested = False
    all_nested = True
    for s1 in sets1:
        nested_with_any = False
        for s2 in sets2:
            if s1.issubset(s2):
                nested_with_any = True
                break
        if nested_with_any:
            exists_nested = True
        else:
            all_nested = False
    out['existential_nesting'] = exists_nested
    out['universal_nesting'] = all_nested
    # also compute closed-walk costs for representative optima
    out['closed_walks_Gk-1'] = [min_closed_walk_cost_in_subgraph(G, s) for s in sets1]
    out['closed_walks_Gk']   = [min_closed_walk_cost_in_subgraph(G, s) for s in sets2]
    return out

if __name__ == "__main__":
    # Example run (keep N small: 6-8 recommended)
    N = 7
    seed = 42
    G = generate_complete_graph(N, weight_range=(1, 20), seed=seed)
    k = 3
    print(f"[start] N={N}, seed={seed}, testing k={k}")
    start = time.time()
    result = test_engulfment_all_optima(G, k, max_enumerations_per_cycle=5_000_000)
    elapsed = time.time() - start
    print(f"[done] elapsed {elapsed:.2f}s")
    for key, val in result.items():
        print(f"{key}: {val}")
