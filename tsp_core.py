"""Graph generation and exact enumeration shared by the experiment scripts."""
import itertools
import math
import random
from itertools import combinations

import networkx as nx


def generate_complete_graph(n, weight_model="uniform", weight_range=(1,20), seed=None, cluster_params=None):
    """Generate a complete weighted graph with n nodes under different weight models."""
    if seed is not None:
        random.seed(seed)
    G = nx.complete_graph(n)
    if weight_model == "uniform":
        for u, v in G.edges():
            G[u][v]['weight'] = random.randint(*weight_range)
    elif weight_model == "metric_euclidean":
        # place points in unit square and use rounded Euclidean distances scaled to weight_range
        pts = {i: (random.random(), random.random()) for i in G.nodes()}
        scale = (weight_range[1] - weight_range[0])
        for u, v in G.edges():
            dx = pts[u][0] - pts[v][0]
            dy = pts[u][1] - pts[v][1]
            d = math.hypot(dx, dy)
            w = weight_range[0] + int(round(d * scale))
            G[u][v]['weight'] = max(weight_range[0], min(weight_range[1], w))
    elif weight_model == "clustered":
        # cluster_params: {'clusters':2, 'spread':0.1}
        clusters = cluster_params or {'clusters':2, 'spread':0.15}
        C = clusters['clusters']
        spread = clusters['spread']
        centers = [(random.random(), random.random()) for _ in range(C)]
        assign = {i: random.randrange(C) for i in G.nodes()}
        pts = {i: (min(1.0,max(0.0, centers[assign[i]][0] + random.gauss(0, spread))),
                   min(1.0,max(0.0, centers[assign[i]][1] + random.gauss(0, spread))))
               for i in G.nodes()}
        scale = (weight_range[1] - weight_range[0])
        for u, v in G.edges():
            dx = pts[u][0] - pts[v][0]
            dy = pts[u][1] - pts[v][1]
            d = math.hypot(dx, dy)
            w = weight_range[0] + int(round(d * scale))
            G[u][v]['weight'] = max(weight_range[0], min(weight_range[1], w))
    else:
        raise ValueError("Unknown weight_model")
    return G


def canonical_hamiltonian_cycles(G, sort=True):
    """All Hamiltonian cycles up to orientation, as (edge_set, cost, tour).

    Cheapest first, or in enumeration order if not `sort`.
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
    if sort:
        cycles.sort(key=lambda x: x[1])
    return cycles


def enumerate_augmentations_for_cycle_exact(G, cycle_edges, k, best_weight=float('inf'), max_enumerations=None):
    all_edges = [tuple(sorted(e)) for e in G.edges()]
    cycle_set = set(tuple(sorted(e)) for e in cycle_edges)
    remaining = [e for e in all_edges if e not in cycle_set]
    best_weight_found = best_weight
    best_edge_sets = []
    enumerations = 0
    # iterate subsets in increasing size
    for r in range(len(remaining)+1):
        for subset in combinations(remaining, r):
            enumerations += 1
            if max_enumerations is not None and enumerations > max_enumerations:
                return best_weight_found, best_edge_sets, enumerations, True
            edges = cycle_set | set(subset)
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


def find_all_exact_Gk(G, k, max_enumerations_per_cycle=None, sort_cycles=True):
    """All optimal G'_k. `sort_cycles` only affects the order in which optima are listed."""
    cycles = canonical_hamiltonian_cycles(G, sort=sort_cycles)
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
            u = order[i]; v = order[(i+1) % len(order)]
            try:
                d = dist[u][v]
            except KeyError:
                feasible = False; break
            cost += d
            if cost >= min_cost:
                feasible = False; break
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
                min_cost = cost; found = True
    return min_cost if found else math.inf
