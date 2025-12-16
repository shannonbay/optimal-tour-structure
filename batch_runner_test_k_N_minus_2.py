#!/usr/bin/env python3
"""
batch_runner_test_k_N_minus_2.py

Batch runner that uses exhaustive enumeration to test the conjecture:
  "An optimal tour of G is contained in some (existential) / every (universal)
   optimal G'_k for k = N-2."

Outputs a CSV summary and per-instance JSON details.

Requirements:
  - Python 3.8+
  - networkx
"""

import csv
import json
import math
import time
import random
import itertools
from itertools import combinations
import networkx as nx
from pathlib import Path

# -------------------------
# Graph generation and enumeration utilities
# -------------------------

def generate_complete_graph(n, weight_model="uniform", weight_range=(1,20), seed=None, cluster_params=None):
    if seed is not None:
        random.seed(seed)
    G = nx.complete_graph(n)
    if weight_model == "uniform":
        for u, v in G.edges():
            G[u][v]['weight'] = random.randint(*weight_range)
    elif weight_model == "metric_euclidean":
        pts = {i: (random.random(), random.random()) for i in G.nodes()}
        scale = (weight_range[1] - weight_range[0])
        for u, v in G.edges():
            dx = pts[u][0] - pts[v][0]
            dy = pts[u][1] - pts[v][1]
            d = math.hypot(dx, dy)
            w = weight_range[0] + int(round(d * scale))
            G[u][v]['weight'] = max(weight_range[0], min(weight_range[1], w))
    elif weight_model == "clustered":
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

def canonical_hamiltonian_cycles(G):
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
                deg[u] += 1; deg[v] += 1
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

# -------------------------
# Conjecture test for k = N-2
# -------------------------

def test_conjecture_k_N_minus_2(G, max_enumerations_per_cycle=None):
    N = G.number_of_nodes()
    k = N - 2
    out = {'N': N, 'k': k}
    cycles = canonical_hamiltonian_cycles(G)
    if not cycles:
        out['error'] = 'No Hamiltonian cycles'
        return out
    min_cycle_cost = cycles[0][1]
    optimal_tours = [(edges, cost) for (edges, cost, tour) in cycles if abs(cost - min_cycle_cost) <= 1e-12]
    out['optimal_tour_cost'] = min_cycle_cost
    out['optimal_tour_count'] = len(optimal_tours)

    w_k, sets_k, stats_k = find_all_exact_Gk(G, k, max_enumerations_per_cycle)
    out['Gk_weight'] = w_k
    out['Gk_count'] = len(sets_k)
    out['stats_Gk'] = stats_k

    if w_k is None:
        out['error'] = 'No feasible G_k found'
        return out

    containment_matrix = []
    any_containment = False
    all_containment = True
    for t_edges, t_cost in optimal_tours:
        row = []
        for g_edges in sets_k:
            contains = t_edges.issubset(g_edges)
            row.append(contains)
            if contains:
                any_containment = True
        if not all(row):
            all_containment = False
        containment_matrix.append(row)

    out['existential_containment'] = any_containment
    out['universal_containment'] = all_containment
    out['containment_matrix'] = containment_matrix
    out['optimal_tours_edges'] = [sorted(list(e)) for e, _ in optimal_tours]
    out['Gk_edge_sets'] = [sorted(list(s)) for s in sets_k]
    out['Gk_closed_walk_costs'] = [min_closed_walk_cost_in_subgraph(G, s) for s in sets_k]
    out['Gk_hamiltonian_costs'] = [min_hamiltonian_cycle_cost_in_subgraph(G, s) for s in sets_k]
    out['optimal_tour_closed_walk_costs'] = [min_closed_walk_cost_in_subgraph(G, t_edges) for t_edges, _ in optimal_tours]
    return out

# -------------------------
# Batch runner orchestration (uses the new test)
# -------------------------

def run_batch(output_csv="batch_results_k_N_minus_2.csv",
              output_json_dir="batch_details_k_N_minus_2",
              Ns=(6,7,8),
              seeds=range(1,21),
              weight_models=("uniform","metric_euclidean","clustered"),
              max_enumerations_per_cycle=5_000_000,
              weight_range=(1,20),
              cluster_params=None):
    Path(output_json_dir).mkdir(parents=True, exist_ok=True)
    csv_fields = [
        "timestamp","seed","N","weight_model","k",
        "optimal_tour_cost","optimal_tour_count",
        "Gk_weight","Gk_count",
        "existential_containment","universal_containment",
        "cycles_examined_Gk","total_enumerations_Gk","aborted_Gk",
        "elapsed_seconds"
    ]
    with open(output_csv, "w", newline="") as csvfile:
        writer = csv.DictWriter(csvfile, fieldnames=csv_fields)
        writer.writeheader()
        for N in Ns:
            for seed in seeds:
                for model in weight_models:
                    G = generate_complete_graph(N, weight_model=model, weight_range=weight_range, seed=seed, cluster_params=cluster_params)
                    start = time.time()
                    result = test_conjecture_k_N_minus_2(G, max_enumerations_per_cycle=max_enumerations_per_cycle)
                    elapsed = time.time() - start
                    row = {
                        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S"),
                        "seed": seed,
                        "N": N,
                        "weight_model": model,
                        "k": result.get('k'),
                        "optimal_tour_cost": result.get('optimal_tour_cost'),
                        "optimal_tour_count": result.get('optimal_tour_count'),
                        "Gk_weight": result.get('Gk_weight'),
                        "Gk_count": result.get('Gk_count'),
                        "existential_containment": result.get('existential_containment'),
                        "universal_containment": result.get('universal_containment'),
                        "cycles_examined_Gk": result.get('stats_Gk',{}).get('cycles_examined'),
                        "total_enumerations_Gk": result.get('stats_Gk',{}).get('total_enumerations'),
                        "aborted_Gk": result.get('stats_Gk',{}).get('aborted'),
                        "elapsed_seconds": round(elapsed, 3)
                    }
                    writer.writerow(row)
                    csvfile.flush()
                    detail_name = f"detail_N{N}_seed{seed}_model{model}.json"
                    detail_path = Path(output_json_dir) / detail_name
                    with open(detail_path, "w") as jf:
                        json.dump({"graph_weights": {str(e): G[e[0]][e[1]]['weight'] for e in G.edges()},
                                   "result": result}, jf, indent=2)
                    print(f"[done] N={N} seed={seed} model={model} elapsed={elapsed:.2f}s "
                          f"existential={result.get('existential_containment')} universal={result.get('universal_containment')}")
    print(f"[batch complete] results written to {output_csv} and {output_json_dir}")

# -------------------------
# Run as script
# -------------------------

if __name__ == "__main__":
    run_batch(
        output_csv="batch_results_k_N_minus_2.csv",
        output_json_dir="batch_details_k_N_minus_2",
        Ns=(6,7),                       # start small; add 8 with caution
        seeds=range(1,11),              # 10 seeds per N/model
        weight_models=("uniform","metric_euclidean","clustered"),
        max_enumerations_per_cycle=5_000_000,
        weight_range=(1,20),
        cluster_params={'clusters':3,'spread':0.12}
    )
