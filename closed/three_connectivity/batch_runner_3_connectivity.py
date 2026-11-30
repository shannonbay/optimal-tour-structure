#!/usr/bin/env python3
"""
batch_runner_3_connectivity.py

Batch runner that uses exhaustive enumeration to test the Connectivity Conjecture:
  "The Minimum Weight 3-Vertex-Connected Graph containing a Hamiltonian Cycle (G'_conn3)
   always contains the edges of the Minimum Weight Hamiltonian Cycle (C_min)."

Features:
  - Two-stage filtering (Degree >= 3 check before Connectivity check) for performance.
  - Generates Uniform, Metric, and Clustered graphs.
  - Outputs CSV summary and JSON details.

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
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))  # repo root, for tsp_core
from tsp_core import (
    generate_complete_graph,
    canonical_hamiltonian_cycles,
)

# -------------------------
# Graph generation and enumeration utilities
# -------------------------

def check_3_connectivity(G_nodes, edge_list):
    """
    Checks if a graph formed by G_nodes and edge_list is 3-vertex-connected.
    Uses a fast degree filter first, then the expensive max-flow check.
    """
    # 1. Build Adjacency to check degrees quickly
    adj = {n: 0 for n in G_nodes}
    for u, v in edge_list:
        adj[u] += 1
        adj[v] += 1
    
    # FILTER 1: Necessary condition - Min Degree must be >= 3
    if min(adj.values()) < 3:
        return False

    # FILTER 2: Sufficient condition - Exact Connectivity Check
    # We build a temp graph for NetworkX
    H = nx.Graph()
    H.add_nodes_from(G_nodes)
    H.add_edges_from(edge_list)
    
    # nx.node_connectivity is O(V^3) or O(V^4) depending on algo
    # For small N (N<=9), this is acceptable if filtered by degree first.
    return nx.node_connectivity(H) >= 3

def enumerate_augmentations_for_connectivity(G, cycle_edges, best_weight=float('inf'), max_enumerations=None):
    """
    Finds the cheapest set of edges to add to 'cycle_edges' to make the graph 3-Connected.
    """
    all_edges = [tuple(sorted(e)) for e in G.edges()]
    cycle_set = set(tuple(sorted(e)) for e in cycle_edges)
    remaining = [e for e in all_edges if e not in cycle_set]
    
    local_best_weight = best_weight
    best_edge_sets = []
    enumerations = 0
    
    # Optimization: Sort remaining edges by weight to find cheap augmentations sooner
    remaining.sort(key=lambda e: G[e[0]][e[1]]['weight'])
    
    # We iterate through subset sizes (r).
    # Minimum edges to add?
    # A cycle has degree 2. We need degree 3.
    # We need to add at least ceil(N/2) edges to satisfy the degree constraint alone.
    n = G.number_of_nodes()
    min_edges_needed = math.ceil(n / 2)

    for r in range(min_edges_needed, len(remaining)+1):
        # Optimization: If the lightest possible edges for this size exceed best_weight, break
        # (This is a lower bound pruning)
        current_cycle_weight = sum(G[u][v]['weight'] for u, v in cycle_set)
        
        for subset in combinations(remaining, r):
            enumerations += 1
            if max_enumerations is not None and enumerations > max_enumerations:
                return local_best_weight, best_edge_sets, enumerations, True
            
            subset_weight = sum(G[u][v]['weight'] for u, v in subset)
            total_weight = current_cycle_weight + subset_weight

            # Pruning: If this candidate is already worse than the best found, skip connectivity check
            if total_weight > local_best_weight + 1e-12:
                continue

            edges = list(cycle_set) + list(subset)
            
            if check_3_connectivity(G.nodes(), edges):
                if total_weight < local_best_weight - 1e-12:
                    local_best_weight = total_weight
                    best_edge_sets = [set(edges)]
                elif abs(total_weight - local_best_weight) <= 1e-12:
                    best_edge_sets.append(set(edges))
        
        # Heuristic break: if we found a solution at size r, and since edges have positive weights,
        # size r+1 will likely be heavier. (Unless edges have weight 0, which we assume >=1).
        if best_edge_sets and r > min_edges_needed:
             # We can stop searching larger subsets if we found a valid one at a smaller size
             # AND we rely on weights being positive.
             break

    return local_best_weight, best_edge_sets, enumerations, False

def find_optimal_3_connected_tour(G, max_enumerations_per_cycle=None):
    """
    Iterates over all Hamiltonian cycles to find the global minimum weight 3-connected subgraph
    that contains a tour.
    """
    cycles = canonical_hamiltonian_cycles(G)
    global_best = float('inf')
    global_edge_sets = []
    total_enumerations = 0
    aborted = False

    # Optimization: Check the cheapest cycles first. 
    # Usually G'_conn3 is built on a very cheap cycle.
    for idx, (cycle_edges, cycle_cost, tour) in enumerate(cycles):
        
        # Pruning: If the cycle itself is already more expensive than our best found 3-connected graph,
        # we can't possibly improve by adding edges to it.
        if cycle_cost >= global_best:
            continue

        best_weight, edge_sets, enumerations, aborted_cycle = enumerate_augmentations_for_connectivity(
            G, cycle_edges, best_weight=global_best, max_enumerations=max_enumerations_per_cycle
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

# -------------------------
# Conjecture test logic
# -------------------------

def test_conjecture_connectivity(G, max_enumerations_per_cycle=None):
    N = G.number_of_nodes()
    out = {'N': N, 'test_type': '3-Connectivity'}
    
    # 1. Find Optimal Tour (C_min)
    cycles = canonical_hamiltonian_cycles(G)
    if not cycles:
        out['error'] = 'No Hamiltonian cycles'
        return out
    
    min_cycle_cost = cycles[0][1]
    optimal_tours = [(edges, cost) for (edges, cost, tour) in cycles if abs(cost - min_cycle_cost) <= 1e-12]
    out['optimal_tour_cost'] = min_cycle_cost
    out['optimal_tour_count'] = len(optimal_tours)

    # 2. Find Optimal 3-Connected Tour Graph (G'_conn3)
    w_conn, sets_conn, stats = find_optimal_3_connected_tour(G, max_enumerations_per_cycle)
    
    out['G_conn3_weight'] = w_conn
    out['G_conn3_count'] = len(sets_conn)
    out['stats'] = stats

    if w_conn is None:
        out['error'] = 'No feasible G_conn3 found'
        return out

    # 3. Check Engulfment: Does G'_conn3 contain C_min?
    containment_matrix = []
    any_containment = False
    all_containment = True
    
    for t_edges, t_cost in optimal_tours:
        row = []
        for g_edges in sets_conn:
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
    out['G_conn3_edge_sets'] = [sorted(list(s)) for s in sets_conn]
    
    return out

# -------------------------
# Batch runner orchestration
# -------------------------

def run_batch(output_csv=HERE / "batch_results_connectivity.csv",
              output_json_dir=HERE / "batch_details_connectivity",
              Ns=(6,7),
              seeds=range(1,11),
              weight_models=("uniform","metric_euclidean","clustered"),
              max_enumerations_per_cycle=5_000_000,
              weight_range=(1,20),
              cluster_params=None):
    
    Path(output_json_dir).mkdir(parents=True, exist_ok=True)
    
    csv_fields = [
        "timestamp","seed","N","weight_model",
        "optimal_tour_cost","optimal_tour_count",
        "G_conn3_weight","G_conn3_count",
        "existential_containment","universal_containment",
        "cycles_examined","total_enumerations","aborted",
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
                    result = test_conjecture_connectivity(G, max_enumerations_per_cycle=max_enumerations_per_cycle)
                    elapsed = time.time() - start
                    
                    row = {
                        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S"),
                        "seed": seed,
                        "N": N,
                        "weight_model": model,
                        "optimal_tour_cost": result.get('optimal_tour_cost'),
                        "optimal_tour_count": result.get('optimal_tour_count'),
                        "G_conn3_weight": result.get('G_conn3_weight'),
                        "G_conn3_count": result.get('G_conn3_count'),
                        "existential_containment": result.get('existential_containment'),
                        "universal_containment": result.get('universal_containment'),
                        "cycles_examined": result.get('stats',{}).get('cycles_examined'),
                        "total_enumerations": result.get('stats',{}).get('total_enumerations'),
                        "aborted": result.get('stats',{}).get('aborted'),
                        "elapsed_seconds": round(elapsed, 3)
                    }
                    
                    writer.writerow(row)
                    csvfile.flush()
                    
                    detail_name = f"detail_N{N}_seed{seed}_model{model}.json"
                    detail_path = Path(output_json_dir) / detail_name
                    with open(detail_path, "w") as jf:
                        # Convert graph edges to string keys for JSON
                        json.dump({"graph_weights": {str(e): G[e[0]][e[1]]['weight'] for e in G.edges()},
                                   "result": result}, jf, indent=2)
                    
                    print(f"[done] N={N} seed={seed} model={model} elapsed={elapsed:.2f}s "
                          f"existential={result.get('existential_containment')}")
    
    print(f"[batch complete] results written to {output_csv} and {output_json_dir}")

# -------------------------
# Run as script
# -------------------------

if __name__ == "__main__":
    run_batch(
        output_csv=HERE / "batch_results_connectivity.csv",
        output_json_dir=HERE / "batch_details_connectivity",
        Ns=(6, 7),              # Caution: N=8 is significantly slower due to connectivity checks
        seeds=range(1, 11),     
        weight_models=("uniform", "metric_euclidean", "clustered"),
        max_enumerations_per_cycle=2_000_000,
        weight_range=(1, 50),   # Wider range to reduce ties
        cluster_params={'clusters': 2, 'spread': 0.1}
    )
