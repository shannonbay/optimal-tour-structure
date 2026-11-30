#!/usr/bin/env python3
"""
batch_runner_k_N_minus_2.py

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
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))  # repo root, for tsp_core
from tsp_core import (
    generate_complete_graph,
    canonical_hamiltonian_cycles,
    find_all_exact_Gk,
    min_closed_walk_cost_in_subgraph,
    min_hamiltonian_cycle_cost_in_subgraph,
)

# -------------------------
# Graph generation and enumeration utilities
# -------------------------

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

def run_batch(output_csv=HERE / "batch_results_k_N_minus_2.csv",
              output_json_dir=HERE / "batch_details_k_N_minus_2",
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
        output_csv=HERE / "batch_results_k_N_minus_2.csv",
        output_json_dir=HERE / "batch_details_k_N_minus_2",
        Ns=(6,7),                       # start small; add 8 with caution
        seeds=range(1,11),              # 10 seeds per N/model
        weight_models=("uniform","metric_euclidean","clustered"),
        max_enumerations_per_cycle=5_000_000,
        weight_range=(1,20),
        cluster_params={'clusters':3,'spread':0.12}
    )
