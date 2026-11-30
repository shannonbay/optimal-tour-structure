#!/usr/bin/env python3
"""
batch_runner_exact.py

Batch runner that uses exhaustive enumeration to test the Structural Engulfment Conjecture
for many random instances and weight models. Outputs a CSV summary and optional JSON details.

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
    find_all_exact_Gk,
    generate_complete_graph,
    min_closed_walk_cost_in_subgraph,
)

# -------------------------
# Core exact enumeration code (adapted from harness)
# -------------------------

def test_engulfment_all_optima(G, k, max_enumerations_per_cycle=None):
    w1, sets1, stats1 = find_all_exact_Gk(G, k-1, max_enumerations_per_cycle, sort_cycles=False)
    w2, sets2, stats2 = find_all_exact_Gk(G, k, max_enumerations_per_cycle, sort_cycles=False)
    out = {'Gk-1_weight': w1, 'Gk_weight': w2, 'Gk-1_count': len(sets1), 'Gk_count': len(sets2),
           'stats_Gk-1': stats1, 'stats_Gk': stats2}
    if w1 is None or w2 is None:
        out['error'] = 'No feasible solution for one of the k values'
        return out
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
    out['closed_walks_Gk-1'] = [min_closed_walk_cost_in_subgraph(G, s) for s in sets1]
    out['closed_walks_Gk']   = [min_closed_walk_cost_in_subgraph(G, s) for s in sets2]
    return out

# -------------------------
# Batch runner orchestration
# -------------------------

def run_batch(output_csv=HERE / "batch_results.csv",
              output_json_dir=HERE / "batch_details",
              Ns=(6,7,8),
              seeds=range(1,21),
              ks=(3,),
              weight_models=("uniform","metric_euclidean","clustered"),
              max_enumerations_per_cycle=5_000_000,
              weight_range=(1,20),
              cluster_params=None):
    Path(output_json_dir).mkdir(parents=True, exist_ok=True)
    csv_fields = [
        "timestamp","seed","N","weight_model","k",
        "Gk-1_weight","Gk_weight","Gk-1_count","Gk_count",
        "existential_nesting","universal_nesting",
        "cycles_examined_Gk-1","total_enumerations_Gk-1","aborted_Gk-1",
        "cycles_examined_Gk","total_enumerations_Gk","aborted_Gk",
        "elapsed_seconds"
    ]
    with open(output_csv, "w", newline="") as csvfile:
        writer = csv.DictWriter(csvfile, fieldnames=csv_fields)
        writer.writeheader()
        for N in Ns:
            for seed in seeds:
                for model in weight_models:
                    # generate graph
                    G = generate_complete_graph(N, weight_model=model, weight_range=weight_range, seed=seed, cluster_params=cluster_params)
                    for k in ks:
                        start = time.time()
                        result = test_engulfment_all_optima(G, k, max_enumerations_per_cycle=max_enumerations_per_cycle)
                        elapsed = time.time() - start
                        row = {
                            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S"),
                            "seed": seed,
                            "N": N,
                            "weight_model": model,
                            "k": k,
                            "Gk-1_weight": result.get('Gk-1_weight'),
                            "Gk_weight": result.get('Gk_weight'),
                            "Gk-1_count": result.get('Gk-1_count'),
                            "Gk_count": result.get('Gk_count'),
                            "existential_nesting": result.get('existential_nesting'),
                            "universal_nesting": result.get('universal_nesting'),
                            "cycles_examined_Gk-1": result.get('stats_Gk-1',{}).get('cycles_examined'),
                            "total_enumerations_Gk-1": result.get('stats_Gk-1',{}).get('total_enumerations'),
                            "aborted_Gk-1": result.get('stats_Gk-1',{}).get('aborted'),
                            "cycles_examined_Gk": result.get('stats_Gk',{}).get('cycles_examined'),
                            "total_enumerations_Gk": result.get('stats_Gk',{}).get('total_enumerations'),
                            "aborted_Gk": result.get('stats_Gk',{}).get('aborted'),
                            "elapsed_seconds": round(elapsed, 3)
                        }
                        writer.writerow(row)
                        csvfile.flush()
                        # write detailed JSON for this instance
                        detail_name = f"detail_N{N}_seed{seed}_model{model}_k{k}.json"
                        detail_path = Path(output_json_dir) / detail_name
                        with open(detail_path, "w") as jf:
                            json.dump({"graph_weights": {str(e): G[e[0]][e[1]]['weight'] for e in G.edges()},
                                       "result": result}, jf, indent=2)
                        print(f"[done] N={N} seed={seed} model={model} k={k} elapsed={elapsed:.2f}s "
                              f"existential={result.get('existential_nesting')} universal={result.get('universal_nesting')}")
    print(f"[batch complete] results written to {output_csv} and {output_json_dir}")

# -------------------------
# Run as script
# -------------------------

if __name__ == "__main__":
    # Example configuration: adjust Ns, seeds, and models as needed
    run_batch(
        output_csv=HERE / "batch_results.csv",
        output_json_dir=HERE / "batch_details",
        Ns=(6,7,8),
        seeds=range(1,11),               # 10 seeds per N/model
        ks=(3,),                         # test k=3 (change or add values)
        weight_models=("uniform","metric_euclidean","clustered"),
        max_enumerations_per_cycle=5_000_000,
        weight_range=(1,20),
        cluster_params={'clusters':3,'spread':0.12}
    )
