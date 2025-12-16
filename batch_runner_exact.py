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

# -------------------------
# Core exact enumeration code (adapted from harness)
# -------------------------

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
        cycles.append((set(edges), cost))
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

def find_all_exact_Gk(G, k, max_enumerations_per_cycle=None):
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

def test_engulfment_all_optima(G, k, max_enumerations_per_cycle=None):
    w1, sets1, stats1 = find_all_exact_Gk(G, k-1, max_enumerations_per_cycle)
    w2, sets2, stats2 = find_all_exact_Gk(G, k,   max_enumerations_per_cycle)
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

def run_batch(output_csv="batch_results.csv",
              output_json_dir="batch_details",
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
        output_csv="batch_results.csv",
        output_json_dir="batch_details",
        Ns=(6,7,8),
        seeds=range(1,11),               # 10 seeds per N/model
        ks=(3,),                         # test k=3 (change or add values)
        weight_models=("uniform","metric_euclidean","clustered"),
        max_enumerations_per_cycle=5_000_000,
        weight_range=(1,20),
        cluster_params={'clusters':3,'spread':0.12}
    )
