#!/usr/bin/env python3
"""
batch_runner_k_factors.py

Tests the Factor Engulfment Conjecture:
  "Does an optimal 3-factor contain an optimal 2-factor?"

Note: 3-factors only exist for even N in undirected graphs.
"""

import csv
import json
import time
import random
import itertools
from itertools import combinations
import networkx as nx
from pathlib import Path

def generate_complete_graph(n, weight_model="uniform", weight_range=(1,50), seed=None):
    if seed is not None:
        random.seed(seed)
    G = nx.complete_graph(n)
    for u, v in G.edges():
        if weight_model == "uniform":
            G[u][v]['weight'] = random.randint(*weight_range)
        else: # metric
            # Simple 1D metric for speed in this test
            G[u][v]['weight'] = abs(u - v) * random.randint(1, 10) 
    return G

def find_all_k_factors(G, k):
    """
    Exhaustively finds all subgraphs where every node has degree exactly k.
    For N=6,8 this is feasible.
    """
    nodes = list(G.nodes())
    edges = list(G.edges())
    target_edge_count = (len(nodes) * k) // 2
    
    best_weight = float('inf')
    optimal_sets = []

    # Iterate through all combinations of edges of the required size
    for subset in combinations(edges, target_edge_count):
        # Check degrees
        degrees = {n: 0 for n in nodes}
        for u, v in subset:
            degrees[u] += 1
            degrees[v] += 1
        
        if all(d == k for d in degrees.values()):
            weight = sum(G[u][v]['weight'] for u, v in subset)
            subset_set = set(tuple(sorted(e)) for e in subset)
            
            if weight < best_weight - 1e-12:
                best_weight = weight
                optimal_sets = [subset_set]
            elif abs(weight - best_weight) <= 1e-12:
                if subset_set not in optimal_sets:
                    optimal_sets.append(subset_set)
                    
    return best_weight, optimal_sets

def test_factor_conjecture(G):
    N = G.number_of_nodes()
    if N % 2 != 0:
        return {"error": "N must be even for 3-factors"}

    # 1. Find all optimal 2-factors (F2)
    w2, sets2 = find_all_k_factors(G, 2)
    # 2. Find all optimal 3-factors (F3)
    w3, sets3 = find_all_k_factors(G, 3)

    if not sets2 or not sets3:
        return {"error": "Could not find factors"}

    # 3. Check containment
    any_containment = False
    all_f2_contained_somewhere = True
    
    for f2 in sets2:
        found_match = False
        for f3 in sets3:
            if f2.issubset(f3):
                any_containment = True
                found_match = True
                break
        if not found_match:
            all_f2_contained_somewhere = False

    return {
        "N": N,
        "w2": w2,
        "count2": len(sets2),
        "w3": w3,
        "count3": len(sets3),
        "existential_containment": any_containment,
        "all_f2_have_a_super_f3": all_f2_contained_somewhere
    }

def run_batch():
    Ns = [4, 6] # N=8 starts getting slow for exhaustive edge combinations
    models = ["uniform"]
    
    print(f"{'N':<4} | {'Model':<10} | {'W2':<6} | {'W3':<6} | {'Exist?':<8}")
    print("-" * 50)
    
    for N in Ns:
        for seed in range(5):
            G = generate_complete_graph(N, seed=seed)
            res = test_factor_conjecture(G)
            if "error" in res:
                print(f"Error: {res['error']}")
                continue
            
            print(f"{N:<4} | {'uniform':<10} | {res['w2']:<6} | {res['w3']:<6} | {str(res['existential_containment']):<8}")

if __name__ == "__main__":
    run_batch()