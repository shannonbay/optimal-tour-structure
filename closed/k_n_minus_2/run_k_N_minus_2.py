"""Run one instance of batch_runner_k_N_minus_2.test_conjecture_k_N_minus_2."""
import time

from batch_runner_k_N_minus_2 import test_conjecture_k_N_minus_2, generate_complete_graph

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
