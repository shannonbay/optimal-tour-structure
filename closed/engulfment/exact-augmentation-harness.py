"""Run one instance of batch_runner_exact.test_engulfment_all_optima."""
import time

from batch_runner_exact import test_engulfment_all_optima, generate_complete_graph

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
