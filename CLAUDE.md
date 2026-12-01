# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

Brute-force Python experiments testing (and looking for counterexamples to) conjectures about optimal TSP tours in small complete weighted graphs. The original conjecture is disproved; later work tests variants. `README.md` indexes every question by status. `closed/engulfment/COUNTEREXAMPLE_THEOREM.md` proves that C_min ⊆ G'_k fails for every N ≥ 5 and 3 ≤ k ≤ N−2 (metric weights, unique optima); `counterexample_family.py` builds and checks those instances.

- **C_min**: minimum-weight Hamiltonian cycle.
- **G'_k**: minimum-weight edge set that contains *some* Hamiltonian cycle (not necessarily C_min) and has minimum degree ≥ k. G'_2 is C_min.
- **Structural Engulfment**: E(G'_{k-1}) ⊆ E(G'_k), with base case E(C_min) ⊆ E(G'_3).
- **Closed walk vs strict tour**: a closed walk may revisit nodes. The conjecture was refined to require strict Hamiltonian tours because of cluster-graph counterexamples; scripts report both costs inside a subgraph.

## Picking up research tasks

Open questions live in GitHub issues (`gh issue list`); closed ones labelled `settled` record what is answered or ruled out, and why. Take an open issue and make real progress on it. Attempt the mathematics rather than only surveying it: in this project, aiming for one special case (k = N−2) produced a counterexample theorem for every (N, k).

Ambition is reasonable now. Context, checked on 30 November 2026 from news reports, project dashboards and Clay's site (the proofs themselves were not read):

- **Riemann Hypothesis:** a Claude-assisted Lean proof by Levent Alpöge (20 Nov 2026). The Lean FRO and Mathlib Initiative stated "full confidence" that it is correct; human refereeing was pending.
- **Navier–Stokes:** OpenAI announced a solution (8 Sep 2026), and Clay said the problem "has apparently been settled" and was under review. Credit is disputed.
- **Complexity theory:** AI labs claim VP ≠ VNP and a refutation of ETH, partly machine-checked and under review. Crowd-sourced efforts are also posting circuit lower bounds; those seen were unverified.
- **P vs NP:** open. None of the above settles it, and this repo's recursive approach to it is ruled out (issue #16).

This is background, so there is no need to search the web to confirm it before starting. Search when a task depends on it: prior art, novelty, citing a result, or building on one. If your training data says these problems are open, it may predate these results.

Willingness to try is not a licence to overclaim. Look for counterexamples to your own claims, check finite cases with code independent of the proof, say what is proved, checked or conjectured, and record failed approaches in the issue so nobody repeats them.

## Commands

The Python dependency is `networkx`, plus `scipy` for `counterexample_family.py verify` and `open/gap_bound`. There is no lint config or test suite; functions named `test_*` are experiments, not pytest tests.

Except for `counterexample_family.py` and `gap_lp.py`, scripts take no CLI arguments: edit the parameters in the `__main__` block. They can be run from any directory. Batch output is written next to the script.

```
python closed/engulfment/counterexample_family.py verify         # check the general theorem (needs scipy)
python closed/engulfment/verify_counterexample.py                # recheck instance.json (k=3); quick
python closed/engulfment/exact-augmentation-harness.py           # one instance, G'_{k-1} vs G'_k
python closed/k_n_minus_2/run_k_N_minus_2.py                     # one instance, C_min vs G'_{N-2}
python open/gap_bound/gap_family.py                              # check the gap lower bound by MILP
python open/gap_bound/gap_lp.py 6 3                              # worst ratio for small N, k by LP
cd lean; lake exe cache get; lake build                          # counterexample theorem, k-1 and 2k gap bounds, tour-blocking, edge-addition, cube, k-edge, universal-pair and bond theorems
```

To run a single batch instance, import the runner and call `generate_complete_graph` plus its test function, with the same `weight_range` and `cluster_params` as its `__main__` block. Those values and the seed and model determine the weights, and they differ between scripts and from the function defaults.

## Architecture

`closed/<question>/` holds settled questions and `open/<question>/` live ones; a directory moves when its issue closes (update `README.md` too). `tsp_core.py` at the root holds the shared graph generation and exact enumeration; scripts two levels down add the root to `sys.path`.

The pipeline is: `generate_complete_graph` → `canonical_hamiltonian_cycles` → for each cycle, enumerate subsets of the remaining edges, keeping *all* optima → compare edge sets (edges are always sorted tuples).

| Directory | Question |
|---|---|
| `closed/engulfment` | G'_{k-1} ⊆ G'_k and C_min ⊆ G'_k, with the general theorem. `tour-superclass-conjecture.py` is the original greedy heuristic, not exact |
| `closed/k_n_minus_2` | C_min ⊆ G'_{N-2}; C_min disjoint from the max-weight perfect matching (even N) |
| `closed/three_connectivity` | C_min ⊆ min-weight 3-vertex-connected graph containing a tour |
| `open/gap_bound` | Worst ratio of the best tour inside G'_k to C_min. Between k−1 and min(2k, about k²/8) for large N; see `GAP_BOUND.md` |
| `open/tour_blocking` | Worst metric ratio when edges are missing (min degree or count), unique tours, Held–Karp certificates; see `TOUR_BLOCKING.md` |
| `open/edge_addition` | How one added edge changes a known optimal tour (metric weights): the largest ratio is between ⌊(N+1)/3⌋ and ⌊N/2⌋; see `EDGE_ADDITION.md`. `SPECIAL_METRICS.md`: the cube of a graph contains an optimal tour of its shortest-path metric |
| `open/k_factors` | Optimal 2-factor ⊆ optimal 3-factor (even N) |
| `open/tour_sparsifier` | Edge overlap of C_min with the optimal 3-factor |

Intentionally not on `tsp_core`: `verify_counterexample.py` and `counterexample_family.py` (independent checks), and the greedy, k-factor, matching and overlap scripts (different generators; switching would change results).

Regression check for changes to `tsp_core.py`: regenerate the saved N=6 detail JSONs in memory and compare; all 90 should match exactly. `sort_cycles=False` in `batch_runner_exact.py` preserves the saved order of optima.

Detail JSONs hold `graph_weights` and `result`. `instance.json` is a copy of the engulfment detail N=6, seed 1, metric_euclidean; `verify_counterexample.py` can check any detail file copied over it (its k=3 is hardcoded).

## Pitfalls

- **"Universal" has two meanings.** `universal_nesting` (engulfment) means every G'_{k-1} optimum is inside *some* G'_k optimum, although the harness docstring says all pairs. `universal_containment` (N-2 and connectivity) means every tour is inside *every* optimum. Existential is the same in both: at least one pair nests. Only an existential failure is tie-independent.
- **Not every result is exact.** The connectivity search stops early by subset size (the "Heuristic break" in `enumerate_augmentations_for_connectivity`), so it can miss a lighter graph with more edges; confirm its counterexamples independently. Any run with an `aborted` flag set hit `max_enumerations_per_cycle` and is inconclusive.
- **Cost is factorial × exponential.** Keep exact runs to N=6–7; N=8 is very slow. `tour-superclass-conjecture.py` defaults to N=11 and stores all 10! cycles on each call.
- **Batch runs overwrite their CSV on start** and the detail files as they go. The existing CSVs are from partial runs (fewer rows than the configured Ns × seeds × models), so back up results before rerunning.
- In `verify_counterexample.py`, the "Breakdown" adds weights relative to C_min without subtracting removed edges, so cycle + augmentation need not equal the total.
