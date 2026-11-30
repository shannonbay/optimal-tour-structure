# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

Brute-force Python experiments testing (and looking for counterexamples to) conjectures about optimal TSP tours in small complete weighted graphs. The original conjecture has been disproved by `instance.json`; the later scripts test variants. `COUNTEREXAMPLE_THEOREM.md` proves that C_min ⊆ G'_k fails for every N ≥ 5 and 3 ≤ k ≤ N−2 (metric weights, unique optima); `counterexample_family.py` builds and checks those instances.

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

The only third-party dependency is `networkx`, plus `scipy` for `counterexample_family.py verify`. There is no build, lint config or test suite. Despite their names, `test_*.py` files and `test_*` functions are experiments, not pytest tests (`test_similarity_stats.py` and `batch_complementary_forbiddance.py` run at import, without a main guard).

Except for `counterexample_family.py`, scripts take no CLI arguments: edit the parameters in the `__main__` block (or the bottom of the file), then run the script from the repo root, since paths are relative.

```
python counterexample_family.py verify       # check the general theorem (needs scipy)
cd lean; lake exe cache get; lake build       # Lean formalization (Lemma 1, N=5 k=3 instance)
python verify_counterexample.py              # recheck instance.json (k=3); quick
python exact-augmentation-harness.py         # one instance, G'_{k-1} vs G'_k
python test_k_N_minus_2.py                   # one instance, C_min vs G'_{N-2}
python batch_runner_exact.py                 # batch versions, see below
python batch_runner_test_k_N_minus_2.py
python batch_runner_test_3_connectivity.py
```

To run a single batch instance, import the runner and call `generate_complete_graph` plus its test function, with the same `weight_range` and `cluster_params` as its `__main__` block. Those values and the seed and model determine the weights, and they differ between scripts and from the function defaults.

## Architecture

Each script is standalone: graph generation, cycle enumeration, augmentation search and closed-walk code are copied between files and have diverged. A fix to shared logic must be applied to every copy.

The main pipeline is: `generate_complete_graph` → `canonical_hamiltonian_cycles` (all cycles, deduplicated by orientation) → for each cycle, enumerate subsets of the remaining edges, keeping *all* optima → compare edge sets (edges are always sorted tuples).

| Conjecture | Scripts | Output |
|---|---|---|
| G'_{k-1} ⊆ G'_k | `tour-superclass-conjecture.py` (original greedy heuristic, not exact), `exact-augmentation-harness.py`, `batch_runner_exact.py` | `batch_results.csv`, `batch_details/` |
| C_min ⊆ G'_{N-2} | `test_k_N_minus_2.py`, `batch_runner_test_k_N_minus_2.py` | `batch_results_k_N_minus_2.csv`, `batch_details_k_N_minus_2/` |
| C_min ⊆ min-weight 3-vertex-connected graph containing a tour | `batch_runner_test_3_connectivity.py` | `batch_results_connectivity.csv`, `batch_details_connectivity/` |
| Optimal 2-factor ⊆ optimal 3-factor (even N) | `batch_runner_k_factors.py` | stdout |
| Some C_min disjoint from the max-weight perfect matching (even N) | `batch_complementary_forbiddance.py` | stdout |
| Edge overlap of C_min with the optimal 3-factor | `test_similarity_stats.py` | stdout |

Detail JSONs hold `graph_weights` and `result`. `instance.json` has the same format, so `verify_counterexample.py` can check any detail file copied over it (its k=3 is hardcoded).

## Pitfalls

- **"Universal" has two meanings.** `universal_nesting` (engulfment) means every G'_{k-1} optimum is inside *some* G'_k optimum, although the harness docstring says all pairs. `universal_containment` (N-2 and connectivity) means every tour is inside *every* optimum. Existential is the same in both: at least one pair nests. Only an existential failure is tie-independent.
- **Not every result is exact.** The connectivity search stops early by subset size (the "Heuristic break" in `enumerate_augmentations_for_connectivity`), so it can miss a lighter graph with more edges; confirm its counterexamples independently. Any run with an `aborted` flag set hit `max_enumerations_per_cycle` and is inconclusive.
- **Cost is factorial × exponential.** Keep exact runs to N=6–7; N=8 is very slow. `tour-superclass-conjecture.py` defaults to N=11 and stores all 10! cycles on each call.
- **Batch runs overwrite their CSV on start** and the detail files as they go. The existing CSVs are from partial runs (fewer rows than the configured Ns × seeds × models), so back up results before rerunning.
- In `verify_counterexample.py`, the "Breakdown" adds weights relative to C_min without subtracting removed edges, so cycle + augmentation need not equal the total.
