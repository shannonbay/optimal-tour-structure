# Optimal Tour Structure

How does an optimal travelling-salesman tour relate to the cheapest graphs that contain a tour? This repository (formerly Tour-Superclass-Conjecture) started from one conjecture about that question, disproved it, and now explores what is true instead.

## The conjecture and what happened to it

In a complete graph on N vertices with weighted edges, let **C_min** be an optimal tour, and let **G'_k** be a minimum-weight edge set that contains some Hamiltonian cycle and has minimum degree at least k. So G'_2 is an optimal tour and G'_{N−1} is the whole graph.

The conjecture was that these graphs nest, G'_2 ⊆ G'_3 ⊆ …, so that C_min could be recovered by working down from the complete graph.

**It is false.** For every N ≥ 5 and 3 ≤ k ≤ N−2 there are metric weights, using only the values 4, 6, 7 and 8, for which both optima are unique and C_min ⊄ G'_k. See [the proof](closed/engulfment/COUNTEREXAMPLE_THEOREM.md).

Status of that result: the theorem is machine-checked in [Lean](lean/) for every N and k in that range. The written proof follows the same steps and has not been refereed. Computer checks independent of the proof cover every k for N ≤ 12.

In this family the failure is small: the best tour inside G'_k is within a factor 1 + 1/(4N+3) of optimal. It is not small in general: for metric weights the worst ratio is at least k−1, exactly 2 for k = 3 (when 4 divides N ≥ 12) and exactly 3 for k = 4 (N ≥ 18). See [the gap bound](open/gap_bound/GAP_BOUND.md) (not refereed). In general it grows linearly in k, between k−1 and 2k for large N; both bounds are machine-checked in Lean (the lower one for N = (k−1)(k+2)).

## Closed questions

| Question | Answer | Where | Issue |
|---|---|---|---|
| Is C_min always contained in G'_k? | No, for every N ≥ 5 and 3 ≤ k ≤ N−2 | [closed/engulfment](closed/engulfment) | [#13](https://github.com/shannonbay/optimal-tour-structure/issues/13) |
| Is it contained when k = N−2? Is C_min disjoint from the maximum-weight matching? | No; these are essentially one question | [closed/k_n_minus_2](closed/k_n_minus_2) | [#14](https://github.com/shannonbay/optimal-tour-structure/issues/14) |
| Does the cheapest 3-connected graph containing a tour contain C_min? | No (checked for small N) | [closed/three_connectivity](closed/three_connectivity) | [#15](https://github.com/shannonbay/optimal-tour-structure/issues/15) |
| Does recursive nesting give a polynomial-time TSP algorithm? | This approach is ruled out | (argument in issue) | [#16](https://github.com/shannonbay/optimal-tour-structure/issues/16) |
| Can the counterexample theorem be formalized in Lean? | Yes, for every N ≥ 5 and 3 ≤ k ≤ N−2 | [lean](lean) | [#3](https://github.com/shannonbay/optimal-tour-structure/issues/3) |

## Open questions

| Question | Where | Issue |
|---|---|---|
| Independent review and literature search | | [#4](https://github.com/shannonbay/optimal-tour-structure/issues/4) |
| How much worse than C_min can the best tour inside G'_k be? Settled for k = 3 (4 ∣ N) and k = 4, N large enough; otherwise between k−1 and 2k, constant open | [open/gap_bound](open/gap_bound) | [#5](https://github.com/shannonbay/optimal-tour-structure/issues/5) |
| Are there planar Euclidean counterexamples for every (N, k)? | | [#6](https://github.com/shannonbay/optimal-tour-structure/issues/6) |
| Which individual steps G'_{k−1} ⊆ G'_k can fail? | | [#7](https://github.com/shannonbay/optimal-tour-structure/issues/7) |
| Does the 3-connectivity counterexample work for all N? | | [#8](https://github.com/shannonbay/optimal-tour-structure/issues/8) |
| Is G'_k useful as a tour sparsifier? | [open/tour_sparsifier](open/tour_sparsifier) | [#9](https://github.com/shannonbay/optimal-tour-structure/issues/9) |
| For which weight classes does C_min ⊆ G'_k always hold? | | [#10](https://github.com/shannonbay/optimal-tour-structure/issues/10) |
| Does an optimal 3-factor always contain an optimal 2-factor? | [open/k_factors](open/k_factors) | [#11](https://github.com/shannonbay/optimal-tour-structure/issues/11) |
| How much can missing edges cost the best tour? Exactly min(⌊N/2⌋, N−δ) for minimum degree δ (machine-checked in Lean); for m missing edges exactly the clique bound for every N (also machine-checked). Still open: degeneracy bounds, unique tours, dual certificates | [open/tour_blocking](open/tour_blocking) | [#21](https://github.com/shannonbay/optimal-tour-structure/issues/21) (settled), [#22](https://github.com/shannonbay/optimal-tour-structure/issues/22), [#23](https://github.com/shannonbay/optimal-tour-structure/issues/23), [#24](https://github.com/shannonbay/optimal-tour-structure/issues/24), [#25](https://github.com/shannonbay/optimal-tour-structure/issues/25), [#26](https://github.com/shannonbay/optimal-tour-structure/issues/26), [#27](https://github.com/shannonbay/optimal-tour-structure/issues/27) |
| How does adding one edge change a known optimal tour: by how much, how hard to decide, and along a sequence of additions? In a metric, one edge can shorten it by a factor of at least ⌊(N+1)/3⌋ (N ≥ 5) and at most ⌊N/2⌋ (machine-checked). The cube of any connected graph contains an optimal tour of its shortest-path metric (machine-checked). One tour is optimal for every weighting of S exactly when S is outerplanar, while K₂,ₙ needs Θ(N²) pairs for any constant factor ([UNIVERSAL.md](open/edge_addition/UNIVERSAL.md)). See also [SPECIAL_METRICS.md](open/edge_addition/SPECIAL_METRICS.md). Adding k chosen edges to a tour C gives one of weight at most (1 − k/N)·w(C) + (3/2)·opt ([ADDED_EDGES.md](open/edge_addition/ADDED_EDGES.md), machine-checked) | [open/edge_addition](open/edge_addition) | [#28](https://github.com/shannonbay/optimal-tour-structure/issues/28), [#29](https://github.com/shannonbay/optimal-tour-structure/issues/29), [#30](https://github.com/shannonbay/optimal-tour-structure/issues/30), [#31](https://github.com/shannonbay/optimal-tour-structure/issues/31), [#32](https://github.com/shannonbay/optimal-tour-structure/issues/32), [#33](https://github.com/shannonbay/optimal-tour-structure/issues/33), [#34](https://github.com/shannonbay/optimal-tour-structure/issues/34), [#35](https://github.com/shannonbay/optimal-tour-structure/issues/35) (settled), [#36](https://github.com/shannonbay/optimal-tour-structure/issues/36), [#37](https://github.com/shannonbay/optimal-tour-structure/issues/37), [#38](https://github.com/shannonbay/optimal-tour-structure/issues/38), [#39](https://github.com/shannonbay/optimal-tour-structure/issues/39), [#40](https://github.com/shannonbay/optimal-tour-structure/issues/40), [#41](https://github.com/shannonbay/optimal-tour-structure/issues/41), [#42](https://github.com/shannonbay/optimal-tour-structure/issues/42) |
| Fix exactness and reporting problems in the scripts | | [#12](https://github.com/shannonbay/optimal-tour-structure/issues/12) |

## Running things

Python scripts need `networkx` (`scipy` too for the first command below).

```
python closed/engulfment/counterexample_family.py verify
python closed/engulfment/counterexample_family.py show 5 3
python closed/engulfment/verify_counterexample.py
```

Lean, from the `lean/` directory (the Mathlib cache needs several GB):

```
lake exe cache get
lake build
```

When a question is settled, move its directory from `open/` to `closed/`, record the evidence in its issue, and update the tables above.
