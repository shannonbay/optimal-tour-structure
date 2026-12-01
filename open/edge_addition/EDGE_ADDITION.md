# How much can one added edge shorten the optimal tour?

Issue #28. Fix a metric on N ≥ 4 points. G is a Hamiltonian graph on the points, e a missing edge, and the weight of every edge is the distance between its ends. r(G, e) is the supremum over metrics of opt(G)/opt(G + e), and r(N) is the maximum over G and e.

**Results**
1. *Reduction.* r(N) is attained by graphs G = (path 0, 1, …, N−1) ∪ (one Hamiltonian cycle avoiding e = {0, N−1}), and is the value of a cut game on arcs of the path.
2. *No constant bounds r(N).* ⌊(N+1)/3⌋ ≤ r(N) ≤ ⌊N/2⌋ for N ≥ 5.
3. *Exact values.* r(N) = 2, 2, 2, 3, 3, 4, 4, 4 for N = 4, …, 11 (exhaustive, integer arithmetic).

Result 2 is machine-checked, with standard axioms only: `one_edge_lower` and `one_edge_upper` in `lean/TourSuperclass/OneEdge.lean`. The lower bound is stated for every η > 0 (ratio at least ⌊(N+1)/3⌋ − η). Lean does not prove that G has exactly one tour, only that every tour of G uses the chords and the two crossing path edges, which is enough. Of result 1, `one_edge_reduction` in `Reduction.lean` is machine-checked: if adding e to H shortens the best tour by a factor K, then so does adding e to (T − e) ∪ C, for the shorter-arc distances along T. That these distances are a mixture of arc cuts, and the resulting LP, are on paper only. No literature search has been done on this ratio.

## 1. Reduction

**Lemma.** If r(G, e) > 1, it is the maximum, over Hamiltonian cycles T ∋ e of G + e and probability vectors λ on arc cuts of T, of the minimum over tours T' ⊆ G of Σ_S λ_S |T' ∩ δ(S)|/2. (An arc cut splits T into two arcs, as in section 1 of `../tour_blocking/TOUR_BLOCKING.md`.)

*Proof.* (≥) In the metric Σ λ_S δ_S, T costs 2 and no tour costs less. Adding a small ε to every distance makes it a genuine metric.

(≤) Take a metric with opt(G + e) < opt(G), and an optimal tour T of G + e. T uses e. Replace every distance by the length of the shorter arc of T. By the triangle inequality no distance decreases, and no edge of T is longer than the rest of T, so w(T) is unchanged. So the ratio does not decrease. The new metric is a mixture of arc cuts of T, as in the cut-game lemma. ∎

Removing edges from G that lie in neither T nor some fixed tour C of G only removes tours of G. So the maximum is attained by G = (T − e) ∪ C.

## 2. Bounds

**Theorem.** ⌊(N+1)/3⌋ ≤ r(N) ≤ ⌊N/2⌋ for every N ≥ 5.

*Upper bound.* A tour crosses any cut at most 2⌊N/2⌋ times.

*Construction.* Let t = ⌊(N−2)/3⌋ ≥ 1. Take the path P = 0, 1, …, N−1. Its *centres* are 2, 5, …, 3t−1. There are two vertices before the first centre, two between consecutive centres, and at least two after the last. Let c be the ⌈t/2⌉-th centre and S = {1, …, c+1}, an arc containing the first ⌈t/2⌉ centres. Order all centres as z₁, …, z_t, alternating between S and its complement and beginning in S. Add the chords
- 0–z₁ and (N−1)–z₁;
- (z_i − 1)–z_{i+1} and (z_i + 1)–z_{i+1} for 1 ≤ i < t;
- (z_t − 1)–(z_t + 1).

Call the result G. The missing edge is e = {0, N−1}.

*G has exactly one tour.* 0 and N−1 have degree 2, so both chords at z₁ are forced, and z₁ is full. Its path edges are unused, which leaves z₁ − 1 and z₁ + 1 with two edges each. So their chords are forced, and z₂ is full. Continuing, a tour must use all chords, and all path edges except those at centres.

This set is a tour. Let R_i be the path edges except those at z₁, …, z_i, together with the chords at z₁, …, z_i. R_i is a Hamiltonian path from z_i − 1 to z_i + 1 for i ≥ 1, and R_0 = P. Indeed R_{i+1} comes from R_i by joining both its ends to the inner vertex z_{i+1} and dropping the two old edges there, which leaves a Hamiltonian path between the old neighbours z_{i+1} ± 1. The last chord closes R_t.

*It crosses S 2t + 2 times.* 0 and N−1 are outside S, and z₁ is inside. z_i ± 1 are on the same side as z_i, and z_{i+1} is on the other. So the 2t chords to centres all cross. So do the path edges {0, 1} and {c+1, c+2}, which are not at a centre.

P crosses S only at those two edges, so T = P + e crosses twice. Distance 1 across S and ε inside gives ratio t + 1 = ⌊(N+1)/3⌋ as ε → 0. ∎

G has maximum degree 4. For dense graphs a single step is limited: opt(G + e) ≥ opt(K_N), so r(G, e) ≤ ρ(G) ≤ min(⌊N/2⌋, N−δ, s) by Theorems 1 and 2 of `TOUR_BLOCKING.md`. Here δ is the minimum degree of G, m its number of missing edges, and s the largest integer with s(s−1)/2 ≤ m.

## 3. Computation

`one_edge.py exact N` runs over every G of the reduction. It checks that each G has a tour crossing every arc cut at most 2r times (so no mixture gives more than r), and that some G has a cut which every tour crosses at least 2r times.

| N | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|
| r(N) | 2 | 2 | 2 | 3 | 3 | 4 | 4 | 4 |
| ⌊(N+1)/3⌋ | 1 | 2 | 2 | 2 | 3 | 3 | 3 | 4 |
| ⌊N/2⌋ | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 |

So neither bound is exact for all N. Hill climbing with a single cut (throwaway code) found ratios at least 5, 5, 6, 7 for N = 12, 13, 15, 18, each above the theorem's bound.

`one_edge.py family N` enumerates the tours of the construction without using the proof. For 5 ≤ N ≤ 26 there is exactly one, and it crosses S exactly 2⌊(N+1)/3⌋ times.

## What this means for adding edges one at a time

No constant bounds the loss in a single step, so a sequence from a sparse start cannot be controlled by multiplying constant step bounds. The total loss is still at most ρ(G_0), however many edges follow. The bound 2 does hold, and is exact, when e is the only missing edge.

`exact_steps` in `Reduction.lean` is the machine-checked core of the argument in #29: an exact rule for one step, used N(N−3)/2 times starting from any Hamiltonian cycle, finds an optimal tour of K_N. Running time is not modelled in Lean.

## Open

- The exact value of r(N), and the limit of r(N)/N, which lies between 1/3 and 1/2 if it exists.
- r(G, e) in terms of δ or m: can one edge achieve min(⌊N/2⌋, N−δ, s) for dense G?
- Other classes: Euclidean metrics, weights 1 and 2, and graphs G that contain a good starting tour.
