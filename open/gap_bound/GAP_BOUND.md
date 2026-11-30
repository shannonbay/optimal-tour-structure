# How bad can the best tour inside G'_k be?

For metric weights, let ρ_k(N) be the supremum of w(T)/w(C_min), where T is the best tour inside an optimal G'_k on N vertices. The lower bound instances below have a unique G'_k, so it does not matter how ties are broken.

**Results.**
1. ρ_k(N) ≥ k−1 for every k ≥ 3 and N ≥ (k−1)(k+2).
2. For N ≥ k+1: ρ_k(N) ≤ k(k+2)/8 if k is even; ρ_k(N) ≤ (k+1)²/8 if k is odd and (k+1) | N.
3. ρ_4(N) = 3 for every N ≥ 18. ρ_3(N) = 2 when 4 | N and N ≥ 12, and 2 ≤ ρ_3(N) ≤ 2 + 1/N for every N ≥ 10.
4. ρ_k(N) ≤ 2k for every k ≥ 3 and N ≥ k+1. In fact *every* tour in an optimal G'_k costs at most 2k·w(C_min).

So ρ_k grows linearly: k−1 ≤ ρ_k(N) ≤ 2k for N ≥ (k−1)(k+2). No constant-factor guarantee holds uniformly in k, and for k = 3 the guarantee is 2, not below 3/2.

## Lower bound

Let s = k−1 and D ≥ 1. The vertices are S = {u_0, …, u_{s−1}} and disjoint parts X_0, …, X_{s−1}, each of size at least k+1. On each X_i take a graph with minimum degree k and ⌈k|X_i|/2⌉ edges that contains a Hamiltonian cycle (a Harary graph), and delete one cycle edge a_i b_i. At most one part has odd k|X_i|. F consists of

- all edges inside S;
- these graphs on the parts;
- the long edges u_i a_i and u_{i+1} b_i (indices mod s).

An edge between S and the rest is *long*. Give long edges weight D in F and D+1 outside F; give all other edges 1 in F and 2 outside F. This is a metric.

**F is the unique G'_k.** F contains the tour u_0, X_0, u_1, X_1, …, u_{s−1}, X_{s−1}, taking each X_i along its path from a_i to b_i. Its minimum degree is k (each u_i has k−2 neighbours in S and 2 long edges), and |F| = ⌈kN/2⌉ since at most one vertex has degree k+1. Let H have minimum degree ≥ k. Each u_i has at most k−2 neighbours in S, so H has at least 2s long edges, and it has at least ⌈kN/2⌉ edges. Hence w(H) ≥ 2sD + (⌈kN/2⌉ − 2s) = w(F), and equality forces H ⊆ F with |H| = |F|.

**Tours in F are expensive.** Only two edges of F leave each X_i, so a tour in F uses both. These 2s edges are distinct, so it costs at least 2(k−1)D.

**The optimum is cheap.** Going through S and then through everything else uses two long edges: w(C_min) ≤ 2(D+1) + 2(N−2).

As D → ∞ the ratio tends to k−1. ∎

## Upper bound

Let A(H) be the minimum weight of edges that raise tour H to minimum degree k. C_min together with its cheapest augmentation is feasible, so w(G'_k) ≤ w(C_min) + A(C_min). If T is the best tour inside G'_k, the other edges of G'_k raise T to minimum degree k, so w(G'_k) ≥ w(T) + A(T). Hence

w(T) ≤ w(C_min) + A(C_min) − A(T) ≤ w(C_min) + A(C_min).

Bound A(C_min) by chords joining vertices j steps apart along C_min. By the triangle inequality a chord costs at most the j tour edges it spans.

- **k even:** add all chords with j = 2, …, k/2. Each tour edge is spanned j times by the chords of length j, so A(C_min) ≤ (2 + … + k/2) w(C_min), and 1 + 2 + … + k/2 = k(k+2)/8.
- **k odd, (k+1) | N:** put h = (k+1)/2. Add all chords with j = 2, …, h−1. Then split the tour into blocks of 2h vertices and join the i-th and (i+h)-th vertex of each block for 1 ≤ i ≤ h. Averaged over rotations, these last chords cost (h/2) w(C_min), so the best rotation costs at most that. The total is (1 + 2 + … + (h−1) + h/2) w(C_min) = (h²/2) w(C_min) = ((k+1)²/8) w(C_min).
- **k = 3, any N ≥ 5:** use blocks of 4 with one block of size 4, 5, 6 or 7. The chord patterns 13, 24 (size 4); 13, 24, 35 (size 5); 13, 25, 46 (size 6); 13, 24, 46, 57 (size 7) have total span 4, 6, 7 and 8. The total span is at most N+1, so averaging over rotations gives A(C_min) ≤ (1 + 1/N) w(C_min). ∎

For k = 3 and k = 4 the bounds meet at 2 and 3. For k ≥ 5 there is a gap: k = 5 gives between 4 and 4.5, and k = 6 between 5 and 6.

## Linear upper bound

For a vertex u let r_j(u) be the distance to its j-th nearest other vertex, with ties broken arbitrarily.

**Lemma.** For 1 ≤ j ≤ N−1, Σ_u r_j(u) ≤ j·w(C_min).

*Proof.* Process vertices in decreasing order of r_j. Select u if d(u,x) ≥ (r_j(u)+r_j(x))/2 for every x selected so far; otherwise assign u to a selected x violating this. Selected vertices are assigned to themselves. If u ≠ x is assigned to x, then r_j(x) ≥ r_j(u), so d(u,x) < r_j(x). Fewer than j other vertices are that close to x, so at most j vertices are assigned to x, each with r_j(u) ≤ r_j(x). Hence Σ_u r_j(u) ≤ j Σ_x r_j(x), summing over selected x.

If x_1, …, x_p (p ≥ 2) are the selected vertices in the order C_min visits them, shortcutting gives w(C_min) ≥ Σ d(x_i, x_{i+1}) ≥ Σ (r_j(x_i)+r_j(x_{i+1}))/2 = Σ r_j(x_i). (For p = 2 both terms are the same pair, and the tour goes there and back.) If p = 1, some vertex is at distance ≥ r_j(x), so w(C_min) ≥ 2r_j(x). ∎

The constant j is optimal: take p ≥ 2 groups of j coincident points at mutual distance 1. Then r_j = 1 everywhere, the sum is pj, and w(C_min) = p.

**Theorem.** Every tour T in an optimal G'_k satisfies w(T) ≤ w(C_min) + Σ_u (r_k(u) + r_{k−1}(u)) ≤ 2k·w(C_min).

*Proof.* Let H_0 = (G'_k ∖ T) ∪ C_min. It contains a tour, and every vertex has degree at least k−2 in it. If u has degree k−c with c ∈ {1, 2}, at least c of its k nearest vertices are not its neighbours in H_0. Join u to c of them. The added edges at u cost at most r_k(u) + r_{k−1}(u). The result is feasible for G'_k, so

w(G'_k) ≤ w(G'_k) − w(T) + w(C_min) + Σ_u (r_k(u) + r_{k−1}(u)).

The lemma with j = k and j = k−1 gives w(T) ≤ (1 + k + (k−1)) w(C_min). ∎

This beats the chord bound k(k+2)/8 for even k > 14.

## Computation

- `gap_family.py` checks the lower-bound instances for k = 3, 4, 5, 6 with MILP: F is the unique G'_k, and the two tour costs.
- `linear_bound_check.py` tests the lemma and the first inequality of the theorem on 400 random and adversarial metrics (6 ≤ N ≤ 10, every j, up to 20000 tours per G'_k), with no violation.
- `gap_lp.py` computes ρ_k(N) for small N by LP, over all F and C. Only edge-minimal F matter: if an optimal G'_k is not edge-minimal, an edge-minimal subset is also optimal and contains no more tours.

| N | k | ρ_k(N) |
|---|---|---|
| 5 | 3 | 7/6 |
| 6 | 3 | 7/5 |
| 6 | 4 | 4/3 |
| 7 | 3 | 3/2 |

These are numerical LP values, identified with the nearby fraction.

## Open

- The constant in the linear growth: between 1 and 2. The proof repairs each endpoint separately, and an edge repairing two endpoints at once would save up to half.
- Exact values for k ≥ 5, and for k = 3 when 4 ∤ N.
- Small N, below (k−1)(k+2).
- Euclidean instances. The construction has many nearly coincident points, and is not itself shown to be Euclidean.

## Related work

None of the literature read contains these results. That is moderate evidence of novelty at best: the most relevant older papers could not be obtained or read (listed below).

**Read in full**
- Cornelissen, Hoeksma, Manthey, Narayanaswamy and Rahul, *Approximability of Connected Factors* ([arXiv:1310.2387v1](https://arxiv.org/abs/1310.2387); the journal version was not accessible). Minimum-weight connected d-regular subgraphs (d-RCS) of metric graphs. It compares optimal values and does not discuss containing the optimal tour, minimum degree k, or tours inside a factor. Two results are close in spirit:
  - Lemma 2.1(9): for every odd d ≥ 5 there are instances with w((d−2)-RCS) ≥ ((d+2)/d)·w(d-RCS). Since weights are non-negative, this implies (our inference) that optimal solutions of that problem are not nested. It is a different problem, where degrees are exact and only connectivity is required.
  - Lemma 2.1(4): w(TSP) ≤ w(d-RCS) for even d.
- Hougardy and Wilde, *On the Nearest Neighbor Rule for the Metric TSP* ([arXiv:1401.2071](https://arxiv.org/abs/1401.2071)): nothing relevant beyond citing Rosenkrantz, Stearns and Lewis.

**Read in part**
- Pritchard, *Nearest neighbor network traversal* ([arXiv:cs/0702114](https://arxiv.org/abs/cs/0702114)), Lemma 2.3: in a greedy nearest-neighbour traversal, at most C/j steps have cost at least j, where C is the optimal cost. The same scale-by-scale packing idea as our nearest-neighbour lemma, for a different quantity; summed over scales it loses a logarithm.
- Chan, Fung, Lau and Yung, *Degree bounded network design with metric costs* (SIAM J. Comput. 2011): introduction and keyword search only. Approximation algorithms; no nearest-neighbour bound or tour-containment statement found.
- Gupta, Sohrabi and Tunçel, *Approximating graphic TSP by b-matchings* ([arXiv:2611.13585](https://arxiv.org/abs/2611.13585)): Eulerian multigraphs and LP bounds.

**Not read, and the most likely places for prior art**
- Rosenkrantz, Stearns and Lewis, *An analysis of several heuristics for the traveling salesman problem* (SIAM J. Comput. 1977). From memory, its key lemma bounds sums of vertex labels l_p with d(p,q) ≥ min(l_p, l_q) by the optimal tour. The nearest-neighbour lemma here uses closely related packing, and may be known or an easy consequence.
- Cheriyan and Vetta, *Approximation algorithms for network design with metric costs* (STOC 2005, SIAM J. Discrete Math. 2007). Obtained, but the text layer was unreadable. From memory, its lower bounds use each node's nearest neighbours.
- Bienstock, Brickell and Monma, *On the structure of minimum-weight k-connected spanning networks*, and Monma, Munson and Pulleyblank, *Minimum-weight two-connected spanning networks* (both 1990). Relevant to the 3-connectivity variant. Not accessible.
- Papers citing the first one (OpenAlex lists six, one of them a whole proceedings volume). Two abstracts were available and are unrelated. Not assessed: *On the Complexity Landscape of Connected f-Factor Problems*; *Approximating bounded-degree spanning trees and connected factors with leaves*; *On PTAS for the Geometric Maximum Connected k-Factor Problem*.
- Baburin and Gimadi on maximum-weight connected factors.

## Verification status

Result 4 and the nearest-neighbour lemma are machine-checked in Lean (`tour_le_two_k` and `sum_radius_le` in `lean/TourSuperclass/Gap.lean`), for pseudometrics and, for result 4, k ≥ 2. The Lean proof of the lemma replaces the shortcutting step with disjoint moats. Result 1 is machine-checked for N = (k−1)(k+2) (`gap_lower` in `GapLower.lean`): for every k ≥ 3 and δ > 0 there is a metric with a unique optimal G'_k in which every tour costs at least k − 1 − δ times some tour of K_N. Not formalized: result 1 for larger N, and results 2 and 3 (chord bounds, exact values). Nothing here has been refereed.
