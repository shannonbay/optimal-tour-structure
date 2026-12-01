# Pairs that contain an optimal tour for every weighting

Issue #34. Let S be a connected graph on N ≥ 4 vertices. A weighting gives every edge a positive weight, and the distances are those of shortest paths in S. U(S) is the least number of pairs that contain an optimal tour for *every* weighting. By the cube theorem (`SPECIAL_METRICS.md`), U(S) is at most the number of edges of S³.

**Status.** Not refereed. Machine-checked in `lean/TourSuperclass/Universal.lean`, with standard axioms only:
- `kalmanson`: the four-point inequalities make the cyclic order an optimal tour (any pseudometric);
- `no_tour_K4`, `no_tour_K23`: if S has a model of K₄ or K₂,₃ that covers all vertices, no tour is optimal for all weightings;
- `k2_tight`: for a factor c < 3/2 (so also for optimal tours), n(n−2) ≤ 2·(number of pairs) for K₂,ₙ, which is bound (a), (b) below;
- `k2_factor`: for an integer c with c + 3 ≤ n, n² ≤ 2(c+1)·(number of pairs) + (c+1)n, which is bound (c).

In Lean a weighting is a pseudometric whose distances are lengths of walks in S (`GraphMetric`), so distances may be 0; continuity, which passes to positive weights, is on paper. Also on paper only: that outerplanar graphs satisfy the inequalities, and that a connected graph that is not outerplanar has such a model.
 The direction "outerplanar ⇒ one tour" is close to known: Kalmanson (1975) showed that his inequalities make the cyclic order optimal, and Deineko, Rudolf and Woeginger that a master tour exists exactly for Kalmanson matrices (both from abstracts and later papers). Recent preprints connect Kalmanson metrics with outer faces ([arXiv:2607.02883](https://arxiv.org/abs/2607.02883), [arXiv:2606.25827](https://arxiv.org/abs/2606.25827), seen in search extracts only). Short searches did not find the characterization. Checks: `universal.py`.

## Theorem

U(S) = N, that is, some tour is optimal for every weighting of S, if and only if S is outerplanar.

*Proof, outerplanar ⇒ one tour.* Adding edges in the plane, S is a spanning subgraph of a Hamiltonian outerplanar graph; let its boundary cycle be the order of the vertices. Take a, b, c, d in this order, and shortest paths in S from a to c and from b to d. Both run in the disc, so they share a vertex x (S is drawn without crossings). The four pieces from x give walks from a to b and c to d, and from a to d and b to c. Hence

d(a,c) + d(b,d) ≥ max( d(a,b) + d(c,d), d(a,d) + d(b,c) ).

Draw the vertices on a convex polygon in this order. If a tour has two crossing edges ac and bd, replace them by ab and cd, or by ad and bc; one of the two gives a tour. It is no heavier by the inequality, and shorter in the polygon's Euclidean length. So this ends, at a tour without crossings, which is the boundary cycle. So the boundary cycle is no heavier than any tour. ∎

The Lean proof of the second half needs no drawing. Remove the last vertex l from a tour, with neighbours p and q there. By the two inequalities, d(p,l) + d(l,q) − d(p,q) is least for p and q the previous vertex and the first one, so induction gives the bound.

*One tour ⇒ outerplanar.* Suppose S is connected and not outerplanar. Then it has a minor K₄ or K₂,₃, and as S is connected the branch sets can be chosen to cover all vertices. Suppose a tour is optimal for all positive weightings. By continuity it is optimal for non-negative ones. Give weight 0 to a spanning tree of each branch set, a large weight to all edges that are not used, and weights to the edges of the minor. The optimum is that of the minor, since points at distance 0 cost nothing. Shortcut the tour to one representative of each branch set. The cyclic order that remains weighs at most the tour, so it is optimal for the minor, whatever the weights.

A 4-cycle with unit weights on four points has only one optimal tour, the cycle itself (weight 4, the two others weigh 6).
- **K₄.** It contains three different 4-cycles; make the other two edges heavy. The order of four points would have to be all three. Contradiction.
- **K₂,₃**, with sides {u, v} and {a, b, c}. Let cu have weight 0 and cv be heavy. The rest is the 4-cycle u, a, v, b, so in the order u and v separate a from b. Likewise a from c, and b from c. But u and v leave only two arcs for three points. Contradiction. ∎

The Lean proof treats both minors at once. Add the three 4-cycle metrics. An optimal tour for all three weighs at most 12 in the sum. But it enters and leaves every branch set, and the summed distance between sets k and l is at least y_k + y_l, with y = 2 everywhere for K₄, and y = 0 at u and 2 elsewhere for K₂,₃. So it weighs at least 2·Σy = 16.

## What it means for adding edges

Let S be a connected outerplanar graph with any weights, and let the metric be its shortest paths. The boundary tour is optimal among all N(N−1)/2 pairs. So once it is known, no added pair ever helps, in any order, and the tour does not depend on the weights. For every other graph S, each tour is beaten for some weights, and then adding pairs does help some graph that contains only that tour.

## Planar graphs need almost all pairs

Let S = K₂,ₙ with sides {u, v} and n ≥ 3 *leaves*, so N = n + 2. It is planar, has treewidth 2 and 2n edges.

**Theorem.** (a) U(K₂,ₙ) ≥ n(n−1)/2 − ⌊n/2⌋.
(b) A set of pairs that contains, for every weighting of K₂,ₙ, a tour within a factor c < 3/2 of the optimum also has at least n(n−1)/2 − ⌊n/2⌋ pairs.
(c) Let c ≥ 1 be an integer. A set of pairs that contains, for every weighting, a tour within a factor c has at least n(n−c−1)/(2(c+1)) pairs.

*Proof.* Weights may be 0, by continuity. (For (a), see the end.)

(b) Let i, a, b be leaves such that neither ai nor bi is in the set. Give ua, va, ub, vb weight 1; ui weight 0 and vi weight 2; and for any other leaf j, vj weight 0 and uj weight 2. The points are then at the four places of a 4-cycle u, a, v, b with unit edges: i at u, the other leaves at v, and a and b alone. Every tour has even weight, and the optimum is 4. If a tour enters some place twice, at least 5 steps change place, so it weighs at least 6. So a tour of weight 4 visits the places in cyclic order, each in one go. Then i lies between a and b, in one go with u alone, so it is next to a or b. Without both pairs the weight is at least 6. So for a factor below 3/2 at least one of ai, bi is in the set, for all i, a, b: no leaf misses two others, so the missing pairs of leaves form a matching.

(a) Take the same weights, small positive ones in place of 0. A missing ai and bi then costs a factor close to 3/2, so no optimal tour avoids both pairs.

(c) Let I be an independent set of s ≤ n − 1 leaves in the set of pairs. Put I at u and the other leaves at v: weight 0 to that side and 1 to the other. The distance is 1 between the two sides and 0 inside, and the optimum is 2. Let P = I ∪ {u}. Inside P the only pairs are at u, so a tour has at most 2 edges inside P and crosses 2|P| − 2·2 = 2s − 2 times or more. So the factor is at least s − 1, and s ≤ c + 1. (If all n leaves are independent, apply this to n − 1 of them: then n − 2 ≤ c, so the bound claimed is below 1, and the set contains at least one pair.) Otherwise the leaves have independence number at most c + 1, and Turán's theorem gives at least n²/(2(c+1)) − n/2 pairs. ∎

**So for all weightings, planar graphs of treewidth 2 are about as bad as arbitrary metrics.** There, a guarantee of c needs at least N(N−c)/(2c) pairs, and about N²/(2(c−1)) suffice (`GOOD_START.md`). In particular U(S) is not O(N) for planar S and not O(|E(S)|): |E(K₂,ₙ)| = 2n.

| Class of S | Pairs needed for all weightings |
|---|---|
| Outerplanar | N, and only there |
| Maximum degree D | at most N·D³, exact (cube theorem) |
| Planar, treewidth 2 | Θ(N²) in the worst case, for every constant factor c |
| Arbitrary | Θ(N²) |

This is about sets chosen without looking at the weights. For one weighted planar graph, a PTAS is known (Klein; recalled, not read), and its tour has N edges.

## Excluding K₂,ₜ is not enough

K₂,ₙ suggests excluding a K₂,ₜ minor. For optimal tours this fails already at t = 4.

Let S be two wheels with b ≥ 3 rim vertices each and a common hub v, so N = 2b + 1 and S has 4b edges. It is planar. It has no K₂,₄ minor: a K₂,ₜ minor with t ≥ 2 is 2-connected, so it would lie in one wheel. There, if the hub is in neither of the two large branch sets, they are arcs of the rim, and the sets adjacent to both number at most 3 (one in each of the two gaps, and one containing the hub). If the hub is in one of them, the other is an arc, with only two other rim neighbours.

**Theorem.** U(S) ≥ b²/4.

*Proof.* Fix i and j. Give weight 1 to all rim edges, to the spokes at places i and i+1 of rim 1 and at j and j+1 of rim 2, and weight 10 to the other spokes. Opening both rims there gives a tour of weight 2(b−1) + 4 = 2b + 2. Take any tour. Rim 1, rim 2 and {v} are each left at least twice, so at least three steps go between two of them, and at most two of these are at v. So some step goes from rim 1 to rim 2. All distances are integers and at least 1, and there are 2b + 1 steps. A step from rim 1 to rim 2 weighs at least 2, with equality only for its ends in {i, i+1} and {j, j+1}. So a tour of weight 2b + 2 uses one of these four pairs. A pair serves at most four choices of (i, j), and there are b². ∎

The loss without those pairs is only 1 + 1/(2b+2), so this says nothing about constant factors.

A single wheel seems to need only rim and spokes, 2(N−1) pairs: the rim vertices satisfy the inequalities, and inserting the hub in the rim order was optimal in 3,000 random weightings (not proved).

So cut vertices are one obstacle: at a shared vertex, what each side may need multiplies. Edges between the rims do not remove it, if they are heavy: the proof is the same. `wheels` has examples with one and with three such edges.

## One tour within a constant factor

Let C be a cyclic order of the vertices of a connected graph S. A *bond* is a cut (A, B) with A and B both connected in S. Let k(C) be the largest number of steps of C across a bond, k(S) its minimum over C, and t(S) the largest t such that S has a K₂,ₜ minor. Let f(C) be the supremum, over weightings, of the length of C divided by the optimum.

**Theorem.** k(C)/2 ≤ f(C) ≤ k(C), and k(S) ≥ 2⌊t(S)/2⌋.

*Proof.* Lower bound: give weight 1 to the edges of a bond that C crosses k(C) times, and 0 to the others. Distances are 1 across and 0 inside, so the optimum is 2, and C weighs k(C). (Zero weights by continuity.)

Upper bound: let R be a minimum-weight spanning tree of S. Replacing the steps of an optimal tour by walks in S gives a connected spanning subgraph, so w(R) ≤ opt. Removing an edge e of R leaves two parts that are connected in S, a bond. So C crosses it at most k(C) times. The length of C is at most that in the tree R, which is the sum over e of w(e) times the number of steps across e's bond, so at most k(C)·w(R).

Minor: as S is connected, the branch sets of a K₂,ₜ minor can be chosen to cover S. Let U and W be the two large ones. Choose one vertex in each of the t others and number those sets in the order of C. Let A be U with the odd sets, and B be W with the even ones. This is a bond. The t chosen vertices alternate (except perhaps at the ends, if t is odd), so C crosses it at least 2⌊t/2⌋ times. ∎

So a graph with a large K₂,ₜ minor has no single tour that is good for all weightings: the factor is at least ⌊t/2⌋. This generalizes one direction of the outerplanar theorem (k = 2 there).

**Conjecture A.** k(S) is bounded by a function of t(S). Then a class of graphs has single tours (N pairs) within a constant factor for all weightings exactly when it has bounded K₂,ₜ minors. In all 992 connected graphs with 4 to 7 vertices, k ≤ 2⌊t/2⌋ + 2.

**Conjecture B.** f(C) = k(C)/2. It holds for k = 2 (outerplanar graphs), and in all samples (`bonds.py factor`). The proof above loses a factor 2 because it uses a spanning tree; an optimal closed walk would be the natural replacement.

Conjecture A holds for two wheels with a common hub (one rim, the hub, the other rim: a bond splits each rim into at most two arcs, so k ≤ 6, and local search found 4 for rims of 4 to 6). So constant factors behave differently from optimal tours, which need b²/4 pairs there.

| (t, k) | (1,2) | (2,2) | (2,4) | (3,4) | (4,4) | (4,6) | (5,6) |
|---|---|---|---|---|---|---|---|
| graphs | 67 | 169 | 21 | 366 | 219 | 86 | 64 |

*Attempts at A that failed.* (1) Order by a depth-first search. For the square of a path with the order 1, 2, 3, … the odd and even vertices form a bond crossed N times, though the graph is outerplanar. (2) It would suffice to find a spanning tree with few edges in every bond (then a depth-first traversal of the tree works). A breadth-first tree fails for the wheel, and a depth-first one for the square of a path. No rule that works for both was found. (3) Alternation along a shortest path between rails: a zigzag between two outer paths can be a shortest path and alternate, in an outerplanar graph. A structure theorem for graphs without K₂,ₜ minors (Ding; not read) may be the way.

## Which pairs are needed otherwise

`universal.py` removes pairs of the cube greedily while 250 sampled weightings keep an optimal tour. This only estimates U(S), since other weightings may need more.

| S (N = 8, spider 7) | edges | pairs of S³ | kept | at 1, 2, 3 steps |
|---|---|---|---|---|
| path, star, spider, cycle, fan, 2×4 grid (all outerplanar) | | | N | |
| wheel | 14 | 28 | 14 | 14, 0, 0 |
| 3-cube graph | 12 | 28 | 20 | 12, 8, 0 |
| K₃,₅ | 15 | 28 | 23 | 15, 8, 0 |
| K₂,₆ | 12 | 28 | 23 | 12, 11, 0 |
| theta (three paths of length 3) | 9 | 28 | 19 | 9, 10, 0 |

Pairs three steps apart were hardly ever needed (only in the spider), although the cube cannot be replaced by the square in general.

## Checks

- `converse`: all 992 connected graphs with 4 to 7 vertices. A tour optimal for all weightings with weights 1 and 1000 (for N = 7 or more than 9 edges, 150 sampled ones) exists exactly when the graph is outerplanar. Enumeration of all tours, no use of the proof.
- `outerplanar`: 400 random connected outerplanar graphs with N ≤ 10. The inequalities hold and the boundary order is optimal (Held–Karp).

- `k2n`: K₂,ₙ for 3 ≤ n ≤ 6 and all i, a, b: without ai and bi the factor is at least 1.499 with near-zero weights. And (c) on random pair sets with n ≤ 7.

- `wheels`: rims of 3, 4 (with 0, 1 and 3 joining edges) and 5: the factor without the four pairs is above 1 for all i, j (for b = 5, i = 0 and one j only). The largest K₂,ₜ minor, by brute force for N ≤ 9, is t = 2 and 3 for b = 3 and 4, and 4 and 5 with one and three joining edges. The single wheel: 3,000 random weightings with N ≤ 9.

- `bonds.py small`: t and k for all 992 connected graphs with 4 to 7 vertices, exact. `families`: upper bounds on k by local search for ladders (2), circular ladders (6), Möbius ladders, wheels, two wheels and squares of cycles (4), constant up to 13 or 14 vertices; for K₂,ₙ k = n at n = 4, 6, 8, 10; 3 × m grids 4, 4, 6. `factor`: 300 graphs, 120 weightings each. The worst ratio was exactly k/2.

## Open

- Conjectures A and B above. (#42)
- Which S need only O(N) pairs? Bounded degree suffices. K₂,ₙ does not, nor do two wheels with a common hub, which have no K₂,₄ minor. Excluding K₂,ₜ is left as a question for constant factors only. (#37)
- Formalization (#38), prior art and review (#39).
