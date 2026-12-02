# Pairs that contain an optimal tour for every weighting

Issue #34. Let S be a connected graph on N ≥ 4 vertices. A weighting gives every edge a positive weight, and the distances are those of shortest paths in S. U(S) is the least number of pairs that contain an optimal tour for *every* weighting. By the cube theorem (`SPECIAL_METRICS.md`), U(S) is at most the number of edges of S³.

**Status.** Not refereed. Machine-checked in `lean/TourSuperclass/Universal.lean`, with standard axioms only:
- `kalmanson`: the four-point inequalities make the cyclic order an optimal tour (any pseudometric);
- `no_tour_K4`, `no_tour_K23`: if S has a model of K₄ or K₂,₃ that covers all vertices, no tour is optimal for all weightings;
- `k2_tight`: for a factor c < 3/2 (so also for optimal tours), n(n−2) ≤ 2·(number of pairs) for K₂,ₙ, which is bound (a), (b) below;
- `k2_factor`: for an integer c with c + 3 ≤ n, n² ≤ 2(c+1)·(number of pairs) + (c+1)n, which is bound (c).

In `lean/TourSuperclass/Bonds.lean`, also with standard axioms only: `bond_lower` and, in `lean/TourSuperclass/Half.lean`, `bond_half` (together f(C) = k(C)/2; the claim is `dom_closed_walk`), `cross_K2` and `cross_XL` (with a covering model of K₂,ₜ or X_m, every tour crosses some bond at least t − 1 or m times), and `no_good_tour_K2`, `no_good_tour_XL` (so for some weighting it has length at least t − 1 or m, while some tour has length at most 2). That the minors must be bounded is therefore machine-checked; that this suffices is machine-checked **given a structure result of Ding**, which is a hypothesis (`DingStructure`) and not proved here. The characterization is `one_tour_iff` in `Sufficient.lean`; its parts are `kLe_of_blocks` (`Blocks.lean`), `twoSum_kLe`, `twoSum_model₀`, `twoSum_model` (`TwoSum.lean`), `typeOne_cross` (`TypeOne.lean`) and `augment_kLe` (`Augment.lean`). `SufficientExamples.lean` has small instances of the definitions.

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

A single wheel needs exactly rim and spokes, 2(N−1) pairs: proved on paper in `WHEELS.md` (reviewed once, `WHEELS_REVIEW.md`), which also gives U ≤ (k+1)N for planar graphs with k vertices off the outer face.

So cut vertices are one obstacle: at a shared vertex, what each side may need multiplies. Edges between the rims do not remove it, if they are heavy: the proof is the same. `wheels` has examples with one and with three such edges.

## One tour within a constant factor

Let C be a cyclic order of the vertices of a connected graph S. A *bond* is a cut (A, B) with A and B both connected in S. Let k(C) be the largest number of steps of C across a bond, k(S) its minimum over C, and t(S) the largest t such that S has a K₂,ₜ minor. Let f(C) be the supremum, over weightings, of the length of C divided by the optimum.

**Theorem.** f(C) = k(C)/2, and k(S) ≥ 2⌊t(S)/2⌋.

*Proof.* Lower bound: give weight 1 to the edges of a bond that C crosses k(C) times, and 0 to the others. Distances are 1 across and 0 inside, so the optimum is 2, and C weighs k(C). (Zero weights by continuity.)

Upper bound: replacing the steps of an optimal tour by walks in S gives a closed walk W of weight opt through all vertices.

*Claim.* There are bonds A with masses λ_A ≥ 0 of total at most w(W)/2, such that d(x, y) ≤ Σ λ_A over the bonds that separate x and y, for all x, y.

Then the length of C is at most Σ λ_A·(steps of C across A) ≤ k(C)·w(W)/2.

*Proof of the claim.* Build W from *ears*. Start with one vertex and no bonds. Let X be the set of vertices so far. An ear is a path p = v₀, v₁, …, v_r, v_{r+1} = q in S with p, q ∈ X (possibly p = q) and new, different vertices in between. Let s_i be the length from p to v_i, and L the whole length.
- Extend each bond on X: v_i goes to the side of p if s_i ≤ L/2, and to the side of q otherwise. Both sides stay connected.
- Add the intervals of inner vertices cut out by two antipodal points of the circle of length L, with total mass L/2. Both sides are connected, the outer one through X.

The intervals separate v_i and v_j by min(|s_i − s_j|, L − |s_i − s_j|), and v_i from X by min(s_i, L − s_i), which is the length to its nearer end. If x ∈ X and e is the end nearer to v_i, then v_i and x are separated by at least d(v_i, e) + d(e, x). For v_i and v_j with the same nearer end, the two points are in the same half, and |s_i − s_j| ≤ L/2 suffices. With different ones, either |s_i − s_j| suffices, or L − |s_i − s_j| is the sum of the lengths to the nearer ends p and q, and the old bonds add d(p, q). So the claim continues to hold, with L/2 added to the mass.

Every closed walk is made of ears of the same total length: cut the walk at inner visits to X, and if an inner vertex repeats, take the loop between its visits out and add it afterwards. ∎ (claim)

Minor: as S is connected, the branch sets of a K₂,ₜ minor can be chosen to cover S. Let U and W be the two large ones. Choose one vertex in each of the t others and number those sets in the order of C. Let A be U with the odd sets, and B be W with the even ones. This is a bond. The t chosen vertices alternate (except perhaps at the ends, if t is odd), so C crosses it at least 2⌊t/2⌋ times. ∎

So a graph with a large K₂,ₜ minor has no single tour that is good for all weightings: the factor is at least ⌊t/2⌋. This generalizes one direction of the outerplanar theorem (k = 2 there).

An earlier version conjectured that k(S) is bounded by a function of t(S). In all 992 connected graphs with 4 to 7 vertices k ≤ 2⌊t/2⌋ + 2, but **the conjecture is false**; see the next section.

An earlier version had only f(C) ≤ k(C), from a spanning tree, and conjectured f(C) = k(C)/2. The claim holds for every closed walk, so for every 2-edge-connected graph, and needs no parity.

For two wheels with a common hub, k ≤ 4 in the order rim, hub, other rim: one side of a bond avoids the hub, so it is an arc of one rim. So constant factors behave differently from optimal tours, which need b²/4 pairs there.

| (t, k) | (1,2) | (2,2) | (2,4) | (3,4) | (4,4) | (4,6) | (5,6) |
|---|---|---|---|---|---|---|---|
| graphs | 67 | 169 | 21 | 366 | 219 | 86 | 64 |

*Attempts at the false conjecture.* Depth-first orders, spanning trees with few edges in every bond (breadth-first fails for the wheel, depth-first for the square of a path), and alternation along a shortest path all failed. Now we know why.

## Which graphs have one good tour

Let X_m, the *crossed ladder*, have columns {v_i, w_i} for 1 ≤ i ≤ m and all four edges between consecutive columns.

**X_m has no K₂,₅ minor, and k(X_m) ≥ m.** X_m is a spanning subgraph of a type-I graph of Ding (the cycle v₁ … v_m w_m … w₁ with the crossing chords), and those have no K₂,₅ minor ([arXiv:1702.01355](https://arxiv.org/abs/1702.01355), Lemma 6.1, read). Any choice of one vertex in each column is connected, and so is its complement, so it is a bond. For a random choice, two vertices in different columns are separated with probability 1/2, and two in one column always. So any order crosses some such bond at least N/2 = m times. Every single tour is worse than optimal by a factor at least m/2 for some weighting.

**Theorem.** For a class of connected graphs, the following are equivalent.
1. There is a constant c such that every S in the class has one tour within a factor c of optimal for every weighting.
2. k(S) is bounded on the class.
3. For some t and m, no S in the class has a K₂,ₜ or an X_m minor.

*Proof.* 1 ⇔ 2 is the theorem above. 2 ⇒ 3: k(S) ≥ k(H) for every minor H of a connected S, by a covering model and one vertex from each branch set (a bond of H gives a bond of S). And k(K₂,ₜ) ≥ 2⌊t/2⌋, k(X_m) ≥ m.

3 ⇒ 2 uses the following result of Ding (arXiv:1702.01355). A *proper* 2-sum is one whose parts are all 2-connected with at least 4 vertices.

**Hypothesis** (`DingStructure`). For every n there is an m such that every 2-connected graph without a K₂,ₙ minor is built in at most m rounds of proper 2-sums from 2-connected graphs, each of which is a type-I graph or an augmentation of a graph with at most m vertices. In each round the graph built so far is the central one, and the others are type-I graphs or augmentations.

This is what his proof gives (Section 2 and the statement of his Theorem 5.1), and is more than his Theorem 1.5 says: there the parts need not be 2-connected or have 4 vertices. The difference matters. An earlier version of this proof used that all parts are minors of S. That does not follow from Theorem 1.5, and Lemma 2.4 there, which says so, is false as stated: the 2-sum of two triangles is K₂, and that of a triangle and a 4-cycle is a triangle. For proper 2-sums it is true. See `DING_AUDIT.md`, which also has a paper proof from the literal Theorem 1.5 (not reviewed), and `DING_57.md` for Lemma 5.7, on which Theorem 5.1 depends: two claims in its proof fail in explicit examples, and there is a paper repair with other constants, reviewed once by an AI agent with one step unclear. A proof of 3 ⇒ 2 that does not use Ding's structure theorem is in `DIRECT.md` (reviewed once, no fatal error found; not formalized).

(i) *Blocks.* k(S) is the maximum over the blocks of S. A bond of S separates vertices of only one block, and all that hangs on a vertex of it is on the side of that vertex. Order a block and put next to each of its cut vertices, recursively, what hangs there, as an interval. (Bridges have k = 2.)

(ii) *2-sums.* Let G be the 2-sum of G₀ with G₁, …, G_s over vertices z₁, …, z_s of degree 2 in G₀, where z_i has the neighbours x_i, y_i. Let k(G₀) ≤ κ and k(G_i) ≤ κ for all i. Order G₀ and replace each z_i by the vertices of G_i without x_i, y_i and z_i', in the cyclic order of G_i cut open at z_i'. (Cut open elsewhere, the first bound below fails by 2.) Take a bond (A, B) of G.
- If x_i and y_i are both in A, then B lies within G_i or outside it. In the first case it gives a bond of G_i (z_i' joins x_i and y_i) and only that interval is crossed, at most κ times. Otherwise the whole interval is in A.
- If x_i ∈ A and y_i ∈ B, both A and B meet the two sides in connected sets, and the interval is crossed at most κ times, and at most once more at each end. Apart from at most t − 1 of them, this does not happen: the z_i with x_i and y_i on different sides, together with A and B in G₀ without these z_i, form a K₂,ₛ minor of G₀.

So the order is crossed at most κ + (t−1)(κ+2) times. (The Lean proof has tκ: put z_i' on the side of x_i, and the interval with its two ends is crossed at most κ times.) The K₂,ₛ minor of G₀ is one of G, as G₀ is a minor of G. The number of rounds is bounded, so k is bounded.

(iii) *Type-I graphs.* H has a Hamiltonian cycle C. Every chord crosses at most one other, and if ab and cd cross, then ac, bd or ad, bc are edges of C. Let (A, B) be a partition with p and q components, crossed 2r times by C. Call a crossing pair *used* if one chord is inside A and the other inside B, and let F be the set of used pairs. Then

|F| ≥ r + 1 − p − q.

(Delete the B-chord of every used pair. Of two crossing chords inside A delete one; the edges of C keep their ends connected. What is left inside A and inside B is drawn without crossings. For two families of blocks on 2r alternating arcs that do not cross, the numbers of blocks add up to at least r + 1.)

Cut every used pair ab, cd between its two steps of C. This divides H into |F| + 1 regions, which form a tree. A region with d used pairs at it has one A- and one B-vertex from each, so it alternates at least d times. By the same inequality its components in A and B number at least max(2, ⌈d/2⌉ + 1). A used pair joins at most two pairs of components. So p + q ≥ 2 + Σ_{d ≥ 3} (⌈d/2⌉ − 1), and the tree has at most 2 + 2(p + q − 2) leaves. So if |F| is large and p + q bounded, the tree has a long path. The used pairs on it are parallel, and contracting the two paths of C between consecutive ones gives a crossed ladder with one more column than there are pairs. Hence |F|, and so r, is bounded in terms of m, p and q. For a bond p = q = 1, so the tree is a path, all used pairs are parallel, and with m columns in the largest crossed ladder minor |F| ≤ m − 1 and C is crossed at most 2(|F| + 1) ≤ 2m times.

For n = 4, where all four steps may lie between the ends of the one used pair, "its two steps" has to be read as a choice of one of the two ways to cut.

The Lean proof of (iii) is different, and has the bound ℓ(m) + 4 for L = p + q, with ℓ(0) = 0 and ℓ(r+1) = (2L+1)(ℓ(r)+2) + 2L, exponential in m. For n ≥ 5 a used pair a b, (a+1) (b+1) cuts off an interval that only four edges leave, and such intervals are equal, apart or nested. Take out the maximal intervals inside one. The components of what remains do not alternate as x y x y, since that would give another used pair, so L labels change at most 2L times, which also bounds the number of intervals taken out. Nested intervals form a crossed ladder, so the depth is bounded. The bound 2m for bonds is on paper only.

(iv) *Augmentations.* A bounded number of vertices, and a bounded number of fans and strips attached at 3 or 4 corners. Order the bounded part and then the inside of each fan or strip along its reference cycle. A bond meets a piece in parts with at most 4 components each (each contains a corner, unless one side lies inside the piece). By (iii) with p, q ≤ 4 each piece is crossed a bounded number of times: the edges of C that a strip lacks only reduce the number of components when added. An earlier version did not show that the strip with these edges has no long crossed ladder. If it has an X_{3m} minor, divide the columns into three blocks of m. The columns of a and c lie in at most two of them, so the third gives an X_m minor without the edges ab and cd, and it extends to a covering model in the connected graph G. There are at most as many pieces as vertices in the bounded part, since corners that are not centers are distinct. ∎

This is the exact dividing line for one tour. Outerplanar graphs are the case of factor 1.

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

The exact values, from `WHEELS.md` (a hitting-set computation, recomputed by the reviewer), differ: U(K₂,₆) = 24, above the estimate, since sampled weightings missed some, and U = 16 for the theta graph, below it, since greedy removal is not optimal. The wheel needs exactly 2(N − 1) = 14, its rim and spokes (proof in `WHEELS.md`).

Pairs three steps apart were hardly ever needed (only in the spider), although the cube cannot be replaced by the square in general.

## Checks

- `converse`: all 992 connected graphs with 4 to 7 vertices. A tour optimal for all weightings with weights 1 and 1000 (for N = 7 or more than 9 edges, 150 sampled ones) exists exactly when the graph is outerplanar. Enumeration of all tours, no use of the proof.
- `outerplanar`: 400 random connected outerplanar graphs with N ≤ 10. The inequalities hold and the boundary order is optimal (Held–Karp).

- `k2n`: K₂,ₙ for 3 ≤ n ≤ 6 and all i, a, b: without ai and bi the factor is at least 1.499 with near-zero weights. And (c) on random pair sets with n ≤ 7.

- `wheels`: rims of 3, 4 (with 0, 1 and 3 joining edges) and 5: the factor without the four pairs is above 1 for all i, j (for b = 5, i = 0 and one j only). The largest K₂,ₜ minor, by brute force for N ≤ 9, is t = 2 and 3 for b = 3 and 4, and 4 and 5 with one and three joining edges. The single wheel: 3,000 random weightings with N ≤ 9.

- `bonds.py small`: t and k for all 992 connected graphs with 4 to 7 vertices, exact. `families`: upper bounds on k by local search for ladders (2), circular ladders (6), Möbius ladders, wheels, two wheels and squares of cycles (4), constant up to 13 or 14 vertices; for K₂,ₙ k = n at n = 4, 6, 8, 10; 3 × m grids 4, 4, 6. `factor`: 300 graphs, 120 weightings each. The worst ratio was exactly k/2. `crossed`: t = 4 for X₃ and X₄ (brute force), the bond argument checked on 200 random orders for m ≤ 8; local search finds k ≤ 6, 8, 10, 10 for m = 5, 6, 7, 8 (k = 6 exactly for m = 4). `type1`: the inequality of (iii) on 3,000 partitions of random type-I graphs with up to 14 vertices.

- `one_tour.py`: every step of (i) to (iv), with the intermediate claims asserted. Blocks: 400 graphs, 6,955 bonds. 2-sums: 500 with up to three parts and arbitrary orders, 23,311 bonds. Type-I: 700 random graphs with N ≤ 12 (46,623 bonds, with the X_{|F|+1} model built and checked), 41,244 other partitions, and the zigzag bonds of crossed ladders with 3 to 8 columns. Strips and fans: 500 glued to small graphs, 50,604 bonds. Ding's theorem itself is not tested.

- `half.py`, before the proof was found and independent of it: the least load of routing C in W, exactly by LP, for 57,756 pairs of an even multigraph with at most 9 vertices and an order C, never above k/2; and the least total mass of dominating bonds for 128,425 weighted even graphs, never above w/2.

## Open

- A good bound for k(S) in terms of t and m; the proof is far from the data.
- Crossed ladders have maximum degree 4, so O(N) pairs contain an optimal tour for all weightings, although no single tour is good. What is the dividing line for O(N) pairs and a constant factor? (#37)
- Which S need only O(N) pairs? Bounded degree suffices. K₂,ₙ does not, nor do two wheels with a common hub, which have no K₂,₄ minor. Excluding K₂,ₜ is left as a question for constant factors only. (#37)
- Formalization (#38), prior art and review (#39).
