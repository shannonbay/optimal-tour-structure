# Wheels, planar graphs with few inner vertices, bounded degree, exact U

**Status:** written by one AI agent for issue #37. Reviewed once by another AI agent (`WHEELS_REVIEW.md`), who found no fatal error; its fixes are applied. Not refereed. The tags are the author's; the scripts are in `wheels/`.

Setting as in `UNIVERSAL.md`: S connected, N vertices, positive edge weights, d = shortest paths in S.
U(S) = least number of pairs containing an optimal tour for every weighting.
Tags: **[proved]** (paper proof below, not refereed), **[exact]** (computed by an exact method, scripts here),
**[sampled]** (random/adversarial weightings, no proof), **[conjectured]**.

Scripts (all in this folder): `core.py` (metric, Held–Karp), `wheel.py` (task 1 checks), `exactu.py` (exact U).

---

## 1. Planar graphs with few vertices off the outer face

**Theorem 1 [proved].** Let S be planar, embedded so that the vertices on the outer face are R, and let I be
the other (inner) vertices. Order R as r_1 … r_n like this: choose one corner of the outer face for each vertex
of R, and take the vertices in the order of these corners along the outer facial walk. (The walk may repeat
vertices, for example at cut vertices; any such choice works.) Equivalently, r_1 … r_n is the rotation at a new
vertex z drawn in the outer face and joined once to each vertex of R; this is always possible, because the outer
face of a connected plane graph is an open disc whose boundary is traced by the facial walk.
For every weighting there is an optimal tour of the following form: the cyclic order R, with the inner
vertices placed as chains (in some order) on the steps r_i r_{i+1} of R.

*Proof.* Lemma (crossing). Let a, b, c, d be in R in this cyclic order, P a walk in S from a to c and Q a
walk from b to d. Then P and Q share a vertex. (Add z as above; the drawing stays plane and the rotation at z
is a, b, c, d. P is a walk, not necessarily a path, so take an a–c path P0 inside P. If P0 contains b or d,
Q meets it at once. Otherwise z a P0 c z is a simple closed curve, and the edges zb and zd leave z into
different sides of it. So Q, which avoids z, meets P0, at a vertex of S since the drawing is plane.)

Let T be any tour. Delete the inner vertices: what remains is a cyclic order T' of R, and every step of T'
carries a chain (possibly empty) of inner vertices. Draw R as a convex polygon in its order. While two
steps of T' cross, say steps from a to c and from b to d with a, b, c, d in this cyclic order, carrying chains
α and β, do the following. Let P be the concatenation of shortest paths a → α → c, and Q the same for b → β → d.
By the lemma they share a vertex x; say x lies on the piece of P from u to u' (consecutive in a α c, u before u')
and on the piece of Q from v to v'. Since these pieces are shortest paths,
d(u,u') = d(u,x) + d(x,u') and d(v,v') = d(v,x) + d(x,v').
Removing the two steps leaves two paths, and exactly one of the two reconnections gives a cycle.
- Reconnection {ab, cd}: new chains a … u, v … b (β's prefix reversed) and c … u', v' … d (reversed). Only the two
  joining pairs change, and d(u,v) + d(u',v') ≤ d(u,x)+d(x,v)+d(u',x)+d(x,v') = d(u,u')+d(v,v').
- Reconnection {ad, bc}: chains a … u, v' … d and b … v, u' … c; d(u,v') + d(v,u') ≤ d(u,u') + d(v,v') likewise.
(Here "a … u" means the vertices of a α c from a up to u, etc. With empty chains this is Kalmanson's
inequality d(a,c)+d(b,d) ≥ max(d(a,b)+d(c,d), d(a,d)+d(b,c)).) So the length does not increase, every vertex
is still visited once, and the Euclidean length of T' in the polygon decreases strictly. The process ends at a
T' without crossings, which is the boundary cycle R. ∎

**Corollary 1a [proved].** If k = |I|, then U(S) ≤ |R| + k|R| + k(k−1)/2 ≤ (k+1)N.
(Pairs of R, all pairs inner–outer, all pairs inner–inner.) k = 0 is the outerplanar theorem.
Pairs of R need not be edges of S. U is monotone under deleting edges: give the deleted edges a weight larger
than the total weight of the subgraph, and the metric of the subgraph is reproduced exactly. So the bound holds
for spanning subgraphs of such S as well (for them, k is the minimum over embeddings of the supergraph).

**Corollary 1b [proved]. Wheels.** For the wheel W_n (n ≥ 4 rim vertices, N = n+1), rim + spokes contain an
optimal tour for every weighting, and U(W_n) = 2n = 2(N−1).
Upper bound: Theorem 1 with I = {h}. Lower bound: every rim pair and every spoke pair is *forced* (used by all
optimal tours of some weighting):
- spoke h r_i: rim weights 1, spoke at r_i weight 1, other spokes weight 10. h has exactly one vertex at
  distance 1, so a tour costs at least 1 + 2 + (n−1) = n+2, attained (h between r_{i−1} and r_i); equality
  forces the step h r_i.
- rim pair r_i r_{i+1}: all weights 1 except the spokes at r_i and r_{i+1}, weight 10. Tours of length n+1 = N
  have all steps at distance 1, so they are Hamiltonian cycles of W_n without those two spokes; they exist
  (n ≥ 4) and all are "rim minus r_j r_{j+1} plus two spokes" with j ≠ i, so all contain r_i r_{i+1}.
(For n = 3, W_3 = K_4 and U = 6 = 2n as well.)

**Which "outerplanar plus one vertex" graphs.** Theorem 1 with k = 1 covers exactly the graphs S with a vertex h
such that S has a planar embedding with all other vertices on one face, equivalently S plus a new vertex
joined to all of S − h is planar: wheels, partial wheels (some spokes missing) with chords drawn inside the
sectors between consecutive spokes, and spanning subgraphs of these. For them U ≤ 2(N−1). (In a full wheel each
sector is a triangle, so there is no room for chords. Fans are outerplanar, so for them k = 0 and U = N.) It does not extend to all
apex-over-outerplanar graphs: two wheels with a common hub v have S − v outerplanar (two cycles) and
U ≥ b²/4 (`UNIVERSAL.md`). There Theorem 1 gives k = b+1 inner vertices (one rim and the hub), so
U ≤ (b+2)(2b+1) = O(b²), matching the lower bound up to a constant. For K₂,ₙ, k = n−2 and U ≈ n²/2,
also matching (k+1)N up to a constant 2; the finer bound |R|(k+1) + C(k,2) ≈ n²/2 matches U(K₂,ₙ) to the
leading term. So **(k+1)N is tight up to constants on both known quadratic families.**

A wheel with a chord drawn outside has k = 1 + (shorter arc); the bound is then O(N·arc).

**Checks.**
- [sampled] `wheel.py`: wheels with 3 to 9 rim vertices, 1,000 weightings each (300 for n = 9), five kinds
  (uniform, integers 1–4, {0.001, 1, 1000}, log-uniform over 6 decades, {0.001,1,2,3}); Held–Karp over all pairs
  equals the best of the n insertion tours in every case. Same for random planar graphs with all but one vertex
  on the outer face (chords inside sectors, spokes to 30–70% of the rim, and random edge deletions keeping
  connectivity), n = 4…9, 2,000 graphs × 5 weightings per n (600 for n = 9): no failure. These checks cover
  only k = 1 with the rim a simple cycle; they do not test k ≥ 2 or outer faces whose walk repeats vertices.
- [sampled, by the reviewer; script not in the repository] Random plane graphs, N = 5–9, every face tried as
  the outer face, k ≤ 3, R ordered by a random corner choice, 4 kinds of weights: 10,244 tests (5,536 with a
  non-simple outer face), 0 failures against Held–Karp. With R in a random order instead, 760 of 1,612 tests
  failed, so the test can detect failures.
- [sampled] The inner vertex can **not** always be put on a step with an end adjacent to h: for those random
  graphs this restriction lost in up to ~4% of weightings (examples printed by `wheel.py`). So all n pairs h–r
  may be needed; for the wheel they are all forced anyway.
- [sampled] Control: h joined to all of a rim *with chords drawn on the other side* (h universal over an
  outerplanar graph, not of the Theorem's form): rim + spokes fail in 9–26% of weightings, worst ratio ≈ 2.
- [exact] `exactu.py`: U(W_3..W_6) = 6, 8, 10, 12 = 2n, every one of these pairs forced (agrees with Cor. 1b).

## 2. Bounded degree

**Theorem 2 [proved]. U can be Ω(N·D).** For every b ≥ 3 and M ≥ 1 there is a planar graph with
N = M(2b+1) vertices and maximum degree D = 2b with U ≥ M(b−2)²/4 ≥ N·D/16 · (1 − O(1/b)).

*Construction.* M copies G_1 … G_M of the two-wheel graph (hub v_j, rims A_j, B_j of b vertices), with a
bridge from position 0 of B_j to position 0 of A_{j+1}. Rim vertices have degree ≤ 4, hubs 2b.

*Block lemma.* If S is made of parts joined by bridges, and T is optimal for S, then for every part G the
order T|G (T with the other vertices skipped) is optimal for G with its own metric. Proof: replace each step
of T by a shortest path; the closed walk W uses each bridge at least twice, and removing the excursions
(each leaves and re-enters G at the same bridge end) leaves a closed walk W_G in G through all of V(G).
So c(T) ≥ Σ_G opt(G) + 2Σ w(bridges), and gluing optimal tours of the parts shows equality; hence
w(W_G) = opt(G) and c(T|G) ≤ w(W_G).

*Proof of Theorem 2.* Fix j, and i, i' ∈ {1, …, b−2} (so {i,i+1} and {i',i'+1} avoid position 0, where the
bridges are). Weight G_j as in the two-wheel proof (rims 1, spokes at i, i+1 of A_j and i', i'+1 of B_j weight 1,
other spokes 10), everything else arbitrary. By the lemma and the two-wheel theorem, T|G_j contains a pair
p q with p ∈ {i,i+1} ⊂ A_j, q ∈ {i',i'+1} ⊂ B_j, d(p,q) = 2. The part of W_{G_j} between p and q has length 2,
so it is p v_j q (the only path of length 2), and as no bridge is at p, v_j or q there is no excursion in between:
p q is a step of T. A pair serves at most 4 choices of (i, i'), so P contains ≥ (b−2)²/4 pairs inside each G_j,
and these sets are disjoint. ∎

*Remark [not proved].* The reviewer notes that chains of K₂,D blocks, with the bridges at a leaf, should give
about N·D/2 instead of N·D/16 by the same block lemma. This has not been written out.

So for maximum degree D the truth lies between Ω(N·D) and N·D³ (the cube). **Not settled.**

**Failed / partial approaches to Ω(N·D^α), α > 1.**
- Replacing the poles of K₂,ₙ by bounded-degree trees with zero weights: the tour may enter a "place" at any
  of its vertices, so the forcing argument gives only O(1) pairs per leaf; with small positive tree weights the
  entry vertex is the tree neighbour, not the leaf of interest. Places of zero weight are useless for forcing in
  bounded degree: a singleton place is adjacent in the quotient to at most D places.
- Hanging more wheels on the hub (hub–hub edges) to give a rim vertex D² potential partners: the hanging
  wheels act as connectors (an excursion a → other wheel → b costs exactly d(a,h)+d(h,b) when the bridge is at
  the hub), so the counting collapses. Bridges must be away from the cheap spokes, as in Theorem 2.
- Upper bound: in the cube theorem a selected pair at distance 3 is always x, parent(x), u, y with the middle
  edge in B and y the head of an A-edge (one checks e2 ∈ A is impossible), but the trees depend on the walk,
  so this does not reduce the count below N·D³.

**Constant factors [conjectured, sketch only].** K₂,ₙ blocks give U_c ≥ about n²/(2(c+1)) per block of n+2
vertices and degree n, so U_c = Ω(N·D/c) should hold for chains of K₂,_D. The block lemma fails for factors
(a tour within c overall need not be within c on a block, and parts glued at a pole act as free connectors), so
the bridges must carry positive weight and the argument has not been written out.

## 3. Exact U(S) for small graphs

**Lemma 3 [proved].** Let Q(S) = conv{edge-multiplicity vectors of closed walks through all vertices} + R^E_+.
For positive w, opt(w) = min_{x∈Q} w·x. A set P of pairs is good (contains an optimal tour for all positive
weightings) iff for every vertex m of Q, P contains a tour that is realisable with edge multiset exactly m
(a shortcut of an Euler circuit of m). Vertices have multiplicities ≤ 2 and are minimal connected even spanning
multigraphs; each is the unique minimiser for some strictly positive w.
*Proof.* A vertex of a polyhedron with recession cone R^E_+ has a strictly positive vector in the interior of
its normal cone; for that w any optimal tour, routed along shortest paths, gives a point of Q of value w·m, which
must be m. Conversely every positive w attains its minimum at a vertex m, and a tour realisable by m costs ≤ w·m.
Multiplicities: a vertex is a unique minimiser, and removing two copies of an edge used ≥3 times keeps the walk. ∎

So U(S) = a hitting problem over finitely many families F_m, solved exactly by an ILP. `exactu.py`: enumerate
connected even spanning multiplicity vectors in {0,1,2}^E, keep minimal ones, an LP per candidate finds
w ≥ t > 0 with w·(v−m) ≥ t for all other candidates (vertex test); F_m = tours T with c_w(T) ≤ w·m + t/4 (any
other realisation has value ≥ w·m + t/2; the review notes it is in fact ≥ w·m + t); then `scipy.optimize.milp`.
Exact up to floating-point LP tolerances (integer data, gaps checked). In particular the vertex test uses a
floating-point cutoff (t ≤ 1e-7 means "not a vertex"), which is not exact in principle.
The reviewer recomputed these values with an independent exact method (a primal vertex test with integer
weights whose margins are checked exactly, then a MILP; script not in the repository): the vertex counts and
U agree for W4, W5, W6, K2,3, K2,4, K2,5, K2,6, X3, theta, two wheels b = 3, W5 + chord and the spider 3×2
(for K2,6 the MILP timed out at 24, and U = 24 follows as below).

All values [exact] unless marked. "beyond S²" = least number of pairs at distance ≥ 3 in a good set.

| S | N | E | vertices of Q | U(S) | U by distance (one optimum) | forced pairs | S² alone good | beyond S² | UNIVERSAL.md estimate |
|---|---|---|---|---|---|---|---|---|---|
| path P5 | 5 | 4 | 1 | 5 | 3,1,1 | 2 | yes | 0 | |
| cycle C6, fan F6 | 6 | 6, 9 | 7, 129 | 6 | all edges | 6 | yes | 0 | N |
| K4 = W3 | 4 | 6 | 31 | 6 | 6 | 6 | yes | 0 | |
| W4, W5, W6 | 5, 6, 7 | 8, 10, 12 | 99, 311, 976 | 8, 10, 12 = 2(N−1) | edges only | all | yes | 0 | 14 for W7 |
| K2,3 / K2,4 / K2,5 | 5/6/7 | 6/8/10 | 18/56/160 | 8 / 12 / 18 | edges + C(n,2)−⌊n/2⌋ leaf pairs | 6/8/10 (edges) | yes | 0 | |
| K2,6 | 8 | 12 | 432 | 24 (*) | 12 + 12 | 12 | yes | 0 | 23 (**) |
| prism C3×K2 | 6 | 9 | 155 | 12 | 9, 3 | 9 | yes | 0 | |
| K3,3 | 6 | 9 | 159 | 9 | 9 (edges only) | 9 | yes | 0 | |
| crossed ladder X3 | 6 | 8 | 56 | 12 | 8, 4 | 8 | yes | 0 | |
| W5 + chord (= h + C5 with chord) | 6 | 11 | 604 | 13 | 11, 2 | 11 | yes | 0 | |
| W6 + chord r0r2 / r0r3 | 7 | 13 | 1892 / 1877 | 16 / 17 | 13 + 3 / 13 + 4 | 13 | yes | 0 | |
| two wheels, b = 3 | 7 | 12 | 961 | 14 | 10, 4 | 6 | yes | 0 | |
| spider, 3 legs of 2 | 7 | 6 | 1 | 7 | 3, 3, 1 | 3 | **no** | 1 | |
| theta (3 paths of length 3) | 8 | 9 | 36 | 16 | 9, 4, 3 (another optimum uses none at 3) | 9 | yes | 0 | 19 |
| 3-cube Q3 | 8 | 12 | 804 | 20 | 12, 8 | 12 | yes | 0 | 20 |
| 3×3 grid | 9 | 12 | 364 | 16 | 12, 4 | 12 | yes | 0 | |

(*) The ILP for K2,6 did not finish in 100 s (dual bound 14). U = 24 holds anyway: ≥ 24 by UNIVERSAL (a) plus the
12 forced edges, and the explicit set "edges + all leaf pairs except a perfect matching" (24 pairs) was checked
good against all 240 reduced families exactly; removing one more leaf pair fails.
(**) The greedy estimate 23 in `UNIVERSAL.md` is *below* the proved lower bound 24, because 250 sampled weightings
miss some vertices of Q; the estimates there are neither upper nor lower bounds. The theta estimate 19 is above
the exact 16 (greedy removal is not optimal).

**K2,n.** Lower bound [proved, from the review]: U(K2,n) ≥ 2n + n(n−1)/2 − ⌊n/2⌋ for every n. Every edge u–a
(u a pole, a a leaf) is forced: take w(v–x) = ε for leaves x ≠ a, w(u–x) = 1 for all leaves x, and w(v–a) heavy.
A tour with a between two vertices of {v, other leaves} costs ≥ 6, and one with a next to u costs 4 + O(ε)
(Held–Karp for n = 6, 7, 8: 4.01 against 6.01). With UNIVERSAL bound (a) this gives the lower bound.
**Conjecture [exact for n ≤ 6].** U(K2,n) = 2n + n(n−1)/2 − ⌊n/2⌋, i.e. UNIVERSAL bound (a) is exact. Only the
upper bound is open: it would follow if "edges + leaf pairs − a maximum matching" is good for every n.
**Observation [exact, small].** Wheel plus one chord: U = E + 2, E + 3, E + 4 in the three cases; whether
W_{2b} plus a diameter chord needs ω(N) pairs is open (Theorem 1 only gives O(b·N); the two-wheel argument
fails because the contracted chord and the hub act as two connectors).

**Forced pairs.** In every graph above except the path, the spider and the two wheels, all edges of S are forced (two wheels b = 3: only 6 of 12; edges at a cut vertex can be replaced). For the wheels every pair of the optimal P is forced.

**Square plus few 3-step pairs [proved + exact].** Not always O(1): for the spider with t legs of length 2
(a tree, so U = N), the only vertex of Q is the doubled tree, an optimal tour keeps every leg contiguous, and
each of the t legs has a leaf end; only the gap containing the centre can take two leaf ends within distance 2,
so at least ⌈(t−2)/2⌉ pairs at distance ≥ 3 are needed (t−2 if only pairs of the cube are allowed). This is
still O(N). In all the small graphs computed, apart from the spider, the square of S alone is good.

## Summary of status
- Proved: Theorem 1 (planar, all but k vertices on one face ⇒ an optimal tour is the outer order with chains),
  U ≤ (k+1)N; U(W_n) = 2(N−1) exactly with rim+spokes; Theorem 2 (U = Ω(N·D) in bounded degree D);
  Lemma 3 (exact characterization of U as a hitting problem over vertices of the graphical TSP polyhedron);
  spider needs Ω(N) pairs beyond the square; U(K2,n) ≥ 2n + C(n,2) − ⌊n/2⌋ for every n.
- Computed exactly: the table above.
- Sampled: Theorem 1 checks (no failures, including the reviewer's for k ≤ 3 and non-simple outer faces), the
  insertion restriction failing, the control family failing.
- Conjectured / open: the upper bound for U(K2,n); N·D² or N·D as the right order for degree D (chains of K₂,D
  blocks may give about N·D/2); U_c = Ω(N·D/c).
