# Pools with many hubs, Conjecture P, and the role of D

**Status:** written by one AI agent for issue #37, continues `POOLS.md`. Reviewed once by another AI agent (`POOLS2_REVIEW.md`).

**After review.** Block Lemma′, Theorem G′ (the factor does not depend on D), Lemma R and Lemma K4 were found correct. **Theorem R has a gap:** Ding's 2-sums (`TwoSum` in Lean) glue at degree-2 vertices z_i, z′_i that are deleted, not along an edge, so Lemma R needs pools with those vertices suppressed. For satellites this is easy; for the central graph the reviewer gives a fix (rename z_i to the proxy p_i), with extra load at most Δ₀ per region and per split child. So the reduction (given Ding) stands, but the bound k ≤ k_p + m·t(k_p + 4) + 4 below is **not proved**: the congestion also depends on Δ_p. The augmentation step is a sketch; the review lists what it needs (a 4-terminal tree splitting, pools of a piece with virtual corner edges at congestion 2k, corner pairs for missing edges). What remains open, given Ding and that step, is pools for **type-I graphs**, not all graphs whose 3-connected torsos have at most 4 vertices. The author's scripts test only W = T (k = 1); the reviewer's tests use arbitrary pools. Scripts in `pools/` (`block2.py`, `round.py`, `strip.py`). Note: `POOLS.md` claims only augmentations whose non-core vertices have bounded degree, so the zigzag strip below shows that this condition is needed, not that `POOLS.md` is wrong. Marks: **[P]** proved on paper here, **[T]** tested by a script in this folder,
**[C]** conjecture, **[S]** sketch (argument outlined, details not written). Notation as in `POOLS.md`
(pool, T-congestion, Theorem A, Pool Lemma, Block Lemma, Theorem G). "Heavy" = degree > D in the block.

## 1. The dependence on D is not needed (question 2) [P, T]

**Block Lemma′.** If every block B of a connected S has a pool P_B of degree ≤ Δ and congestion ≤ k, then S has a
pool of degree ≤ 2Δ + 2 and congestion ≤ k + 4.

*Construction.* Root the block tree; non-root B has parent cut vertex v_B and a fixed proxy p_B ∈ B − v_B.
Pool P: for each B, the pairs of P_B not at v_B; for each non-root B, **all pairs among N_{P_B}(v_B)**; at each cut
vertex v with child blocks B_1, …, B_r (fixed order) the pairs (v, p_{B_1}), (p_{B_i}, p_{B_{i+1}}).
Given T, T∩B is a spanning tree of B; take W_B ⊆ P_B. Let z_1, …, z_r be the W_B-neighbours of v_B in DFS preorder of
T∩B from v_B. W = ⋃_B (W_B − v_B + z_1z_2 + … + z_{r−1}z_r) (root block: W_B itself) ∪ cut-vertex chains.

*Proof.* W_B − v_B has r components, each with exactly one z_i, so the z-chain makes a spanning tree of B − v_B;
the cut-vertex chains attach the child parts: W is a spanning tree inside P. A T-edge f lies in one block B. Load on
f: ≤ k from W_B − v_B; ≤ 2 from the z-chain (in preorder the z's below f form an interval); ≤ 2 from the two chain
pairs at p_B (their T-paths meet B only on path(p_B, v_B)); chain pairs at cut vertices v ≠ v_B of B have T-paths
in the child blocks. Degree: a vertex has pairs only in its top block (≤ Δ), among N_{P_B}(v_B) (≤ Δ − 1), as a proxy
(≤ 2) and as a cut vertex (1). ∎

**Theorem G′.** In Theorem G replace the Block Lemma by Block Lemma′: the factor becomes
**c = 2(k_B + 4)** with k_B ≤ t + 2m − 2 + (t−1)m(m−1) (m ≥ 2; k_B ≤ t + 1 for m = 1, k_B = 1 for m = 0),
**independent of D**; the pairs number ≤ NΔ³/2 with Δ ≤ 2·max(D+m, m+(t−1)m²) + 2 (so their count depends on D,
as it must: for m = 0 this is just bounded degree D). The D in the old factor came only from the Block Lemma's
renaming of v_B. Answer to question 2: **not needed.**

Checks (`block2.py`) [T]: the reviewer's wheel with n rim vertices and a pendant edge at the hub, hub-star tree:
congestion 2 for n = 5…80 (old construction: n). 150 random block graphs (wheels with the cut vertex as hub or on
the rim, fans, cycles, K₄, bridges; up to 25 blocks), 6 trees each (random and hub-star biased), P_B = E(B):
W is a spanning tree in the pool, congestion ≤ 4 (bound 5), max deg(P)/Δ = 1.05 (bound ≈ 2).

## 2. One round of 2-sums [P, T]

**Lemma R (one round).** Let G_0 be a graph with edges e_i = x_iy_i (i = 1…s, repetitions allowed), and G_i
2-connected graphs with ≥ 3 vertices containing e_i, with V(G_i) ∩ V(G_0) = {x_i, y_i} and interiors
I_i = V(G_i) − {x_i,y_i} pairwise disjoint. Let S = G_0 ∪ ⋃G_i with any subset of the e_i deleted, S connected and
without a K₂,ₜ minor. If G_0 has a pool (Δ_0, k_0) and every G_i a pool (Δ_1, k_1), then S has a pool with
degree ≤ max(Δ_0 + 1, 3Δ_1 + 1) and congestion ≤ k_0 + k_1 + 4 + (t−1)(k_1 + 4). More precisely, with J as below:
- T-edges in G_0: ≤ k_0 + J(k_1 + 4),
- T-edges in a child region: ≤ k_1 + 4 + k_0 + J(k_1 + 4), with J ≤ t − 1.

*Construction.* Child i is *closed* if the T-path π_i between x_i, y_i has length ≥ 2 and all inner vertices in I_i,
else *open*. T_0 = T[V(G_0)] + {e_i : i closed}: a spanning tree of G_0 (closed regions are trees through x_i, y_i,
open ones are two trees hanging at x_i and y_i). T_i = T[I_i ∪ {x_i,y_i}] − e_i, plus e_i if open: a spanning tree of
G_i. Take W_0 ⊆ P_0, W_i ⊆ P_i. Pool: P_0; P_i restricted to I_i; all pairs among (N_{P_i}(x_i) ∪ N_{P_i}(y_i)) ∩ I_i;
anchor chains: every child is anchored at x_i with a fixed proxy p_i ∈ I_i, and at each vertex v the children
anchored there are chained (v, p_{i_1}), (p_{i_1}, p_{i_2}), … in a fixed order.
U = W_0 ∪ ⋃_i [(W_i − x_i − y_i) ∪ DFS-chain of Z_i] ∪ anchor chains, where Z_i = W_i-neighbours of x_i, y_i in I_i,
ordered by preorder of T_i from x_i. U is connected and inside the pool; W = any spanning tree of U.

*Proof of the load bound.* For a T-edge g with fundamental cut (A,B) let J = set of open children with x_j, y_j on
different sides. (a) g in G_0: W_0-edges have T-paths = T_0-paths with closed e_j expanded inside I_j, so ≤ k_0.
A W_j-edge (or chain edge) reaches g only through e_j with j open, i.e. j ∈ J: ≤ k_1 + 2 each (k_1 from W_j's load
on e_j in T_j, 2 from the chain). Anchor chains: a child not in J lies with its proxy on the side of its anchor
(closed children are not split since g is outside their regions), so the chain at v changes side only around
proxies of children in J: ≤ 2|J|. (b) g in region i: W_i − x_i − y_i ≤ k_1, chain_i ≤ 2, the two anchor pairs at
p_i ≤ 2; if i is closed and g ∈ π_i, also the edges that pass through π_i from outside: W_0-edges using e_i (≤ k_0)
and j ∈ J as in (a). (c) **|J| ≤ t − 1**: with A′ = A − ⋃_{j∈J} I_j and B′ likewise, A′ and B′ stay connected (A meets
I_j only through x_j, since y_j ∈ B) and contain x_j resp. y_j; a component of S[I_j] (adjacent to x_j and y_j, by
2-connectivity of G_j) gives a middle; these are disjoint, so K₂,|J|. ∎

Degree: a G_0-vertex gains one anchor pair; an interior vertex has ≤ Δ_1 + (2Δ_1 − 1) + 2.

Checks (`round.py`) [T]: 24 instances (G_0 a wheel with crossed ladders on the spokes and fans on the rim; G_0 a
crossed ladder with wheels on the columns and fans on edges; G_0 a fan with crossed ladders and wheels on all
edges), N up to 173, up to 28 children, random half of the virtual edges deleted, 6 trees each (random, hub-star):
U connected and in the pool, degree bounds, and the per-edge inequalities with the measured J held in all 144
cases (max load 12, max J 8; J is measured because these test graphs are not checked for K₂,ₜ).

**Consequence (Theorem R) [P, given DingStructure].** Iterating Lemma R over Ding's m rounds (the central graph
G^{(j−1)} is G_0, the satellites are the G_i; all are minors of S because the sums are proper): if every
K₂,ₜ-free type-I graph and every K₂,ₜ-free augmentation has a pool (Δ_p, k_p), then every K₂,ₜ-free S has a pool
with k ≤ k_p + m·t(k_p + 4) + 4 (additive per round, the +4 from Block Lemma′) and Δ ≤ 2·3^m(Δ_p + 1) + 2.
So, given Ding, **Conjecture P reduces to type-I graphs and augmentations**; the 2-sum obstacle of POOLS.md failed
approach 1 disappears when the depth is bounded, because the loss per round is additive.

**Augmentations [S].** By the definition (`Augment.lean`: `Augmentation`, `Piece`) there are at most |Q| ≤ m
pieces (non-centre corners are distinct), each glued at ≤ 4 corners of a base of ≤ m vertices. Gluing a bounded
number of pieces with bounded-size attachment sets costs O(m) in congestion in the same way as Lemma R (pool of
piece + virtual edges among its corners; T∩piece has ≤ 4 components). So augmentations reduce to pools for their
pieces (fans: one heavy vertex, Theorem G′ with m = 1; strips: type-I graphs).

**Correction to POOLS.md's coverage list [P].** Theorem G does *not* cover augmentations in general, as the reviewer
suspected: a strip (two paths with chords between them) can have unboundedly many heavy vertices. Example: the
zigzag strip of §4 is a single strip piece with four corners. Theorem G covers augmentations whose strips have
boundedly many vertices of degree > D.

## 3. Type-I graphs are 2-sums of K₄'s and cycles [P]

**Lemma K4.** Every 3-connected type-I graph is K₄. Every 2-separation {u,v} of a type-I graph splits its reference
cycle C into the two arcs, and each side plus uv is again type-I with the induced cyclic order. Hence in the Tutte
decomposition of a 2-connected type-I graph every 3-connected torso is K₄; the others are cycles and bonds.

*Proof.* A chord that crosses no chord is a 2-cut (both arcs are nonempty). If chords ab, cd cross with ac, bd ∈ C
(cyclic order a, c, …, b, d), a chord from the open arc (c, b) to outside [c, b] crosses cd (if it ends at a), ab
(if at d) or both; each of ab, cd already crosses the other, so no such chord exists and {c, b} separates (c, b)
unless it is empty; likewise (d, a). So a 3-connected type-I graph has n = 4 and is the 4-cycle with both
diagonals. For a 2-separation, C − {u, v} has two arcs, each inside one side. Chords, crossings and the
consecutive-ends condition restrict to a side, with uv closing its cycle. ∎

So, given Ding, **the open case is: pools for K₂,ₜ-free graphs whose 3-connected Tutte torsos have ≤ 4 vertices**
(containing type-I graphs and strips), where the 2-sum depth is unbounded. Hubs are then vertices lying in many
torsos; long crossed ladders are long chains of K₄ torsos.

## 4. Experiments on the hard case [T]

`strip.py`: zigzag strip (paths p, q; units of L = 4; even units hub p_s joined to q_s…q_{s+4}, odd units hub on
q; a crossing pair between units). Type-I, so no K₂,₅ minor (Ding, Lemma 6.1); it has U hubs and an X_U minor
(contract unit segments), S − H connected. Theorem G construction (`theoremG.build_W`) and a Kruskal variant:
U = 4, 8, 16, 32 (N up to 320), 9 trees each (random, hub-star), plus a hill-climb over trees (150 / 60 swaps for
U ≤ 16): max congestion **4** (build_W) and 4–5 (Kruskal), not growing. With `ffx` (5–6 up to N = 265, POOLS.md)
this is evidence for Conjecture P on type-I graphs, not a proof. No counterexample found.

## 5. Conjectures

- **[C] Conjecture P** (unchanged), now reduced (given Ding) to §3's class.
- **[C] P for type-I graphs:** the Theorem G pool (light edges, one pair per hub and component of B − H,
  heavy–heavy edges) has congestion bounded in t for type-I graphs, for D large enough. Consistent with §4.
- **[C] Linear neighbourhoods.** In a 2-connected K₂,ₜ-free graph every vertex x has an order σ_x of N(x) such
  that every connected Y ⊆ S − x meets N(x) in ≤ c(t) σ_x-intervals. Argued [P] for type-I graphs (σ_x = the cyclic
  order: a connected set skips a neighbour c only through the one chord crossing xc, whose end is a C-neighbour of
  x, and a C-neighbour of x has at most one chord crossing chords of x; so ≤ 3 intervals). Not argued in general.

## 6. Failed approaches (with reasons)

1. **Iterating Lemma R over unbounded depth.** The chain/anchor replacement adds load at every nesting level.
   Explicit: X_m as a chain of K₄ torsos with adhesions {v_ℓ, w_ℓ}, T = v-path + w-path + v_1w_2. Every node ℓ ≥ 2 is
   open and split by the cut of g = v_1w_2, and its chain pair v_{ℓ+1}w_{ℓ+1} has T-path through g: load ≈ m on g,
   while W = T has congestion 1. Keeping T-edges at light adhesion vertices removes this example. Nested chains of
   heavy adhesions (along the torso path of one hub) remain unresolved. The K₂,ₜ count of split children needs
   disjoint interiors, which nested children don't have: the nested split chains are exactly the crossed ladders.
2. **Requiring each torso tree to cross a virtual tree edge only by that edge** (no accumulation at all). This is
   impossible at hubs. A wheel whose rim edges are virtual, with T = rim virtual path + one spoke x r, forces a pool
   pair (x, r) for every r.
3. **Hub-star replacement by σ_x-consecutive pairs plus one pair per hub.** The chain part is fine (per hub ≤ 2 ×
   number of intervals), but the attaching pairs (x, z_x) can all cross one bond. A pool needs pairs that join hubs
   to each other or adapt to T. In the non-K₂,ₜ-free prism-with-hubs example, any pool with hub pairs only to their
   S-neighbours fails, by the bond bound below. Not shown for K₂,ₜ-free graphs.
4. **Bond lower bound for pools [P]:** for any pool P with congestion k and any bond (A,B),
   comp(P[A]) + comp(P[B]) − 1 ≤ k (a spanning tree has at least that many edges across). No K₂,ₜ-free family
   found where this forces unbounded k. In a 2-connected K₂,ₜ-free graph, A − x has < t components for every
   x ∈ A (hubs x and B, the components as middles), so single bonds around one hub give nothing.

## Files (this folder)
`block2.py` (§1), `round.py` (§2), `strip.py` (§4; imports `theoremG.py` from the repo read-only).
