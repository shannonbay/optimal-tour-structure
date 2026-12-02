# Step III of DIRECT.md at formalization level: bounded path-width ⇒ bounded k

**Status:** a rewrite of step III of `DIRECT.md` by one AI agent, as numbered lemmas with explicit constants and
complete proofs, for the Lean plan (`DIRECT_LEAN_PLAN.md`, issue #43). Reviewed once by another AI agent (`DIRECT_III_REVIEW.md`): **correct**, no counterexample and no gap needing a new idea; small implicit steps to write out: in III.5 (b) an edge of G[U] lying only in a bag outside i+1..j also lies in B_{i+1} or B_j; in III.7 (d) the inclusion follows from the equality, not from III.6; in III.15 (f) a vertex of V(K) outside K_g is never in c_{d_{g−1}}; III.17 and the T3 argument need "both rails move in every block" stated; the letter s is used twice. The reviewer tested confinement directly (the author's `iii_strip.py` builds runs where it holds by construction). Lemma F is proved on paper only. Not formalized. Every lemma is
proved on paper; the counting lemmas are also tested by scripts (`direct/iii_*.py`, section "Checks"), which found
no counterexample. Two places where `DIRECT.md` (and its review) were wrong or incomplete are repaired: the pair
case of III.3 (Lemma III.17) and the "ends of the run" caveat (Lemma III.13). No gap is left in step III, as far as
this agent can see. Cited, machine-checked in `lean/TourSuperclass/Events.lean`: `core` (Core Lemma), `Row.k2`,
`Row.xl`, `SRow.relabel`, `hasModel_of_sets`. Cited, standard: Menger's theorem (vertex version, set to set).

**Theorem III.19.** Let G be a connected graph with a path decomposition of width w (bags of size ≤ p = w+1), and
t, m ≥ 2. If G has no K_{2,t} minor and no X_m minor, then k(G) ≤ f(t, m, w) := κ_0 + 1, where κ_0 is given by the
recursion (R) below. Explicitly,

  f(t, m, w) ≤ (p+2) · 10^{p+1} · M^{p(p+1)(p+2)/6},  M = (p+1)²(2t+m+15).

So f is singly exponential in p³ log(p(t+m)), not tower-like (DIRECT.md said "tower-like"). Examples (t = m = 3):
f = 2,627 for w = 0; about 2^30 for w = 1; about 2^68 for w = 2; about 2^132 for w = 3 (corrected after review).

**The recursion (R).** κ_{p+1} := 0, and for q = p, p−1, …, 0:

```
κ_β  = κ_{q+1} + p                      (orders of the bags-groups β_l and of the remainder, Lemma III.4)
κ'   = 2κ_β + 1                         (orders of pieces, head, tail, Lemma III.9)
S_q  = q(q+1)/2                         (number of possible symbols)
κ_{q,0} = 2κ' + q + 4                   (Lemma III.18, s = 0)
for s = 1..S_q:
   κ''_s   = κ_{q,s−1} + κ' + 1          (orders of blocks)
   small_s = (2t−2)(κ''_s + 1) + κ_{q,s−1}
   large_s = 2(κ'+2) + (t−1)·C(q,2)·(κ'+1) + q(t+m+12)(κ''_s + 2) + 2q
   κ_{q,s} = max(κ_{q,s−1}, small_s, large_s)
κ_q  = max(κ_{q+1}, 2κ' + κ_{q,S_q} + 2)
```

## What changed with respect to DIRECT.md and its review

1. **Pair K (III.3 of DIRECT.md): repaired.** DIRECT.md splits the cuts into AA-, BB- and "mixed" runs. A mixed run
   mixes the types AB and BA, and nothing in DIRECT.md bounds the number of switches AB ↔ BA inside it; without that,
   the colour of rail a can change in every block, and the a-sequence is not bounded. The review's "about 14 split
   blocks" is stated without proof. Lemma III.17 replaces the run analysis by components: at most 6 components of
   the partition contain a corner (4 through the boundary, 2 exceptional), each meets an interval of cuts, so the set
   of components at the cuts changes at most 12 times; a block where it does not change is monochromatic, clean, or
   has an event (Lemma F). Result: at most t+m+11 blocks with a non-nice part, plus the remainder.
2. **"Ends of the run" (review item 4): the caveat is unnecessary.** An edge between two rails gives their symbol
   whenever one of the two rails moves in the run, including at its ends (Lemma III.13). DIRECT.md's sentence
   ("except at the two ends of the run") claims an exception that does not exist; the review repeated it. Harmless,
   but Lemma III.13 is what makes "K meets the rest only in z" exact (Lemma III.15).
3. **Single K: constants re-derived.** ≤ 7 colour runs (review fix, sharp: 7 occurs in the tests). DIRECT.md's "≤ 5
   B-run blocks in which B∩K is disconnected" is replaced by |T2|+|T3| ≤ 3 with a proof (sharp in the tests); the
   blocks of the hub argument are characterized exactly (T4); total ≤ t+8 non-nice blocks plus the remainder.
4. **Extension of good partitions of W_j (review fix 2): proved (Lemma III.10), but not needed.** If one only ever
   evaluates orders on *admissible* partitions (restrictions of a good partition of the ambient interval G[i, j]),
   the order of W_j is bounded through the restriction lemma alone (Lemma III.9). The Lean plan can drop its lemma 8.
5. **Choice of minimum separators (Lean plan, "Risks"): any choice works.** Lemma III.6 uses only
   c_l ⊆ Left_{l+1} ∪ c_{l+1}, which holds for every minimum separator; the test uses both extreme ones.
6. **Rows.** The pieces W_l themselves violate `Row.meet` when q ≥ 3 (they share the other rails' cut vertices). The
   rows used are made of the sets K_g (Lemma III.8), which satisfy `meet` and `contig`.
7. **Claim "a moving rail has ≤ 1 H-neighbour"** needs r ≥ 2t−1 blocks (odd blocks carry the Z's, even blocks
   separate them); DIRECT.md's threshold 2t is also fine.
8. Smaller: R(0) is a separate case (no blocks); q = 0 (no rails) is covered; λ monotone (review fix 1) is Lemma III.3;
   a-parts before b-parts (review fix 6) is built into the order of Lemma III.18.

## 0. Definitions

**Graphs.** G is finite, simple, connected, with vertex set V. A *connected set* is a nonempty X ⊆ V with G[X]
connected (`Cn`). X *touches* Y if some edge joins them (`Touch`). For U ⊆ V and A ⊆ U, the *components of
(A, U∖A)* are the components of G[A] and of G[U∖A]; the colour of a vertex is A or B := U∖A.

**Good partitions.** For ∂ ⊆ U, a component of (A, U∖A) is *exceptional* if it is disjoint from ∂, and A is *good
for (U, ∂)* if at most two components are exceptional. (Equivalent to `Good U ∂ A` of the Lean plan.) A bond of G is
good for (V, ∅).

**Orders.** An *order* of U lists each vertex of U once. For a sequence σ = (v_1, …, v_l) and a set A,
alt(σ, A) := #{i < l : exactly one of v_i, v_{i+1} is in A}. The crossings of the cyclic order made from σ number
≤ alt(σ, A) + 1, so k(G) ≤ 1 + max over bonds of alt(σ, A) for any order σ of V.

**Events** (`Events.lean`). Terminal pairs u = (u_0, u_1) (left), w = (w_0, w_1) (right) in a vertex set Q. A
*linkage* is two disjoint connected sets P_0 ∋ u_0, w_0 and P_1 ∋ u_1, w_1 in Q (`Linked`); *swapped*: P_0 ∋ u_0, w_1
and P_1 ∋ u_1, w_0. *Z-event*: a linkage (straight or swapped) and a connected Z ⊆ Q off both that touches both
(`ZEvent`). *X-event*: four different terminals and disjoint connected sets L_s ∋ u_s, R_s ∋ w_s in Q, each L
touching each R (`XEvent`). "Q has an event" means a Z- or X-event for (u, w), with a straight or swapped linkage.
A *row* is pieces Q_0, …, Q_{l−1} with terminals tm(0), …, tm(l), a linkage in each piece from tm(g) to tm(g+1),
`meet` (Q_g ∩ Q_{g+1} ⊆ tm(g+1)) and `contig` (a vertex in Q_g and Q_{g'} is in every Q_h between).

**Path decomposition.** Bags B_1, …, B_N ⊆ V with |B_k| ≤ p, every vertex and every edge in some bag, and every
vertex in an interval of bags. S_k := B_k ∩ B_{k+1} (1 ≤ k < N), S_0 = S_N := ∅. For 0 ≤ i < j ≤ N,
V[i, j] := B_{i+1} ∪ … ∪ B_j; V[i, i] := S_i; G[i, j] := G[V[i, j]]. λ(i, j) := the largest number of pairwise
disjoint S_i–S_j paths in G[i, j] (a path may be one vertex of S_i ∩ S_j); λ ≤ p.

**The ambient interval.** In Lemmas III.4–III.18 fix 0 ≤ i < j ≤ N with λ(i, j) = q, U := V[i, j],
∂U := S_i ∪ S_j. A partition of X ⊆ U is *admissible* if it is A ∩ X for some A good for (U, ∂U).

**Cuts.** i_0 := i; while some k with i_l < k ≤ j has λ(i_l, k) ≤ q, let i_{l+1} be the least such k. This gives
i_0 < i_1 < … < i_L ≤ j. β_l := V[i_{l−1}, i_l] (1 ≤ l ≤ L); the remainder ρ := V[i_L, j]. c_l := a minimum
S_{i_{l−1}}–S_{i_l} separator in G[β_l] (any one); |c_l| = q (Lemma III.4 and Menger).
Left_l := (V[i_0, i_{l−1}] ∖ c_l) ∪ ⋃{components of G[β_l ∖ c_l] that meet S_{i_{l−1}}}; Right_l := U ∖ (Left_l ∪ c_l).

**Pieces.** W_l := c_l ∪ c_{l+1} ∪ (Right_l ∩ Left_{l+1}) for 1 ≤ l ≤ L−1; interior W_l° := W_l ∖ (c_l ∪ c_{l+1}).
Head H := Left_1 ∪ c_1; tail T := Right_L ∪ c_L.

**Rails.** Fix q disjoint S_i–S_j paths R^1, …, R^q in G[U] (they exist as λ(i, j) = q). x^a_l := the vertex of R^a
in c_l (unique, Lemma III.6). Rail a *moves in piece l* if x^a_l ≠ x^a_{l+1}. *Rail vertices* lie on rails.

**Runs.** For 1 ≤ s ≤ e ≤ L−1: Y = Y[s, e] := W_s ∪ … ∪ W_e, with cuts c_s, …, c_{e+1} and ∂Y := c_s ∪ c_{e+1}.
R^a_Y := the subpath of R^a from x^a_s to x^a_{e+1}. *Off-rail components* of Y: components of G[Y ∖ rail vertices];
att(D) := {a : D touches R^a}.

**Symbols.** Piece W_l has the symbol M_a if rail a moves in it, and the symbol {a, b} (a ≠ b) if some off-rail
component D ⊆ W_l has a, b ∈ att(D), or some edge uv has u ∈ R^a, v ∈ R^b, u, v ∈ W_l and not both u, v ∈ c_l ∩ c_{l+1}.
(This is DIRECT.md's "path between the rails a and b, interior off all rails, other than an edge with both ends in
c_j ∩ c_{j+1}".) Σ(Y) := the union over the pieces of Y; s := |Σ(Y)| ≤ S_q. Rail a is *moving in Y* if M_a ∈ Σ(Y),
else *trivial in Y*; then R^a_Y is one vertex z_a, in every cut of Y. H = H(Y): the graph on the rails whose edges
are the pair symbols of Σ(Y).

**Blocks.** If s ≥ 1: X_1 := W_s ∪ … ∪ W_{e_1} with e_1 the least index such that these pieces carry all of Σ(Y);
X_2 starts at W_{e_1+1}, and so on; X_1, …, X_r are the *blocks*, and the pieces left over form the *remainder*
X_{r+1} (possibly empty), which carries fewer than s symbols. Block-boundary cuts: d_0 := s, d_g := e_g + 1; block g
lies between the cuts d_{g−1} and d_g. Every block carries every symbol of Σ(Y); in particular every moving rail
moves in every block.

**K's** (defined when every moving rail has at most one H-neighbour). For a moving rail a: if its H-neighbour b is
moving, K := {a, b} (a *pair*); otherwise K := {a} (a *single*), *with z* if its H-neighbour is the trivial rail z,
*without z* if it has none. V(K) := ⋃_{a∈K} R^a_Y ∪ ⋃{off-rail D : att(D) ∩ K ≠ ∅}. For a block g, K_g := V(K) ∩ X_g;
its *corners* are x^a_{d_{g−1}}, x^a_{d_g} (a ∈ K).
*Parts.* Single K = {a}: P_g := (R^a ∩ X_g, without x^a_{d_{g−1}} if g ≥ 2) ∪ (off-rail components of V(K) in X_g),
for 1 ≤ g ≤ r+1. Pair K = {a, b}: the a-part P^a_g is defined in the same way from R^a and the off-rail components
of V(K) in X_g with a ∈ att(D); the b-part P^b_g from R^b and those with att(D) = {b}. A part P_g (g ≤ r) is *nice*
for A if P_g ∪ {x^a_{d_{g−1}}} is monochromatic; the remainder part is never nice.

## 1. Lemmas

### III.1 Path-decomposition facts (proved; standard)
(a) V[i, k] ∩ V[k, j] = S_k for i ≤ k ≤ j, and no edge joins V[i, k] ∖ S_k to V[k, j] ∖ S_k. Hence every path in
G[i, j] from V[i, k] to V[k, j] meets S_k.
(b) For i ≤ i' ≤ j' ≤ j: V[i', j'] ⊆ V[i, j], S_i ∩ V[i', j'] ⊆ S_{i'} and S_j ∩ V[i', j'] ⊆ S_{j'}.
(c) A vertex of V[i, j] with a neighbour outside V[i, j] lies in S_i ∪ S_j.

*Proof.* All three follow from: a vertex lies in an interval of bags, and an edge lies in one bag. (a) A vertex in a
bag ≤ k and a bag > k lies in B_k ∩ B_{k+1}; an edge lies in a bag ≤ k or > k. (b) A vertex of S_i (i ≥ 1) lies in
B_i, and if it lies in V[i', j'] with i < i' it lies in a bag > i', so in B_{i'} ∩ B_{i'+1}; for i' = j' use
V[i', i'] = S_{i'}. Same on the right. (c) The outside neighbour shares a bag ≤ i or > j with v. ∎

### III.2 Restriction (proved and tested: 5,346 runs and 1,800 intervals, `iii_cuts.py`)
Let A be good for (U', ∂'), X ⊆ U', ∂_X ⊆ X, such that every vertex of X with a neighbour in U' ∖ X lies in ∂_X, and
∂' ∩ X ⊆ ∂_X. Then A ∩ X is good for (X, ∂_X); in fact every exceptional component of (A ∩ X, X ∖ A) is an
exceptional component of (A, U' ∖ A).
*Proof.* Let D be a component of G[A ∩ X] disjoint from ∂_X. A neighbour of D in A ∖ X would be adjacent to a vertex
of D, which would lie in ∂_X. So D is a component of G[A], and D ∩ ∂' ⊆ D ∩ ∂_X = ∅. Same for B. ∎
*Applications.* X = V[i', j'] ⊆ V[i, j] with ∂_X = S_{i'} ∪ S_{j'} (III.1 (b), (c)); X = a run Y with ∂Y (III.7 (d)).

### III.3 λ does not drop on sub-intervals (proved and tested: 38,389 pairs of intervals)
For i ≤ i' ≤ j' ≤ j: λ(i', j') ≥ λ(i, j).
*Proof.* Take λ(i, j) disjoint S_i–S_j paths in G[i, j]. Each meets S_{i'} (III.1 (a)); let y be its last vertex in
S_{i'}. The rest of the path after y avoids S_{i'} and ends in S_j ⊆ V[i', j] (or the path ends at y); so it lies in
V[i', j] (III.1 (a)) and meets S_{j'}; let z be its first vertex in S_{j'} at or after y. The segment y…z avoids
S_{i'} after y and S_{j'} before z, so it lies in V[i', j'] (III.1 (a) twice). The segments are disjoint. If the path
ends at y, then y ∈ S_{i'} ∩ S_j ⊆ S_{j'} (III.1 (b)) and the segment is y. ∎

### III.4 Greedy cuts (proved and tested: 1,191 cuts)
Assume P(q+1): every V[i', j'] with λ(i', j') ≥ q+1 has an order σ with alt(σ, A) ≤ κ_{q+1} for all A good for
(V[i', j'], S_{i'} ∪ S_{j'}). Then L ≥ 1; λ(i_{l−1}, i_l) = q; and each β_l and ρ has an order with alt ≤ κ_β
= κ_{q+1} + p for every partition good for (β_l, S_{i_{l−1}} ∪ S_{i_l}), resp. (ρ, S_{i_L} ∪ S_j).
*Proof.* λ(i_0, j) = q, so i_1 exists. λ(i_{l−1}, i_l) ≥ q by III.3 and ≤ q by choice. If i_l − 1 > i_{l−1}, then
λ(i_{l−1}, i_l − 1) ≥ q+1 by minimality, and β_l = V[i_{l−1}, i_l − 1] ∪ B_{i_l}: take the order of P(q+1) (valid on
the restriction by III.2) and append the ≤ p new vertices; each appended vertex adds ≤ 1 alternation. If
i_l = i_{l−1} + 1, β_l = B_{i_l} has ≤ p vertices: alt ≤ p − 1. If i_L < j, no k ∈ (i_L, j] has λ(i_L, k) ≤ q, so
λ(i_L, j) ≥ q+1 and P(q+1) applies to ρ; if i_L = j, ρ = S_j. ∎

### III.5 Separators (proved and tested: 1,191 cuts, both extreme minimum separators)
For 1 ≤ l ≤ L, with a := i_{l−1}, b := i_l:
(a) S_a ∩ S_b ⊆ c_l, and Left_l ∩ S_b = ∅.
(b) No edge joins Left_l and Right_l.
(c) S_i ⊆ Left_l ∪ c_l and S_j ⊆ Right_l ∪ c_l.
(d) Left_l ⊆ Left_{l+1}, c_l ⊆ Left_{l+1} ∪ c_{l+1}, Left_l ∩ c_{l+1} = ∅; symmetrically Right_{l+1} ⊆ Right_l and
c_{l+1} ⊆ Right_l ∪ c_l.
(e) Left_l ∪ c_l ⊆ V[i_0, b] and Right_l ⊆ V[a, j].
*Proof.* (a) A vertex of S_a ∩ S_b is a one-vertex S_a–S_b path in G[β_l], so it is in c_l. A vertex of
V[i_0, a] ∩ S_b lies in S_a (contiguity), so in c_l; a component of G[β_l ∖ c_l] meeting S_a misses S_b, as c_l
separates. (b) Let xy be an edge in bag B_k, x ∈ Left_l, y ∉ Left_l ∪ c_l, y ∈ U. If x ∈ V[i_0, a] ∖ c_l: for k ≤ a,
y ∈ V[i_0, a] ∖ c_l ⊆ Left_l; for a < k ≤ b, x ∈ S_a (III.1 (a)), so x lies in a component of G[β_l ∖ c_l] meeting S_a,
which contains y; for k > b, x ∈ S_a ∩ S_b ⊆ c_l. If x lies in a component D of G[β_l ∖ c_l] meeting S_a: for
a < k ≤ b, y ∈ D; for k ≤ a, y ∈ V[i_0, a] ∖ c_l; for k > b, x ∈ S_b, against (a). Each case contradicts
y ∉ Left_l. (c) S_i ⊆ V[i_0, a]. A vertex of S_j in V[i_0, a] lies in S_a ∩ S_b ⊆ c_l; one in β_l lies in S_b, so not in
a component meeting S_a. (d) Left_l ∪ c_l ⊆ V[i_0, a] ∪ β_l = V[i_0, b], and V[i_0, b] ∖ c_{l+1} ⊆ Left_{l+1}. Left_l
meets β_{l+1} only in S_b (III.1 (a)), and Left_l ∩ S_b = ∅, so Left_l ∩ c_{l+1} = ∅. The right-hand statements are
complements of the left-hand ones. (e) From the definitions and III.1. ∎

### III.6 Rails (proved and tested: q rails through 1,191 cuts)
Each rail R^a meets each c_l in exactly one vertex x^a_l, and c_l = {x^1_l, …, x^q_l}. Along R^a (from S_i to S_j),
the vertices before x^a_l lie in Left_l and those after it in Right_l; x^a_l comes at or before x^a_{l+1}; and
R^a ∩ W_l is the subpath R^a[x^a_l, x^a_{l+1}].
*Proof.* By III.5 (b), (c) every S_i–S_j path in G[U] meets c_l; q disjoint paths and |c_l| = q give one vertex each.
The part of R^a before x^a_l avoids c_l and starts in S_i ⊆ Left_l ∪ c_l, so it lies in Left_l (III.5 (b)); the part
after lies in Right_l likewise. By III.5 (d) x^a_l ∈ Left_{l+1} ∪ c_{l+1}: either x^a_l = x^a_{l+1}, or x^a_l lies before
x^a_{l+1}. The subpath between lies in Right_l ∩ Left_{l+1} plus its ends, so in W_l. The vertices of R^a before
x^a_l are in Left_l, which misses W_l ⊆ c_l ∪ c_{l+1} ∪ Right_l (III.5 (d)); those after x^a_{l+1} are in
Right_{l+1}, which misses W_l. ∎
*Remark.* Any minimum separators work: only III.5 (d) is used. This settles the risk noted in the Lean plan.

### III.7 Pieces (proved and tested: 891 pieces, 3,834 runs)
(a) W_l ⊆ β_l ∪ β_{l+1}.
(b) Every U-neighbour of a vertex of W_l° lies in W_l. For l < l': W_l ∩ W_{l'} ⊆ c_{l+1} ∩ c_{l'}.
(c) U = H ∪ W_1 ∪ … ∪ W_{L−1} ∪ T, H ⊆ β_1, T ⊆ β_L ∪ ρ.
(d) A run Y = Y[s, e] equals (Right_s ∪ c_s) ∩ (Left_{e+1} ∪ c_{e+1}); every vertex of Y with a neighbour in U ∖ Y lies
in ∂Y, and ∂U ∩ Y ⊆ ∂Y. So admissible partitions of Y are good for (Y, ∂Y) (III.2).
(e) Cuts consist of rail vertices; each off-rail component of Y lies in one W_l° and touches rails only inside W_l.
(f) For a block g, every neighbour in X_g of a vertex of (X_1 ∪ … ∪ X_{g−1}) ∖ c_{d_{g−1}} lies in c_{d_{g−1}}; symmetrically
on the right. (Used as "K_g meets the rest of V(K) only in its corners".)
*Proof.* (b) A neighbour of v ∈ W_l° ⊆ Right_l ∩ Left_{l+1} lies in (Left_{l+1} ∪ c_{l+1}) ∩ (Right_l ∪ c_l) ⊆ W_l (III.5 (b)).
By III.5 (d), W_l ⊆ Left_{l+1} ∪ c_{l+1} ⊆ Left_{l'} ∪ c_{l'} and W_{l'} ⊆ Right_{l'} ∪ c_{l'} ∪ c_{l'+1} ⊆ Right_{l'} ∪ c_{l'}, so
W_l ∩ W_{l'} ⊆ c_{l'}; symmetrically ⊆ c_{l+1}. (a) W_l ⊆ (Left_{l+1} ∪ c_{l+1}) ∩ (Right_l ∪ c_l) ⊆ V[i_0, i_{l+1}] ∩
(V[i_{l−1}, j] ∪ β_l) ⊆ V[i_{l−1}, i_{l+1}] (III.5 (e), contiguity). (c) For v ∈ U ∖ (H ∪ T), v ∈ Right_1 ∩ Left_L; with
l maximal such that v ∈ Right_l, v ∈ Right_l ∩ (Left_{l+1} ∪ c_{l+1}) ⊆ W_l. H ⊆ β_1 since S_{i_0} ⊆ β_1; T ⊆ V[i_{L−1}, j]. (d)
W_l ⊆ (Right_l ∪ c_l) ∩ (Left_{l+1} ∪ c_{l+1}) ⊆ (Right_s ∪ c_s) ∩ (Left_{e+1} ∪ c_{e+1}) for s ≤ l ≤ e (III.5 (d)); the
converse inclusion is the argument of (c). A vertex of Y ∖ ∂Y lies in Right_s ∩ Left_{e+1} (III.6 for cut vertices), so
by III.5 (b) its neighbours lie in (Right_s ∪ c_s) ∩ (Left_{e+1} ∪ c_{e+1}) = Y. S_i ⊆ Left_s ∪ c_s (III.5 (c)) and
Left_s ∩ Y = ∅, so S_i ∩ Y ⊆ c_s; same for S_j. (e) III.6 and (b). (f) X_1 ∪ … ∪ X_{g−1} ⊆ Left_{d_{g−1}} ∪ c_{d_{g−1}} and
X_g ⊆ Right_{d_{g−1}} ∪ c_{d_{g−1}} by (d); III.5 (b). ∎

### III.8 Rows (proved; row conditions tested for all pairs of rails, 891 pieces)
Let a ≠ b be rails, 1 ≤ s ≤ e ≤ L−1, cuts s = d_0 < d_1 < … < d_r = e+1, X_g the pieces between d_{g−1} and d_g, and
Q_g ⊆ X_g containing the segments R^a[x^a_{d_{g−1}}, x^a_{d_g}], R^b[…], and no other vertex of c_{d_{g−1}} ∪ c_{d_g}.
With tm(g) := (x^a_{d_g}, x^b_{d_g}) and the rail segments as linkages, (Q_g) is a row (`Row`).
*Proof.* `link`: the segments are disjoint paths. `meet`: Q_g ∩ Q_{g+1} ⊆ X_g ∩ X_{g+1} ⊆ c_{d_g} (III.7 (b)), and Q_g ∩
c_{d_g} ⊆ tm(g). `contig`: v ∈ Q_g ∩ Q_{g'}, g < g', lies in c_{d_g} ∩ c_{d_{g'−1}} (III.7 (b)), so v = x^y_{d_g} =
x^y_{d_{g'−1}} for y ∈ {a, b}; by III.6, x^y_k = v for d_g ≤ k ≤ d_{g'−1}, so v is a corner of every Q_h between, and
corners lie in the rail segments ⊆ Q_h. ∎
In III.17, Q_g := K_g (which contains no other rail's vertex). Swapped linkages: `SRow.relabel`.

### III.9 Orders of pieces, head and tail (proved)
Under P(q+1), with κ' = 2κ_β + 1: every W_l, H and T has an order whose restriction to any subset X has alt ≤ κ' for
every admissible partition.
*Proof.* W_l ⊆ β_l ∪ β_{l+1} (III.7 (a)). Concatenate the orders of III.4 for β_l and β_{l+1}, keep first occurrences,
restrict to W_l. For admissible A, A ∩ β_l is good for (β_l, S_{i_{l−1}} ∪ S_{i_l}) (III.2 with III.1), so each half
contributes ≤ κ_β, plus 1 at the junction; restriction to a subsequence does not increase alt (III.12 (a)). H ⊆ β_1;
T ⊆ β_L ∪ ρ likewise. ∎

### III.10 Extension of good partitions of W_l (proved and tested: 3,564 extensions; not needed)
Let A' be good for (W_l, c_l ∪ c_{l+1}). Colour W_l by A'; colour each Menger path of β_l (from III.4: q disjoint
S_{i_{l−1}}–S_{i_l} paths), up to its vertex in c_l, like that vertex; likewise the paths of β_{l+1} from their vertex in
c_{l+1} on; then repeatedly colour an uncoloured vertex of β_l ∪ β_{l+1} like a coloured neighbour; colour components
of G[β_l ∪ β_{l+1}] that are never reached arbitrarily. The result is good for (β_l ∪ β_{l+1}, S_{i_{l−1}} ∪ S_{i_{l+1}}).
*Proof.* The initial segments lie in Left_l (III.6), outside W_l; the final ones in Right_{l+1}, outside W_l. Every
vertex coloured by spreading is joined by a monochromatic path to a seed. A component C of the result that contains
a vertex of c_l (or c_{l+1}) contains the whole coloured path to S_{i_{l−1}} (or S_{i_{l+1}}), so it meets the boundary.
Otherwise, if C meets W_l, it lies in W_l° (W_l° is attached to the rest only through c_l ∪ c_{l+1}, III.7 (b)) and is an
exceptional component of A'. If C misses W_l, its monochromatic path to a seed ends at a Menger-path vertex (a seed in
W_l would be a cut vertex of C), so C meets the boundary; an unreached component of G[β_l ∪ β_{l+1}] meets the boundary
because G is connected (III.1 (c)). So no new exceptional components arise. ∎
*Why not needed:* in III.18–III.19 every order is only evaluated on admissible partitions; III.9 covers them.

### III.11 Lemma F (proved, using `core`; tested: 20,000 event-free graphs, `iii_lemmaF.py`)
Let Q contain disjoint paths P_a: a → a' and P_b: b → b', such that every component of Q − P_a − P_b touches
P_a ∪ P_b. Let A ∪ B = Q be a partition with Q[A], Q[B] connected, a ∈ A, b ∈ B, and {a', b'} split. Then Q has an
event for ((a, b), (a', b')), or: a' ∈ A, b' ∈ B, P_a and the components touching only P_a lie in A, P_b and the
components touching only P_b lie in B, and no component touches both.
*Proof.* A component touching both is a Z-event with the linkage (P_a, P_b). *Swap* (a' ∈ B, b' ∈ A): take paths
Q_1: a → b' in Q[A], Q_2: b → a' in Q[B]. P_a runs from Q_1 to Q_2, so it has a subpath from x ∈ Q_1 to y ∈ Q_2 with
interior off Q_1 ∪ Q_2. A nonempty interior is a Z-event for the swapped linkage (Q_1, Q_2). Otherwise xy is an edge;
P_b avoids x, y (they are on P_a), starts at b ∈ Q_2[< y] (y ≠ b) and ends at b' ∈ Q_1[> x] (x ≠ b'); the Core Lemma
(`core`) gives an event. *Straight* (a' ∈ A): take Q_1: a → a' in Q[A], Q_2: b → b' in Q[B]. Suppose a vertex of P_a,
or of a component touching only P_a, lies in B. Then some u ∈ P_a lies in B (a B-path from such a vertex to b leaves
the component through P_a). If Q_1 ∩ P_b = ∅, the component of Q − Q_1 − P_b containing u touches Q_1 (along P_a
towards a) and P_b (along a B-path to b, which avoids Q_1 ⊆ A): a Z-event for the linkage (Q_1, P_b). If Q_1 ∩ P_b ≠ ∅,
P_b has a subpath from Q_2 to Q_1 with interior off both: a nonempty interior is a Z-event for (Q_1, Q_2); otherwise
an edge xy with x ∈ Q_1, y ∈ Q_2 on P_b, and P_a avoids x, y and runs from a ∈ Q_1[< x] to a' ∈ Q_1[> x]: `core`.
The case of P_b symmetric. ∎ (`a ≠ a'`, `b ≠ b'` of DIRECT.md are not needed.)

### III.12 Alternation algebra (proved)
(a) A subsequence has no larger alt. (b) alt(σ_1 ⋯ σ_l, A) ≤ Σ alt(σ_g, A) + #{g : last(σ_g), first(σ_{g+1}) separated by A}.
(c) Let σ_1, …, σ_l be nonempty sequences and I ⊆ {1..l} ("bad") such that every σ_g, g ∉ I, is monochromatic and
any two consecutive σ_g, σ_{g+1} with g, g+1 ∉ I have the same colour. Then alt(σ_1 ⋯ σ_l) ≤ Σ_{g∈I}(alt(σ_g) + 2).
Empty bad parts can be dropped. *Proof.* (a), (b) by counting; in (c) a separated junction has a bad part on one side,
and each bad part has ≤ 2 junctions. ∎

### III.13 Edge symbols (proved and tested: 11,200 edges in 3,834 runs, and 5,908 in `iii_strip.py claimA`)
Let Y = Y[s, e] be a run and uv an edge with u ∈ R^a, v ∈ R^b, a ≠ b, u, v ∈ Y. If a or b moves in Y, then
{a, b} ∈ Σ(Y). (DIRECT.md and the review allow an exception "at the two ends of the run"; there is none.)
*Proof.* If u is not a cut vertex of Y, u ∈ W_l° for one l, v ∈ W_l (III.7 (b)) and u ∉ c_l ∩ c_{l+1}: symbol in W_l.
Same for v. Otherwise I_u := {k ∈ [s, e+1] : u ∈ c_k} and I_v are nonempty intervals (III.6). If they are disjoint,
say k := max I_u < min I_v: u ∈ c_k ∖ c_{k+1}, so u lies before x^a_{k+1} on R^a, hence u ∈ Left_{k+1}; if v ∈ c_{k+1},
then u, v ∈ W_k with u ∉ c_{k+1}: symbol; else v lies after x^b_{k+1}, v ∈ Right_{k+1}, and uv joins Left and Right,
impossible (III.5 (b)). If I_u ∩ I_v = [m_1, m_2]: if m_1 > s, then u, v ∈ c_{m_1} ⊆ W_{m_1−1} and one of them is not in
c_{m_1−1}: symbol in W_{m_1−1}; if m_2 < e+1, symbol in W_{m_2} likewise. Otherwise both u and v lie in every cut of
Y, so both rails are trivial in Y. ∎

### III.14 A moving rail has at most one H-neighbour (proved and tested: 358 K_{2,⌈r/2⌉} models verified)
Let Y be a run with s ≥ 1 and r ≥ 2t−1 blocks. If G has no K_{2,t} minor, every rail b moving in Y has at most one
H-neighbour.
*Proof.* Let a ≠ c be H-neighbours of b. For g = 1, …, t let Z_g := R^b ∩ X_{2g−1} ∪ (interior of an ab-path in X_{2g−1})
∪ (interior of a bc-path in X_{2g−1}); the paths exist since every block carries the symbols {a,b}, {b,c}, and their
b-ends lie on R^b ∩ X_{2g−1}, so Z_g is connected; it touches R^a and R^c. Interiors are off-rail and lie in piece
interiors, so Z_g, Z_{g'} share no off-rail vertex; the rail parts are disjoint because b moves in X_{2g} (every block
carries M_b) and R^b is a path. Hubs R^a and R^c (whole rails, connected, disjoint from all Z_g). `hasModel_of_sets`
gives K_{2,t}. ∎

### III.15 Shapes (proved and tested: (b) for 242 K's, (d) on 24,927 partitions)
Let Y be a run in which every moving rail has at most one H-neighbour (e.g. by III.14), and A admissible.
(a) The H-component of a moving rail is a pair {a, b} of moving rails, or a single a with ≤ 1 trivial neighbour z.
(b) Every edge from V(K) to Y ∖ V(K) ends at z (single with z); there is none for a pair or a single without z.
(c) Y is the disjoint union of: the trivial vertices z_a; the off-rail components D with att(D) = {z} for a trivial z
("type (i)"); those with att(D) ⊆ trivial rails, |att(D)| ≥ 2 ("type (ii)"); the sets V(K); and, only if q = 0, the
components D with att(D) = ∅.
(d) At most 2 components of type (i) are not contained in the colour class of their z, and if q = 0 there are at most
2 components with att = ∅.
(e) If G has no K_{2,t} minor, there are at most (t−1)·C(q,2) components of type (ii).
(f) For every block g, K_g is connected; V(K) ∩ c_k = {x^a_k : a ∈ K}; for C a component of (A ∩ Y, Y ∖ A) with
C ⊆ V(K), the set of k with C ∩ c_k ≠ ∅ is an interval; and an edge between K_g and V(K) ∖ K_g has its K_g-end at a
corner of g (III.7 (f)).
*Proof.* (a) If b moving has the moving neighbour a, a's only neighbour is b. (b) An edge from an off-rail D ⊆ V(K)
ends on a rail y ∈ att(D); a ∈ att(D) ∩ K gives the symbol {a, y}, so y ∈ K or y = z. An edge from R^a (a ∈ K) to
another rail y gives {a, y} (III.13), so y ∈ K or y = z; to an off-rail vertex: that component touches a, so it is in
V(K). (c) An off-rail component touching a moving rail a has att(D) ⊆ {a} ∪ N_H(a) (pair symbols), so it lies in
V(K); the rest is sorted by att. (d) A type-(i) D not inside the colour class of z contains a vertex v whose
component (in its colour) cannot leave D except through z: if v has the colour opposite to z, that component lies in
D; if v has z's colour but is not joined to z inside D, its component lies in D too. D ∩ ∂Y = ∅, so the component is
exceptional. If q ≥ 1, an off-rail D with att(D) = ∅ is a component of G (III.7 (b)), impossible; if q = 0 each such D
is a component of Y with ∂Y = ∅ and contains an exceptional component. (e) t components touching two trivial rails
y, y' give K_{2,t} with hubs {z_y}, {z_{y'}}. (f) Every block carries M_a, so K_g contains the segment of R^a, and the
off-rail components of V(K) in X_g touch it; for a pair, the symbol {a,b} in X_g joins the two segments (an ab-edge or
a component touching both, which lies in V(K)). V(K) ∩ c_k: cuts are rail vertices. Intervals: c_k separates (III.5 (b))
and C ∩ c_k ⊆ V(K) ∩ c_k. Last claim: III.7 (f). ∎

### III.16 Single K (proved and tested: 24,927 good partitions of 150 runs with z, 8,663 of 100 runs without z)
Let Y be as in III.15, K = {a} single, A admissible, ζ the colour of z (if K has z), ω the other colour (if no z, ω is
either colour and the statements hold for both), a_k := x^a_k, and ℓ_g := a_{d_{g−1}}, r_g := a_{d_g} the corners of
block g ≤ r.
(a) The sequence of colours of a_s, …, a_{e+1} has at most 7 maximal runs.
(b) Let T1 := {g : ℓ_g, r_g have different colours}; T2 := {g : some exceptional component lies in K_g ∖ {ℓ_g, r_g}};
T3 := {g ∉ T1 : ℓ_g, r_g have colour ω and lie in different components of G[K_g ∩ ω]}; T4 := the other blocks with a
non-nice part. Then |T1| ≤ 6, |T2| + |T3| ≤ 3, and if G has no K_{2,t} minor, |T4| ≤ t−1 (T4 = ∅ without z). So at
most t+8 blocks have non-nice parts.
(c) The sequence P_1 P_2 ⋯ P_{r+1}, each part ordered by the restriction of the order of its block (or of the remainder),
has alt ≤ (t+9)(κ''+2) for every admissible A, where κ'' bounds the block orders.
*Proof.* *Confinement.* An ω-component C meeting V(K) lies in V(K): by III.15 (b) the only exit is z, of colour ζ. Then
C ∩ ∂Y ⊆ {a_s, a_{e+1}} (III.15 (f)), and the cuts met by C form an interval on which a has colour ω.
(a) Let [u, v] be a maximal ω-run of the sequence with s < u, v < e+1. The ω-component of a_u meets only cuts in
[u, v], so it misses a_s and a_{e+1}: exceptional. Different internal runs give different components. So there are
≤ 2 internal ω-runs, ≤ 4 ω-runs, and ≤ 3 ζ-runs between them: ≤ 7 runs.
(b) T1: the block-boundary colours form a subsequence of (a), so they change ≤ 6 times. T2: the sets K_g ∖ corners are
disjoint. T3: for g ∈ T3, let C_g be the ω-component containing r_g. A path in C_g from r_g back to ℓ_g would lie in
K_g (it can leave K_g only through a corner, III.15 (f), and r_g, ℓ_g are the only corners), against g ∈ T3; so C_g
contains no a_k with k ≤ d_{g−1} and misses a_s (rail a moves in every block, so a_s ≠ r_g). If g' > g is the next block of T3,
C_g cannot reach a_{e+1}: it would contain ℓ_{g'} and r_{g'} joined inside K_{g'}, against g' ∈ T3. So C_g is
exceptional for every g ∈ T3 but the last, and these components contain corners, so they differ from those of T2:
|T2| + |T3| − 1 ≤ 2 if T3 ≠ ∅. T4: let g be non-nice, g ∉ T1 ∪ T2 ∪ T3. If ℓ_g, r_g have colour ζ (or, without z,
any colour), a vertex of the other colour in K_g has its component inside K_g ∖ corners (confinement), so g ∈ T2;
hence K has z and the corners have colour ω. Every ω-component of K_g other than the one of ℓ_g, r_g would be
exceptional (T2), so K_g ∩ ω =: C_0 is connected and contains both corners. Every ζ-component of K_g not touching z is
exceptional (T2), so the ζ-components D of K_g all touch z, and one exists (non-nice). D touches C_0 since K_g is
connected (III.15 (f)). If |T4| ≥ t: hubs {z} and h := (R^a_Y ∖ ⋃_{g∈T4} K_g) ∪ ⋃_{g∈T4} C_0(g), where C_0(g) is the set C_0 of
block g (connected: the rail with the segments of T4 blocks replaced by sets containing their corners), Z_g := one such D per g ∈ T4. These are
disjoint, connected, and each Z_g touches z and h: K_{2,t} by `hasModel_of_sets`.
(c) A nice P_g contains r_g, so its colour is that of ℓ_g and of r_g; consecutive nice parts share the cut d_g, so they
have the same colour. III.12 (c) with I = non-nice blocks ∪ {remainder} (|I| ≤ t+9), each part of alt ≤ κ''. ∎

### III.17 Pair K (proved and tested: 31,617 good partitions of 200 runs, 310,662 blocks, 269 event blocks)
Let Y be as in III.15, K = {a, b} a pair, A admissible. Let 𝒞 be the set of components of (A ∩ Y, Y ∖ A) containing a
corner at some block-boundary cut d_0, …, d_r, and Π_g := {C ∈ 𝒞 : C contains x^a_{d_g} or x^b_{d_g}} (0 ≤ g ≤ r).
(a) |𝒞| ≤ 6, and #{g ∈ [1, r] : Π_{g−1} ≠ Π_g} ≤ 12.
(b) Let T_Π := {g : Π_{g−1} ≠ Π_g}, T_exc := {g : some exceptional component lies in K_g ∖ corners} (|T_exc| ≤ 2),
T_ev := {g : K_g has an event for (x^a_{d_{g−1}}, x^b_{d_{g−1}}), (x^a_{d_g}, x^b_{d_g})}. Every block g ≤ r with a
non-nice a-part or b-part lies in T_Π ∪ T_exc ∪ T_ev.
(c) If G has no K_{2,t} and no X_m minor, |T_ev| ≤ t+m−3. Hence at most t+m+11 blocks are non-nice, and each of the
a-sequence P^a_1 ⋯ P^a_{r+1} and the b-sequence has alt ≤ (t+m+12)(κ''+2).
*Proof.* By III.15 (b), V(K) is a union of components of G[Y], so every C ∈ 𝒞 lies in V(K).
(a) A non-exceptional C ∈ 𝒞 meets ∂Y ∩ V(K) = {x^a_s, x^b_s, x^a_{e+1}, x^b_{e+1}}, which lie in ≤ 4 components; at most
2 are exceptional. Each C is present at an interval of g (III.15 (f)), so it enters and leaves at most once each.
(b) Let g ∉ T_Π ∪ T_exc, L := d_{g−1}, R := d_g, Π := Π_{g−1} = Π_g. *Fact 1:* every component of G[K_g ∩ A] and
G[K_g ∖ A] contains a corner of g (else it is a component of Y inside K_g ∖ corners, III.15 (f), and exceptional:
g ∈ T_exc). *Fact 2:* if C ∈ 𝒞 contains exactly one corner x at cut L and exactly one corner y at cut R, then C ∩ K_g
contains an x–y path: a simple x–y path in C leaves K_g only through a corner in C (III.15 (f)); leaving to the left
it must return through c_L ∩ C = {x}, leaving to the right through y; neither is possible before the end.
– |Π| = 1: all four corners lie in one component, of one colour, say A. By Fact 1 K_g ∖ A = ∅: both parts nice.
– |Π| = 2, Π = {C_1, C_2}: each contains one corner at L and one at R. If C_1, C_2 have the same colour, Fact 1 makes
  K_g monochromatic, and K_g is connected (III.15 (f)), so C_1 = C_2: impossible. So C_1 ⊆ A, C_2 ⊆ B say. By Facts
  1 and 2, K_g ∩ A and K_g ∖ A are connected, each containing its two corners. Rename so that x^a_L ∈ A. Lemma F
  (III.11) applies to Q = K_g, P_a, P_b the rail segments (every off-rail component of K_g touches them, III.15 (f)),
  {x^a_R, x^b_R} split: either g ∈ T_ev, or the clean conclusion holds, which says that the a-part (with the components
  touching both, of which there are none) lies in the colour of x^a_L = x^a_R and the b-part in that of x^b_L: nice.
  (If the labels are swapped across the block, i.e. C_1 ∋ x^a_L, x^b_R, the clean conclusion fails, so g ∈ T_ev.)
(c) The sets K_g form a row (III.8), with the event linkage in the pieces of T_ev that have Z-events and the rails
elsewhere; swapped linkages are straightened by `SRow.relabel`. t Z-event blocks give K_{2,t} (`Row.k2`); m−1 X-event
blocks give X_m (`Row.xl`). So |T_ev| ≤ (t−1) + (m−2). With |T_Π| ≤ 12 and |T_exc| ≤ 2, at most t+m+11 blocks are
non-nice. Nice a-parts have the colour of their corners, and consecutive nice blocks share a cut, so III.12 (c)
applies to each sequence with ≤ t+m+12 bad parts (the remainder included). ∎
*Remark.* The bound 12 is not sharp (the tests reach 8), and |𝒞| = 6 is reached.

### III.18 Runs: R(s) (proved)
Assume P(q+1). For every run Y with |Σ(Y)| ≤ s there is an order of Y with alt ≤ κ_{q,s} for every admissible
partition, with κ_{q,s} from (R).
*Proof.* Induction on s; κ_{q,s} is nondecreasing in s, so assume |Σ(Y)| = s. Admissible partitions are good for
(Y, ∂Y) (III.7 (d)); order each off-rail component and each part inside one piece by the restriction of the order of
its piece (III.9, alt ≤ κ').
*s = 0.* All rails are trivial; no off-rail component touches two rails (that would be a symbol). Order: for each
rail a, z_a followed by the components D with att(D) = {a}; then (q = 0 only) the ≤ 2 components with att = ∅
(III.15 (d)). By III.15 (d) at most 2 of the D's are not in the colour of their z; each costs ≤ κ'+2, junctions between
the q groups cost ≤ q−1: alt ≤ 2(κ'+2) + q − 1 (and ≤ 2κ'+1 if q = 0) ≤ κ_{q,0}.
*s ≥ 1.* Form the blocks X_1, …, X_r and the remainder. Each block minus its last piece carries < s symbols (minimality),
and so does the remainder; order a block by R(s−1) on all but its last piece, then the last piece: alt ≤ κ_{q,s−1} +
κ' + 1 = κ''_s; order the remainder by R(s−1).
– If r ≤ 2t−2: concatenate the blocks and the remainder: alt ≤ r(κ''_s + 1) + κ_{q,s−1} ≤ small_s.
– If r ≥ 2t−1: by III.14 every moving rail has ≤ 1 H-neighbour. Order (DIRECT.md III.3, with review fix 6):
  (i) for each trivial rail z: z, then the type-(i) components of z; (ii) the type-(ii) components; (iii) for each single
  K: P_1 ⋯ P_{r+1}; for each pair K: all a-parts P^a_1 ⋯ P^a_{r+1}, then all b-parts. By III.15 (c) this is an order of Y.
  Segments: ≤ q trivial groups + ≤ (t−1)C(q,2) type-(ii) components + ≤ q sequences of (iii) (one per rail of a pair, one
  per single). Costs: the trivial groups together ≤ 2(κ'+2) (III.15 (d)); type (ii) ≤ (t−1)C(q,2)κ' (III.15 (e));
  each sequence of (iii) ≤ (t+m+12)(κ''_s+2) (III.16 (c), III.17 (c); t+9 ≤ t+m+12); junctions ≤ q + (t−1)C(q,2).
  Total ≤ large_s. ∎

### III.19 Theorem III (proved; end-to-end check vacuous, see Checks)
P(q) holds for all q ≤ p+1 with the constants κ_q of (R): every V[i, j] with λ(i, j) ≥ q has an order with alt ≤ κ_q
for every A good for (V[i, j], S_i ∪ S_j). Hence k(G) ≤ κ_0 + 1 = f(t, m, w).
*Proof.* P(p+1) is vacuous (λ ≤ p), κ_{p+1} = 0. Assume P(q+1). If λ(i, j) ≥ q+1, use κ_{q+1} ≤ κ_q. If i = j, V[i, i]
= S_i has ≤ p vertices. Otherwise λ(i, j) = q: order U as H, then the run Y = W_1 ∪ … ∪ W_{L−1} by III.18 with s = S_q
(any run carries ≤ q + C(q,2) symbols), then T, keeping first occurrences: alt ≤ κ' + κ_{q,S_q} + κ' + 2 ≤ κ_q (III.7 (c),
III.9, III.12). For q = 0 and (i, j) = (0, N): U = V, ∂U = ∅, and a bond is good, so an order with alt ≤ κ_0 for all bonds
exists; the cyclic order crosses each bond ≤ κ_0 + 1 times. ∎
*Closed form.* Put y_s := κ_{q,s} + κ' + 3, so κ''_s + 2 = y_{s−1}. Then small_s ≤ (2t−1)y_{s−1} and large_s ≤
(2 + (t−1)q²/2 + q(t+m+14))y_{s−1}, so y_s ≤ M_q y_{s−1} with M_q := 1 + max(2t−1, 2 + (t−1)q²/2 + q(t+m+14)) ≤
(p+1)²(2t+m+15) =: M. With x := κ_{q+1} + p + 2: κ' = 2x − 3, y_0 = 3κ' + q + 7 ≤ 7x, and κ_q + p + 2 ≤ M^{S_q}·7x +
2x − 3 + p + 2 ≤ 10·M^{S_q}·x. Multiplying over q = p, …, 0 from x = p+2: f ≤ κ_0 + p + 2 ≤ (p+2)·10^{p+1}·M^{Σ S_q},
Σ_{q≤p} S_q = p(p+1)(p+2)/6. (`iii_end.py` checks the closed form against (R) for p ≤ 7 and t, m ∈ [2, 11] ∪ {40, 200}.)

## 2. Status of each lemma

| Lemma | Status | Test (script, cases) |
|---|---|---|
| III.1 path-decomposition facts | proved (standard) | used throughout `iii_cuts.py` |
| III.2 restriction | proved, tested | `iii_cuts.py`: 5,346 restrictions to runs, 1,800 to sub-intervals |
| III.3 λ monotone | proved, tested | 38,389 sub-interval pairs |
| III.4 greedy cuts | proved, tested | 1,191 cuts in 300 intervals with q = 0…5 |
| III.5 separators | proved, tested | same; both extreme minimum separators |
| III.6 rails | proved, tested | same |
| III.7 pieces | proved, tested | 891 pieces, 3,834 runs |
| III.8 rows | proved, tested (meet, contig) | all pairs of rails of 891 pieces |
| III.9 piece orders | proved | – (follows from III.2, III.4) |
| III.10 extension | proved, tested; not needed | 3,564 extensions |
| III.11 Lemma F | proved (uses `core`) | `iii_lemmaF.py`: 20,000 event-free graphs (12,946 with attached components), all split partitions clean |
| III.12 alternation algebra | proved | checked inside every `iii_strip.py` case |
| III.13 edge symbols | proved, tested | 11,200 edges in 3,834 runs; 5,908 in 500 random runs |
| III.14 ≤ 1 H-neighbour | proved, tested (model) | 358 K_{2,⌈r/2⌉} models verified (`iii_strip.py claimA`, 500 runs) |
| III.15 shapes | proved, tested | (b) for 242 K's; (d) on 24,927 partitions |
| III.16 single K | proved, tested | 24,927 adversarial good partitions of 150 runs (217,151 blocks); 7 runs, |T1| = 6, |T2|+|T3| = 3 attained; T4 models up to K_{2,8} verified; without z 8,663 partitions |
| III.17 pair K | proved, tested | 31,617 adversarial good partitions of 200 runs (310,662 blocks, 265 Z- and 4 X-event blocks); every non-nice block explained; max Π-changes 8 (bound 12), |𝒞| = 6 attained, max non-nice − |T_ev| = 8 (bound 14) |
| III.18 R(s) | proved | parts tested through III.15–III.17 |
| III.19 Theorem III | proved | 500 random graphs of path-width ≤ 3, N ≤ 10: exact k ≤ 4 ≤ f (vacuous) |

Nothing is conjectured. The remaining risk is in the write-up of III.7 (d)/(f) and III.15 (f) (the "confinement"
facts), which are short but used everywhere; they are tested only indirectly (every confinement failure would have
shown up as an unexplained non-nice block in `iii_strip.py`).

## 3. Checks

All in `open/edge_addition/direct/`, each a few seconds to 1.5 minutes:

```
python iii_lemmaF.py 20000      # Lemma F, full conclusion, brute-force events (iii_lib.py)
python iii_cuts.py 300          # III.1-III.10, III.13 on random path decompositions (p = 3..5, q = 0..5)
python iii_strip.py pair 200    # III.17 with adversarial good partitions (local search maximizing non-nice blocks)
python iii_strip.py single 150  # III.16 with z; `nosingle 100` without z
python iii_strip.py claimA 500  # III.13, III.14 (K_{2,t} models), III.15 (b)
python iii_end.py 500           # (R), closed form, exact k on small graphs of path-width <= 3
```

How the strip tests work: a run is built directly (q rails as paths, cuts, pieces with rail segments, small off-rail
components and random rail–rail edges); good partitions are grown from the boundary with ≤ 2 extra seeds and then
moved by a local search that flips vertices and small neighbourhoods, keeps only good partitions, and climbs on the
number of non-nice blocks (resp. non-nice blocks outside T4). Every visited good partition is checked: each non-nice
block must be explained by the lemma's sets, the counts must respect the bounds, the hub models must be valid
(disjoint, connected, touching), and the alternation of the K-sequences must respect III.12 (c). Events are computed by
brute force on the blocks (≤ 13 vertices). The end-to-end check is vacuous: f exceeds N by far for N ≤ 10; it only
confirms that (R) is computed and that exact k (bonds.py) respects the lower bound 2⌊t/2⌋ of UNIVERSAL.md.

Not tested: the assembled order of III.18 as a whole on graphs with many blocks, and III.19 with nonvacuous constants.

## 4. Failed or abandoned

- Following DIRECT.md's run analysis for the pair case (AA-, BB-, mixed runs): it does not bound switches AB ↔ BA in a
  mixed run; the component-interval argument of III.17 replaced it.
- A first version of the pair test reported "unexplained" blocks; the cause was the test's event cache keyed by
  `id()` of a freed object, not the lemma (fixed; the block examined had an X-event, found by hand from the Core
  Lemma's construction).
