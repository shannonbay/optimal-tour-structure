# O(N) pairs at a constant factor without a K₂,ₜ minor

**Status:** written by one AI agent for issue #37, reviewed once by another AI agent (`POOLS_REVIEW.md`), who found the proofs correct except for the constants of Theorem G, corrected below. Not refereed. The marks [P] and [T] are the author's; the scripts are in `pools/`.

Status of the main question: **open.** Proved here: an exact-up-to-factor-2 combinatorial reformulation (spanning-tree congestion), a reduction to bounded-degree "pools", a block lemma, and the conjecture for K₂,ₜ-free graphs whose blocks have boundedly many high-degree vertices (this covers hubs attached to crossed ladders, two wheels, windmills, fans of crossed-ladder gadgets). Not proved: blocks with unboundedly many hubs *and* crossed ladders. No counterexample found. Nothing here uses Ding's theorem or `DIRECT.md`.

Notation. S connected on N vertices; a weighting gives edges positive weights, d = shortest paths; a pair set G is *c-good* if for every weighting it contains a tour of length ≤ c·opt; c(G) = least such c. For a spanning tree T of S and a tour H, cross_T(H, e) = number of steps of H whose T-path uses the tree edge e (= crossings of the fundamental cut of e, which is a bond).

Labels: **[P]** proved on paper (here, not refereed), **[T]** tested by code, **[C]** conjecture.

## 1. Tree-congestion characterization [P, T]

Φ_T(G) = max over w ≥ 0 on E(T) with w(T) = 1 of min_{H ⊆ G} Σ_e w_e cross_T(H, e)
 = min over probability distributions ν on tours in G of max_e E_ν cross_T(H, e) (von Neumann; finite game).
Φ(G) = max_T Φ_T(G). Ψ(G) = max_T min_H max_e cross_T(H, e) (pure version), Φ ≤ Ψ.

**Theorem A.** Φ(G)/2 ≤ c(G) ≤ Φ(G).

*Upper.* Let T be a minimum spanning tree of S for the weighting. Then d(x,y) ≤ d_T(x,y), and opt ≥ w(T) (the optimal tour is a closed spanning walk of S). So for every H, len(H) ≤ Σ_steps d_T = Σ_e w_e cross_T(H,e), and min_H len(H) ≤ Φ_T(G)·w(T) ≤ Φ(G)·opt.
*Lower.* Given T and w, weight tree edges w_e + ε, non-tree edges M > total. Then d = d_T, opt ≤ 2w(T) + 2Nε (DFS of T), and len(H) ≥ Σ w_e cross_T(H,e). Let ε → 0. ∎

Consequences.
- With V_K(S) = min{|G| : Φ(G) ≤ K}: U_c ≤ V_c and V_{2c} ≤ U_c. So "U_c(S) = O(N) for some constant c" is equivalent to "for some K, O(N) pairs suffice so that for **every spanning tree T**, a distribution of tours in G has expected congestion ≤ K on every edge of T". Weights are gone. This answers hint 1: the bond-domination bound (c ≤ Θ/2 with Θ the sup over *all* bond distributions) has a converse up to a factor 2 when restricted to laminar families of bonds coming from spanning trees. Whether Θ ≤ O(Φ) for general bond distributions is open; summed cut weightings do not give it directly because their optimum can greatly exceed 2·(total mass).
- For one tour C, Φ = Ψ = k(C), consistent with f(C) = k(C)/2 (the true value is at the lower end).
- Checked: `phi.py` (column generation, exact Held–Karp pricing restricted to G). Single wheel tour gives Φ = k = 4; cubes give 2; 200 random weightings of K₂,₅ with a pair set: len ≤ Σ w cross_T and opt ≥ w(MST) in all. [T]

**Lemma N (necessary condition) [P].** If G is c-good then for every bond (A,B) of S the path-cover number of G[A] is at most c. (Weight 1 on the bond, 0 inside: opt = 2, a tour inside G crosses at least 2·pc(G[A]) times.) For K₂,ₙ with A = {u} ∪ I this is the known bound (c). Remark: if bond sides pairwise share ≤ 1 vertex, their spanning trees in S are edge-disjoint, so this method alone gives at most O(|E(S)|) unless sides overlap heavily, as in K₂,ₙ (all contain u).

## 2. Optimal Hamiltonian paths in tree cubes [P, T]

**Lemma C.** For every tree T and vertices a ≠ b, T³ has a Hamiltonian a–b path crossing every edge of the T-path P(a,b) once and every other edge twice. (So also a Hamiltonian cycle with congestion exactly 2.)

*Proof.* Induction on |T|. Let a₁ be the neighbour of a on P(a,b); removing aa₁ gives T_a ∋ a and T₁ ∋ a₁, b.
- T_a = {a}: if a₁ ≠ b, take a then the path a₁ → b in T₁. If a₁ = b and T₁ ≠ {b}, take a neighbour c of b in T₁: a, then the path c → b in T₁ (a–b–c has length 2; bc is crossed once by the jump and once inside).
- Otherwise take the path a → a′ in T_a for a neighbour a′ of a, jump, then: if a₁ ≠ b, the path a₁ → b in T₁ (jump a′–a–a₁, length 2); if a₁ = b, the path c → b for a neighbour c of b in T₁ (jump length 3), or just b if T₁ = {b}. aa′ is crossed by the inner path and the jump (2), aa₁ once, bc twice. ∎
Checked exhaustively: all trees with n ≤ 9 and all pairs a, b (2,702 cases), by Held–Karp in T³ (`cubepath.py`).

## 3. Pools [P, T]

A **pool** for S is a pair set P (any pairs, not necessarily edges of S) such that for every spanning tree T of S there is a spanning tree W ⊆ P whose edges' T-paths use every edge of T at most k times (*T-congestion* ≤ k).

**Pool Lemma.** If P is a pool with maximum degree Δ and congestion k, then G = P³ (pairs at P-distance ≤ 3) has |G| ≤ NΔ³/2 and Ψ(G) ≤ 2k, so c(G) ≤ 2k.

*Proof.* Given T, take W; Lemma C gives a tour H ⊆ W³ ⊆ G crossing every W-edge twice. A step (a,b) has a W-path Q of ≤ 3 edges, and the T-path of (a,b) lies in the union of the T-paths of the edges of Q. So cross_T(H,f) ≤ Σ_{g∈W, f∈Tpath(g)} cross_W(H,g) ≤ 2k. Theorem A. ∎

Conversely, a bounded-degree G with bounded Ψ gives a pool (W = a tour of bounded congestion minus one edge). So *bounded-degree pools ⇔ bounded-degree pair sets with bounded pure congestion*. Special cases: bounded degree (P = S, W = T, k = 1); bounded k(S) (P = a Hamiltonian path in a good order, k ≤ k(C)). Unknown: whether O(N) pairs ever need unbounded degree or fractional distributions.

**Block Lemma (pools).** If every block B has a pool P_B (degree ≤ Δ, congestion ≤ k), then S has a pool of degree ≤ 2Δ + 3 and congestion ≤ k + Δ + 2.

*Proof.* Root the block tree. For a non-root block B with parent cut vertex v_B choose a proxy p_B ∈ B∖{v_B}; replace every pair (v_B, z) of P_B by (p_B, z); at each cut vertex v with child blocks B₁…B_r add (v, p_{B₁}) and (p_{B_i}, p_{B_{i+1}}). Each vertex keeps pairs in only one block (the top block containing it) and is a proxy in at most that one block, so the degree is ≤ 2Δ + 3. Given T, T ∩ B is a spanning tree of B (tree paths between vertices of a block stay in it). Take W_B, rename v_B to p_B, take a spanning tree on B∖{v_B}, and add the chains: a spanning tree of S. A renamed edge (p_B,z) has T-path inside path(p_B,v_B) ∪ path(v_B,z), adding ≤ deg_{W_B}(v_B) ≤ Δ on path(p_B, v_B); a chain edge (p_{B_i}, p_{B_{i+1}}) adds 1 on two paths in two blocks, each block meets at most two chain edges and one (v, p_B). ∎
(The same argument with pinned tours gives a version for arbitrary G: Φ ≤ max_B Φ_B + 2 with O(Σ|G_B| + α²N) pairs. Not needed given the pool version.)

## 4. The theorem for boundedly many hubs per block [P, T]

**Theorem G.** Let S be connected without a K₂,ₜ minor, and D, m ≥ 1. Suppose every block B of S has at most m vertices of degree > D in B ("heavy"). Then S has a pool of degree Δ ≤ 2·max(D+m, m + (t−1)m²) + 3 and congestion k ≤ k_B + Δ_B + 2, where k_B ≤ t + 2m + 2(t−1)m² (k_B ≤ t + 1 if m = 1). Hence U_{2k}(S) ≤ NΔ³/2: **O(N) pairs at a constant factor depending on t, m and D.** (An earlier version said t and m only. The term Δ_B ≤ D + m enters the factor through the Block Lemma: for a wheel with n rim vertices and a pendant edge at the hub, the constructed tree has congestion n. Whether the dependence on D is needed is open. The review also gives k_B ≤ t + 2m − 2 + (t−1)m(m−1) for m ≥ 2.)

*Proof for a block B* (2-connected; H its heavy set, |H| ≤ m; bridges are trivial). Pool P_B: edges of B between light vertices; for each heavy x and each component C of B − H adjacent to x, one fixed pair (x, z_{x,C}) with z_{x,C} ∈ N(x) ∩ C; edges between heavy vertices. Degrees ≤ D + m (light) and ≤ q + m (heavy), with q the number of components of B − H.
- If |H| ≥ 2, every component of B − H is adjacent to ≥ 2 heavy vertices (else a cut vertex), and fewer than t to any given pair (K₂,ₜ), so q ≤ (t−1)·m(m−1)/2. If H = {x}, B − x is connected.

Given T: the components of T − H are connected sets of light vertices inside components of B − H. Let T̂ be the tree obtained by contracting them; a contracted component K is a *leaf at x* if its only heavy T-neighbour is x, otherwise a *connector*. Connectors lie on the subtree of T̂ spanned by H, so there are ≤ m − 1.
- *Leaves at x.* Let Q_x be the graph on the leaves at x with an edge when a light edge of B joins them. A leaf K has fewer than t Q_x-neighbours (hubs {x} and K, middles the neighbours, each T-adjacent to x). Take a spanning forest R_x of Q_x (realised by light edges): degree < t.
- *Number of trees of R_x.* Let Z be a component of Q_x (as a vertex set) and Y = B − x − (all leaves at x). Every component of Y contains a heavy vertex ≠ x (connectors and leaves at y ≠ x are T-adjacent to one), so Y has ≤ m − 1 components. If |H| ≥ 2, every Z touches Y: either through a light edge inside its component of B − H (not to another leaf at x, by the choice of Z), or, if Z is a whole component of B − H, through its second heavy neighbour. Fewer than t of the Z touch the same component of Y (K₂,ₜ with hubs {x} and that component). So Q_x has ≤ (m−1)(t−1) components; if m = 1 it is connected.
- *Joining.* The pieces (components of the R_x, and connectors) number ≤ m(m−1)(t−1) + m − 1. Join the pieces inside each component of B − H by light edges (R₀), and join those components and H by pairs (x, z_{x,C}) and heavy–heavy edges (≤ m + q − 1 of them).
W = (T − H) ∪ ⋃R_x ∪ R₀ ∪ attachments ⊆ P_B is a spanning tree. A tree edge f is used by: itself; R_x-edges only if f is inside a leaf K at x or on its edge to x, and then only by the < t R_x-edges at K (the T̂-path of an R_x-edge is K–x–K′); every R₀ edge and attachment at most once. So k_B ≤ 1 + (t−1) + |R₀| + m + q − 1. Then the Block Lemma. ∎

Covered by Theorem G: two wheels with a common hub (pool: rims plus one spoke each); windmills; a hub with a linear or cyclic chain of crossed-ladder gadgets between consecutive neighbours (the "mixture" of both obstacles in hint 2); a bounded number of such hubs joined in one block; Ding-type augmentations *if* their non-core vertices have bounded degree and they are not 2-summed into unbounded chains.

Checks (`theoremG.py`, `ffx.py`, `adv.py`, `test2.py`): the construction was run with assertions that W is a spanning tree inside the pool and its congestion measured. One hub with a chain of crossed gadgets (N up to 197): congestion 2. Two hubs (N up to 394): ≤ 5. Three hubs (N up to 591): ≤ 4. Thirty trees each (random, and biased to stars at hubs). Exact Φ by LP for small instances (N = 10, 11, local search over trees): the direct pair set 2.0, pool cubes ≤ 4, within the proven bounds. These are consistency checks, not evidence about asymptotics beyond the families.

## 5. What is not proved

**Conjecture P [C].** For every t there are Δ(t), k(t) such that every connected K₂,ₜ-free S has a pool of degree ≤ Δ and congestion ≤ k. By the Pool Lemma this implies the main conjecture with c = 2k and ≤ NΔ³/2 pairs. By the Block Lemma it suffices for 2-connected S.

The remaining case is a block with unboundedly many hubs *and* crossed ladders (without crossed ladders a single tour works, without hubs the cube works). Test family `ffx`: a hub u, hubs x₁…x_m on a path, and each x_i the centre of a chain of crossed gadgets ending at x_{i+1}; S − H is disconnected into m chains, so Theorem G does not apply. The same construction (with one representative pair per hub and component) gave congestion 5 for m = 3…24 (N up to 265) on random trees, and 5, 5, 6 for m = 3, 6, 12 under a weak adversarial hill-climb over trees (250 swaps). Inconclusive.

## 6. Failed approaches (with reasons)

1. **Composing pair sets over 2-sums independently.** If the T-path between the adhesion vertices x, y lies on one side, every crossing by the other side's tour of the "virtual edge" loads that path. In a chain of nested adhesions the loads add up: congestion ≈ (depth)·K. Pinning the virtual edge to be crossed twice does not repair it: a requested pin on f plus the adhesion pin conflict (needs 2 + 2 on f). Crossed ladders show the limit is real for independent choices: the cube's tours avoid it only by adapting across adhesions.
2. **Prescribed-endpoint recursion at hubs** (each subtree of a hub visited in one run, from a prescribed entry to a prescribed exit). For a hub whose T-components are intervals X₁…X_s of its fan, a Hamiltonian path from X_p to X_q visiting each in one run exists only if q ∈ {p±1} or at an end; otherwise some component needs two runs, and the number of runs grows with nesting. Replaced by pools (§3–4), which need no endpoints.
3. **Splitting a hub into a path of copies** (as in #37's earlier failed approach) in the tree formulation: congestion is fine (contracting T′-paths covers T-paths), but shortcutting runs of copies creates pairs between neighbours far apart in the fan order. Pools use one fixed pair per hub and component instead.
4. **A fixed bounded-degree spanning "pair tree" W for all T** (W independent of T): equivalent to one good tour up to constants; crossed ladders defeat it (a random zigzag bond crosses about half of W's 2m − 1 edges).
5. **Path-cover lower bounds** (Lemma N) cannot give superlinear bounds from bond sides that pairwise share at most one vertex (edge-disjoint spanning trees); a counterexample would need heavily overlapping bond sides around a high-degree vertex, which K₂,ₜ-freeness restricts to intervals of a fan (shown only for fans, not in general).

## Files
`phi.py` (Φ_T by column generation), `test1.py` (sanity and Theorem A), `cubepath.py` (Lemma C, n ≤ 9), `test2.py` (Φ for gadget fans, two wheels, windmill), `theoremG.py` (construction of §4 with assertions), `ffx.py`, `adv.py` (many hubs).
