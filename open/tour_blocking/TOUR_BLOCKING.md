# How much can missing edges cost?

Issue #21. H = K_N ∖ M is a Hamiltonian graph, and ρ(H) is the supremum over metric weights of (best tour in H)/w(C_min). Let ρ_δ(N) be the maximum of ρ(H) over H with minimum degree at least δ, and ρ(N; m) the maximum over |M| = m. Let a be the maximum degree of M, so minimum degree δ means a = N−1−δ.

**Results**
1. *Cut game.* ρ(H) is the value of a linear program over arc cuts of a cycle. ρ(H) ≤ ⌊N/2⌋ always.
2. *Minimum degree.* ρ_δ(N) = min(⌊N/2⌋, N−δ) for every δ. The independent-set construction is extremal.
3. *Missing edges.* Let s be the largest integer with s(s−1)/2 ≤ m. ρ(N; m) = s for 1 ≤ m and N ≥ 3m+2: K_s is extremal. For every Hamiltonian H, ρ(H) ≤ 4√m + 1.
4. *Unique tours.* A uniquely Hamiltonian supergraph of C_0 has at most ⌊N²/4⌋ + 1 edges (Sheehan), attained by an explicit family below. Outerplanar graphs (2N−3 edges) are far from densest.
5. *Certificates.* Some C_0 ∪ E⁺ is certified by Held–Karp duals exactly when C_0 is an optimal solution of the subtour LP on C_0 ∪ E⁺. Certification can lose edges even when C_0 is optimal.

Results 2 and 3 are Theorems 1 and 2 below. The tours they give do not depend on the weights, only on H and C.

## 1. The cut game

Fix H and a cycle C. An *arc cut* of C is a split of the vertices into two arcs; its metric has distance 1 across and 0 inside.

**Lemma.** ρ(H) = max over C and over probability vectors λ on arc cuts of C of min_{T ⊆ H} Σ_S λ_S |T ∩ δ(S)|/2.

*Proof.* (≥) In the metric Σ λ_S δ_S every tour costs at least 2 and C costs 2, so C is optimal.

(≤) Take a metric with C optimal and edge lengths l on C. Each l_e is at most the sum of the others. Replacing every distance by the shorter arc length along C does not decrease any distance and keeps w(C), so the ratio does not decrease. Put C on a circle of circumference W = w(C). The shorter arc length between two points is the measure (total W/2, uniform) of the diameters separating them. No arc exceeds W/2, so almost every diameter separates some vertices, and it gives an arc cut. Hence the metric is Σ λ_S δ_S with W = 2Σ λ_S. ∎

Every tour has |T ∩ δ(S)| ≤ 2⌊N/2⌋, so ρ(H) ≤ ⌊N/2⌋. One cut does not always suffice. For N = 8 and M an 8-cycle, ρ = 9/4, while the best single cut gives 2.

## 2. Minimum degree

**Theorem 1.** ρ_δ(N) = min(⌊N/2⌋, N−δ) for every N ≥ 3 and 2 ≤ δ ≤ N−1. Moreover, if N ≥ 2a+3 and M has maximum degree at most a, then for *every* tour C and every metric, H contains a tour of weight at most (a+1)·w(C).

**Lower bound.** Let M be a clique on s = min(⌊N/2⌋, N−δ) vertices S. H is Hamiltonian because s ≤ N/2. Every tour crosses δ(S) 2s times, so ρ ≥ s.

**Winding number.** Number the vertices along C and draw every step of a directed tour T *forward* along C. The total length is an integer number W(T) of circuits, so every edge of C is covered exactly W(T) times and w(T) ≤ W(T)·w(C) by the triangle inequality. W(T) is also the number of descents of T (steps to a smaller number), wherever the numbering starts. Write d(x, y) for the forward distance in steps. Reversing T replaces W by N − W, so every Hamiltonian graph has a tour with W ≤ ⌊N/2⌋. This proves the upper bound ⌊N/2⌋, and Theorem 1 for δ ≤ (N+1)/2 (N ≤ 2a+3). What remains is:

**Proposition.** If N ≥ 2a+3 and M has maximum degree ≤ a, then H has a Hamiltonian cycle with W ≤ a+1.

*Proof.* Induction on N. For N = 2a+3, H has minimum degree ≥ a+2 ≥ N/2, so it is Hamiltonian (Dirac), and ⌊N/2⌋ = a+1.

Let N ≥ 2a+4, remove a vertex v, and take a cycle T of H−v with W(T) ≤ a+1. Write M(x) for the non-neighbours of x. Inserting one vertex into an arc adds 0 or 1 to W.

*Spare winding.* If W(T) ≤ a, insert v into any arc with both ends adjacent to v. At most 2a < N−1 arcs are excluded.

*Runs.* Let W(T) = a+1 and start the numbering just after v, so v is the largest. A run is a maximal path of consecutive descents. Runs are vertex-disjoint and have a+1 arcs in total. If every run had at most one vertex outside M(v), a run with r arcs would have at least r vertices in M(v), so |M(v)| ≥ a+1, which is false. So some run contains w_0 > w_1 > … > w_{b+1} with w_0, w_{b+1} ∉ M(v) and P = {w_1, …, w_b} ⊆ M(v), b ≥ 0. Replace P by v. The b+1 descents become one, giving a cycle U with

(∗) W(U) ≤ a + 1 − b, where b is the number of missing vertices and b ≤ a.

If b = 0 we are done. Otherwise put single vertices of P back into U while some arc of U has both ends adjacent to one of them. Each adds at most 1 to W and preserves (∗).

*Stuck.* Suppose this stops with b ≥ 1 vertices P missing, and let n = |U| = N − b ≥ 2a+4−b. For each w ∈ P, M(w) ∩ U meets every arc of U, so it has at least n/2 ≥ a+2−b/2 vertices. Hence b ≥ 4, and w has at most b/2 − 2 non-neighbours in P. So H[P] has minimum degree ≥ b/2+1 and is Hamilton-connected (Ore).

*Two ends.* Suppose an arc x→y of U has distinct w, w' ∈ P with x ~ w and y ~ w'. Insert a Hamiltonian w–w' path of H[P]. Number from x: of the b+1 new steps the first ascends and x→y ascended, so W grows by at most b, and W ≤ a+1. Done.

*Otherwise* every arc of U has an end with no neighbour in P. (If both ends had one, both would have the same single neighbour w, and w could be inserted.) Let Z be the vertices of U with no neighbour in P, Y the others, and q = a − |Z|.
- Every w ∈ P is non-adjacent to all of Z, so q ≥ 0 and w has at most q other non-neighbours.
- Y is independent along U, so t = |Z| − |Y| ≥ 0.
- |Y| = n − |Z| ≥ a+4−b+q ≥ q+4, hence t ≤ b−4−2q.
- At most bq/(b−1) < q+1 vertices of Y have fewer than two neighbours in P, so some y ∈ Y has two.

Follow U from y through c ≥ 1 vertices S = (s_1, …, s_c) of Z to the next y' ∈ Y. The gaps between consecutive vertices of Y have total excess t, so c ≤ t+1 ≤ b−3−2q. Choose distinct w ~ y and w' ~ y' in P. Replace S by a Hamiltonian w–w' path of H[P], chosen below. Then reinsert S as a path into an arc x→x' with x, x' ∈ U. Each vertex of Z has at most a−b non-neighbours in U, so at least (N−c) − (b+1) − 2(a−b) ≥ 3+b−c > 0 arcs are available.

*Cost.* Number from y. Let D be the number of descents along w, …, w', y'. The length of S is unchanged, so the change in W is D + (X − X')/N, where X = d(x, s_1) + d(s_c, x') − d(x, x') and X' is the same expression with y, y'. Both are congruent to d(s_c, s_1) mod N and lie in (−N, 2N).
- c = 1: both are 0 or N, so the change is at most D+1. H[P] has a Hamiltonian w–w' path that is not decreasing: if a path w, p_2, … is decreasing, take a neighbour of w other than p_2 and w', and continue through P∖w, which is Hamilton-connected. Then D ≤ b−1.
- c ≥ 2: the difference is at most 2N, so the change is at most D+2. Now 2q ≤ b−5, and some path has two ascents inside P, as follows, so D ≤ b−2. If b ≤ 6 then q = 0, H[P] is complete, and the interior can be put in increasing order. If b ≥ 7, the interior has b−2 ≥ 5 vertices and minimum degree ≥ b−3−q ≥ 4, so it has two disjoint edges. Direct them upwards and contract each to one vertex, with in-neighbours from its tail and out-neighbours from its head. The resulting digraph on n' = b−2 vertices has semidegrees ≥ n'−1−q ≥ (n'+1)/2, so it is Hamilton-connected (Overbeck-Larisch).

In both cases W grows by at most b and ends at most a+1. ∎

**Failed approaches.** Joining blocks by shortest H-edges bounds only the *total* load on C (`layout_check.py` and the first version of this file have details). Random connector directions gave N−δ+1/2 at best. In the first draft of the last step, the cost of moving S was taken as D+1 for every c; the fuzz test rejected this, because descents inside S depend on where the numbering starts.

## 3. Missing edges

**Theorem 2.** Let s be the largest integer with s(s−1)/2 ≤ m. Then ρ(N; m) = s for every m ≥ 1 and N ≥ 3m+2. More precisely, ρ(H) ≤ deg(M) + 1 for every M with m edges, where deg(M) is the degeneracy of M.

*Proof.* Let D = deg(M). A subgraph of minimum degree D has at least D(D+1)/2 edges, so D+1 ≤ s. The clique K_s gives the lower bound (extra edges only increase ρ).

Start with the vertices of degree 0 in M, at least N−2m ≥ m+2 of them, in C order: W = 1. Add the others so that each v has at most D non-neighbours among the vertices already present. Keep W ≤ D+1.
- If W ≤ D, insert v into an arc with both ends adjacent to it. At most 2D ≤ m+1 arcs are excluded.
- If W = D+1, the run argument replaces a path P ⊆ M(v) of b vertices by v and lowers W by b. If b ≥ 1, reinsert P as one path p_1 > … > p_b into an arc x→x' with x ~ p_1, x' ~ p_b. At most deg_M(p_1) + deg_M(p_b) ≤ m+1 arcs are excluded, and the tour still contains all ≥ m+2 starting vertices. With the numbering started after v, P has length (b−1)N − d(p_b, p_1), and d(x, p_1) + d(p_b, x') − d(x, x') ≤ d(p_b, p_1) + N, since the two sides are congruent mod N and the left side is below 2N. So W grows by at most b. ∎

**Any N.** For every Hamiltonian H, ρ(H) ≤ 4√m + 1. Let τ = 2√m, a = ⌊τ⌋ and B = {v : deg_M(v) > τ}, so |B| ≤ 2m/τ. Every edge costs at most w/2, where w = w(C_min). If N ≤ 4|B| + 2a + 2, then ρ ≤ N/2 ≤ 2|B| + a + 1. Otherwise:
1. Take a Hamiltonian cycle Q of H. The Q-edges meeting B form at most |B| paths with ends outside B, with at most 2|B| edges.
2. Chain them through link vertices. Each link must avoid at most 2a non-neighbours of the ends it joins, so it exists.
3. The rest R has |R| ≥ N − 4|B| ≥ 2a+3, so by Theorem 1 H[R] has a tour of cost at most (a+1)w.
4. Open that tour at an edge whose first end is adjacent to the start of the chain and whose second is adjacent to its end. At most 2a < |R| edges are excluded.

At most 4|B| edges are added, costing at most 2|B|w. So ρ ≤ 2|B| + a + 1 ≤ 4√m + 1. ∎

## 4. Uniquely Hamiltonian supergraphs

Let p = ⌈N/2⌉ and k = ⌊N/2⌋. Take a clique on a_1, …, a_p and independent b_1, …, b_k, with b_1 ~ a_1; b_i ~ a_j for 2 ≤ j ≤ min(i+1, p); and, if N is even, b_k ~ a_1.

It has exactly one Hamiltonian cycle. b_1 has neighbours a_1, a_2 only, so both edges are forced. Inductively, for i ≥ 2, a_2, …, a_{i−1} are already full and a_i has one forced edge. So b_i must use a_i and a_{i+1}. For N even, b_k is left with a_k and a_1. For N odd, the remaining edge is a_p a_1. In both cases the cycle is forced, and the count is C(p, 2) + k(k+1)/2 + 1 = ⌊N²/4⌋ + 1.

That no graph does better is Sheehan's theorem. Barefoot and Entringer showed the extremal graphs are not unique: for every n ≥ 7 there are exactly 2^(⌈n/2⌉−4) (as reported in search extracts of [arXiv:1812.05650](https://arxiv.org/abs/1812.05650); the originals and that paper were not read). The exhaustive check below agrees for N ≤ 7. So a dense answer is known, and nothing in this section is claimed as new.

The minimum degree of the family is 2. The same extracts report uniquely Hamiltonian graphs with all degrees 4 or 14 (Fleischner). How large the minimum degree can be is an open research area, and no progress on it was made here. No graph with N ≤ 7 exceeds 2.

## 5. Held–Karp certificates

Fix w and C_0. Call E⁺ *safe* if C_0 is an optimal tour in C_0 ∪ E⁺, and *certified* if node potentials and subtour duals (y_S ≥ 0) have zero reduced cost on C_0, non-negative reduced cost on E⁺, and y_S > 0 only for sets C_0 crosses twice. By LP duality and complementary slackness, E⁺ is certified exactly when C_0 is an optimal solution of the subtour LP on C_0 ∪ E⁺. Certified implies safe.

Hence if C_0 is an optimal tour of K_N, everything is safe, and everything is certified exactly when the subtour LP on K_N is tight. The converse fails on the prism instance (two unit triangles joined by a matching of length 1/2, shortest-path metric): LP 9/2, optimum 5. There all 9 edges outside an optimal C_0 are safe, but at most 8 can be certified together.

`safe_edges.py certify` computes both maxima exactly by hitting sets. Random instances, N = 8, 20 edges outside C_0, 10 trials per row:

| Metric | C_0 | mean w(C_0)/opt | mean largest safe | mean largest certified |
|---|---|---|---|---|
| Euclidean | optimal | 1 | 20 | 20 |
| Euclidean | 10 tours rank above it | 1.107 | 17.6 | 17.6 |
| Euclidean | 100 rank above it | 1.258 | 14.9 | 14.9 |
| shortest-path | 10 rank above it | 1.048 | 18.7 | 18.7 |
| shortest-path | 100 rank above it | 1.130 | 16.9 | 16.9 |
| weights 1 and 2 | 10 rank above it | 1.069 | 19.3 | 19.3 |
| weights 1 and 2 | 100 rank above it | 1.175 | 17.7 | 17.7 |

The two agreed in all 90 trials. This is small N, where the LP is usually tight, and says little about large N.

## Computation

`blocking_lp.py` evaluates the cut game. These are numerical LP values, identified with the nearby fraction.
- All H with N = 4, 5, 6, 7: the maximum for every a equals min(⌊N/2⌋, a+1), and the maximum for every m ≥ 1 equals min(⌊N/2⌋, s) with s the largest integer such that s(s−1)/2 ≤ m. For N = 5 and 6 the full metric LP, which does not use the lemma, gives the same table.
- All H with N = 8 and 1 ≤ m ≤ 5: the maximum is 2, 2, 3, 3, 3, again the clique bound.
- a = 1 with N = 8, 9 and a = 2 with N = 8, over all edge-maximal M, also agree with Theorem 1.
- Mixed cuts beat every single cut for 5 graphs H on 6 vertices and 29 on 7, but never at the maximum.

`insertion.py` runs the proofs of Theorems 1 and 2 literally and asserts the inequalities they use.
- `degree`: 6000 random and adversarial M, 1 ≤ a ≤ 9, N from 2a+4. Every tour had W ≤ a+1.
- `stuck`: the stuck state never arose in those runs, so 20000 were built directly (4 ≤ b ≤ 10). All were resolved, with segments of 1 to 7 vertices; about 91% had c = 1.
- `edges`: 20000 M with 1 ≤ m ≤ 15 and N = 3m+2. Every tour had W ≤ degeneracy + 1.
- `search`: an exact search that does not use the proof. 1000 random and adversarial M for each of 20 pairs (N, a) with a ≤ 5 and N ≤ 14. All have a tour with W ≤ a+1, and the clique has none with W ≤ a.

`layout_check.py` belongs to the superseded block argument.

`safe_edges.py unique` confirms that the section 4 family has one Hamiltonian cycle and ⌊N²/4⌋ + 1 edges for 4 ≤ N ≤ 14, and checks every graph with N ≤ 7.

## Status

Sections 1–3 are proved on paper, not refereed and not formalized. Two web searches (the metric ratio with missing edges; Hamiltonian cycles with few descents) found no prior work, which is weak evidence. Cited and not reproved: the theorems of Dirac, Ore and Overbeck-Larisch. Section 4 is known up to the choice of proof. Section 5 is a standard LP duality observation plus a small experiment.

## Open

- Fixed m with N < 3m+2. Is ρ(N; m) = min(⌊N/2⌋, s)? True for N ≤ 7 by LP, and for N = 8, m ≤ 5.
- For which H with N < 3m+2 does ρ(H) ≤ degeneracy(M) + 1 fail? It can: by LP, N = 6 with M = {01, 14, 15, 25, 35} and N = 7 with M = {02, 12, 13, 14, 25, 26} are trees (degeneracy 1) with ρ = 3. They are the only failures for N = 5, 6, 7 up to isomorphism.
- The highest minimum degree of a uniquely Hamiltonian graph on N vertices.
- Certified against safe at larger N, where integrality gaps are common.
