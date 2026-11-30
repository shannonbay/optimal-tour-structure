# How much can missing edges cost?

Issue #21. H = K_N ∖ M is a Hamiltonian graph, and ρ(H) is the supremum over metric weights of (best tour in H)/w(C_min). Let ρ_δ(N) be the maximum of ρ(H) over H with minimum degree at least δ, and ρ(N; m) the maximum over |M| = m. Let a be the maximum degree of M, so minimum degree δ means a = N−1−δ.

**Results**
1. *Cut game.* ρ(H) is the value of a linear program over arc cuts of a cycle. ρ(H) ≤ ⌊N/2⌋ always.
2. *Minimum degree.* ρ_δ(N) = ⌊N/2⌋ for δ ≤ (N+1)/2. For larger δ, N−δ ≤ ρ_δ(N) ≤ 2(N−δ), and:
   - ρ_δ(N) ≤ a + 1 + a/(2a+3) < N−δ+1/2 if (2a+3) | N;
   - ρ_δ(N) < N−δ+1 if N = K(2a+3) + r with 0 ≤ r ≤ K (so for every N ≥ (2a+3)(2a+2));
   - for fixed a, limsup as N → ∞ is at most a + 1 + a/(2a+3).
3. *Missing edges.* s ≤ ρ(N; m) ≤ 4√(2m) + 2, where s is the largest integer with s(s−1)/2 ≤ m and s ≤ N/2 and 1 ≤ m ≤ C(N,2) − N (the upper bound always holds). So the growth is Θ(√m) while √(2m) ≤ N/2.
4. *Unique tours.* A uniquely Hamiltonian supergraph of C_0 has at most ⌊N²/4⌋ + 1 edges (Sheehan), attained by an explicit family below. Outerplanar graphs (2N−3 edges) are far from densest.
5. *Certificates.* Some C_0 ∪ E⁺ is certified by Held–Karp duals exactly when C_0 is an optimal solution of the subtour LP on C_0 ∪ E⁺. Certification can lose edges even when C_0 is optimal.

**Conjecture.** ρ_δ(N) = min(⌊N/2⌋, N−δ) for every δ ≥ 2: the independent-set construction is extremal. It is proved for δ ≤ (N+1)/2 only.

## 1. The cut game

Fix H and a cycle C. An *arc cut* of C is a split of the vertices into two arcs; its metric has distance 1 across and 0 inside.

**Lemma.** ρ(H) = max over C and over probability vectors λ on arc cuts of C of min_{T ⊆ H} Σ_S λ_S |T ∩ δ(S)|/2.

*Proof.* (≥) In the metric Σ λ_S δ_S every tour costs at least 2 and C costs 2, so C is optimal.

(≤) Take a metric with C optimal and edge lengths l on C. Each l_e is at most the sum of the others. Replacing every distance by the shorter arc length along C does not decrease any distance and keeps w(C), so the ratio does not decrease. Put C on a circle of circumference W = w(C). The shorter arc length between two points is the measure (total W/2, uniform) of the diameters separating them. No arc exceeds W/2, so almost every diameter separates some vertices, and it gives an arc cut. Hence the metric is Σ λ_S δ_S with W = 2Σ λ_S. ∎

Every tour has |T ∩ δ(S)| ≤ 2⌊N/2⌋, so ρ(H) ≤ ⌊N/2⌋. One cut does not always suffice. For N = 8 and M an 8-cycle, ρ = 9/4, while the best single cut gives 2.

## 2. Minimum degree

**Lower bound.** Let M be a clique on s = min(⌊N/2⌋, N−δ) vertices S. H is Hamiltonian because s ≤ N/2. Every tour crosses δ(S) 2s times, so ρ ≥ s. For δ ≤ (N+1)/2 this matches ⌊N/2⌋ from section 1. (For smaller δ use the same H.)

**Upper bound.** Let N ≥ 2a+4, equivalently δ > (N+1)/2. Fix C. The *load* of an edge e of C under a tour drawn along C is the number of tour edges spanning e. If a random T in H has expected load at most B on every edge of C, then E w(T) ≤ B·w(C) for all metrics.

Split C, at a uniformly random rotation, into consecutive blocks of sizes L_i ≥ 2a+3. Flip one fair coin.
- *Heads:* join the last vertex p of each block to its first H-neighbour q after p.
- *Tails:* join the first vertex q of each block to its last H-neighbour p before q.

At most a vertices are skipped, so each block gets an entry x among its first a+1 vertices and an exit y among its last a+1, with x before y. H restricted to a block of size L has minimum degree ≥ L−1−a ≥ (L+1)/2, so it is Hamilton-connected (Ore). Take any Hamiltonian x–y path in each block. Together these form a tour in H.

*Loads.* Consider a gap with j block vertices to its left and L−j to its right.
- If it separates x and y, the block path crosses it an odd number of times, at most 2min(j, L−j) − 1.
- If not, the path and the one connector spanning it cross it at most 2min(j, L−j) + 1 times, i.e. 2 more.

A gap between blocks is crossed once. So an edge e = (u, v) of C (u before v) has load at most the base value plus 2 for each connector spanning e that does not start or end a block at e.

Fix e. With heads, a connector that skips over e from a last vertex p ≠ u has p non-adjacent to u. So at most a of the N possible boundary positions do this. With tails the same holds with v. For each block boundary, over a uniform rotation, the expected number of extra spans of e is therefore at most a/N. Summing over blocks,

load(e) ≤ (1/N) Σ_i [ Σ_{j=1}^{L_i−1} (2min(j, L_i−j) − 1) + 1 + 2a ] = (1/N) Σ_i g(L_i), with g(L) = ⌊L²/2⌋ − L + 2 + 2a.

- g(2a+3)/(2a+3) = (2a²+6a+3)/(2a+3) = a + 1 + a/(2a+3).
- g(2a+4)/(2a+4) = (a+1)(a+3)/(a+2) = a + 1 + (a+1)/(a+2).

These give the three statements. For the general bound 2a+2: if N < 2(2a+3), use ⌊N/2⌋ ≤ 2a+2. Otherwise take K = ⌊N/(2a+3)⌋ ≥ 2 blocks of nearly equal size, each at most 3a+4, and g(L)/L ≤ L/2 − 1 + (2a+2)/L < 2a+2. ∎

**A failed sharpening.** Joining blocks by the shortest H-edge over each boundary gives *total* load at most (a+1)N over C, which looks like it proves the conjecture. It does not: the adversary may put all length on one edge, so every edge must be bounded separately. `layout_check.py` found a layout with a = 3, K = 3, r = 2 and load 4.24 > 4. When M consists of cliques on consecutive vertices, the connectors pile up on the edges between the cliques. A proof of the conjecture must choose the block boundaries or paths depending on M.

## 3. Missing edges

The lower bound is the clique K_s again. Extra missing edges needed to reach exactly m are taken inside the complement of a Hamiltonian cycle that avoids K_s; they only increase ρ. For the upper bound let τ = √(2m), a = ⌊τ⌋ and B = {v : deg_M(v) > τ}, so |B| ≤ 2m/τ. Write w for w(C_min); every edge costs at most w/2.

If N ≤ 4|B| + 2a + 2, then ρ ≤ N/2 ≤ 2|B| + a + 1. Otherwise:
1. Take a Hamiltonian cycle Q of H. The Q-edges meeting B form paths with both ends outside B: s ≤ |B| paths and at most 2|B| edges, covering B and at most 2|B| other vertices.
2. Chain the paths through s−1 new link vertices. Each link must avoid at most 2a non-neighbours of the two ends it joins, so it exists.
3. Let R be the rest. |R| ≥ N − 4|B| ≥ 2a+3 and every vertex of R misses at most a others, so by section 2 H[R] has a tour of cost at most (2a+2)w.
4. Open that tour at an edge, in a fixed direction, whose first end is adjacent to the start of the chain and whose second is adjacent to its end. At most 2a < |R| edges are excluded.

(If B is empty, step 3 alone is enough.) At most 2|B| + 2(s−1) + 2 ≤ 4|B| edges are added, costing at most 2|B|w. So ρ ≤ 2|B| + 2a + 2 ≤ 4m/τ + 2τ + 2 = 4√(2m) + 2. ∎

For m = 1 the issue's argument gives exactly 2.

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
- Conjecture cases outside the proved range: a = 1 with N = 6, 7, 8, 9, and a = 2 with N = 8, hold. These were checked on all edge-maximal M for N = 8, 9, which is enough because ρ only grows as edges are removed.
- Mixed cuts beat every single cut for 5 graphs H on 6 vertices and 29 on 7, but never at the maximum.

`layout_check.py` builds the tours of section 2 for 300 random and adversarial M (1 ≤ a ≤ 4, up to 3 blocks), over every rotation and both coins. All are valid tours of H and no load exceeds the bound. The bound is attained, so the looseness is in the layout and not in the counting.

`safe_edges.py unique` confirms that the section 4 family has one Hamiltonian cycle and ⌊N²/4⌋ + 1 edges for 4 ≤ N ≤ 14, and checks every graph with N ≤ 7.

## Status

Sections 1–3 are proved on paper, not refereed and not formalized. A brief web search found no prior work on the metric ratio with missing edges, which is weak evidence. Section 4 is known up to the choice of proof. Section 5 is a standard LP duality observation plus a small experiment.

## Open

- The conjecture for δ > (N+1)/2. The smallest unchecked cases are a = 1, N = 10 and a = 2, N = 9.
- The constant in √m: between √2 and 4√2 asymptotically.
- Is the clique extremal for every m?
- The highest minimum degree of a uniquely Hamiltonian graph on N vertices.
- Certified against safe at larger N, where integrality gaps are common.
