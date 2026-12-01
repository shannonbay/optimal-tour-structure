# How much can missing edges cost?

Issue #21. H = K_N ∖ M is a Hamiltonian graph, and ρ(H) is the supremum over metric weights of (best tour in H)/w(C_min). Let ρ_δ(N) be the maximum of ρ(H) over H with minimum degree at least δ, and ρ(N; m) the maximum over |M| = m. Let a be the maximum degree of M, so minimum degree δ means a = N−1−δ.

**Results**
1. *Cut game.* ρ(H) is the value of a linear program over arc cuts of a cycle. ρ(H) ≤ ⌊N/2⌋ always.
2. *Minimum degree.* ρ_δ(N) = min(⌊N/2⌋, N−δ) for every δ. The independent-set construction is extremal.
3. *Missing edges.* Let s be the largest integer with s(s−1)/2 ≤ m. ρ(N; m) = min(⌊N/2⌋, s) for every N ≥ 3 and 1 ≤ m ≤ C(N, 2) − N: the clique is extremal. Machine-checked in Lean.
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

**Proposition.** If N ≥ 2a+2 and M has maximum degree ≤ a, then H has a Hamiltonian cycle with W ≤ a+1. More generally this holds for H[S] for any set S of at least 2a+2 vertices on the circle, each with at most a non-neighbours in S.

*Proof* (the one checked in Lean). Induction on |S|. For |S| ≤ 2a+3, Dirac's theorem gives a cycle, and reversing it if necessary gives W ≤ ⌊|S|/2⌋ = a+1.

Let |S| ≥ 2a+4. Write M(x) for the non-neighbours of x. A *state* is a cycle U in H[S] with W(U) ≤ a+1−b, where b is the number of vertices it misses. Since W(U) ≥ 1, b ≤ a. A state with b = 0 is what we want.

*Cost of a path.* Putting a path of k vertices into a step of a cycle adds at most k to W, since d(x, z) + d(z, y) is d(x, y) or d(x, y) + N.

*A state exists.* Remove a vertex v and take a cycle T of H[S−v] with W(T) ≤ a+1 and n = |S|−1 vertices. If W(T) ≤ a, T is a state. Let W(T) = a+1. A step x→y passes over v if d(x, v) + d(v, y) = d(x, y), and otherwise the left side is larger by N. Summing over T, whose vertices satisfy d(x, v) + d(v, x) = N, exactly n − W(T) = n − a − 1 steps do not pass over v. T has at least n − a vertices outside M(v), and they cut T into that many windows. So some window, from u to u' through b vertices of M(v), has every step passing over v. Summing over the window, its length is d(u, v) + d(v, u') + bN. Replacing it by u, v, u' lowers W by b, and gives a state missing b vertices.

*A state that misses something can be enlarged.* Suppose U is a state that cannot, with P the missing vertices, b = |P| ≥ 1 and n = |U| = |S| − b ≥ 2a+4−b. Adding k vertices and increasing W by at most k keeps a state.
1. No step of U has both ends adjacent to the same w ∈ P. So M(w) ∩ U has at least n/2 vertices, and w has at most a − n/2 ≤ b/2 − 2 non-neighbours in P. In particular b ≥ 4, and any two vertices of P have a common neighbour in P.
2. No step x→y has x ~ w and y ~ w' with w ≠ w' in P: insert w, a common neighbour, w'.
3. So every step has an end in Z, the vertices of U with no neighbour in P. Let Y be the other vertices of U and r = a − |Z|. Each w ∈ P has at most r non-neighbours outside Z. |Y| ≤ |Z|, and |Y| = n − |Z| ≥ a+4−b+r ≥ r+4. Hence 2r ≤ b−4.
4. Some y ∈ Y has two neighbours in P. Otherwise |Y|(b−1) ≤ br, but |Y| ≥ r+4 and r < b.
5. Follow U from y through c ≥ 1 vertices S' of Z to the next y' ∈ Y. No two vertices of Y are consecutive, so c + |Y| ≤ |Z| + 1, which gives c ≤ b − 3 − 2r.
6. Choose distinct w ~ y and w' ~ y' in P and let I = P∖{w, w'}. |I| = b−2 ≥ 2r+2, and vertices of I have at most r non-neighbours in I. By induction H[I] has a Hamiltonian cycle Q with W(Q) ≤ r+1.
7. Open Q at a step x→x' with x ~ w' and x' ~ w, and replace S' by the path w, x', …(along Q)…, x, w'. This adds b − c > 0 vertices. It is enough that W grows by at most b − c. Using d(y, w) + d(w, x') ≤ d(y, x') + N and d(x, w') + d(w', y') ≤ d(x, y') + N, the growth is at most r + 3 plus (d(y, x') + d(x, y') − d(y, y') − d(x, x'))/N, which is at most 1.
   - r ≥ 1: at most 2r < |I| steps of Q are unusable, and r + 4 ≤ 2r + 3 ≤ b − c.
   - r = 0: every step is usable, and H[P] is complete. Choose one passing over y, which exists because W(Q) ≥ 1. Then the extra term is at most 0, and 3 ≤ b − c. ∎

**Failed approaches.** Joining blocks by shortest H-edges bounds only the *total* load on C (`layout_check.py`). Random connector directions gave N−δ+1/2 at best. An earlier version of the enlarging step put S' back as a path as well, needed the theorems of Ore and Overbeck-Larisch, and in its first draft undercounted the cost of moving S' when |S'| ≥ 2. `insertion.py` follows that earlier (corrected) version.

## 3. Missing edges

**Theorem 2.** Let s be the largest integer with s(s−1)/2 ≤ m. Then ρ(N; m) = min(⌊N/2⌋, s) for every N ≥ 3 and every m with 1 ≤ m ≤ C(N, 2) − N (for larger m no H is Hamiltonian). Moreover, if H is Hamiltonian, m < s(s+1)/2 and N ≥ 2s, then for *every* tour C, H has a Hamiltonian cycle with W ≤ s.

In particular ρ(N; m) < √(2m) + 1 for every N.

**Lower bound.** Let s' = min(⌊N/2⌋, s). Since s' ≤ N/2, some tour avoids all edges inside a set of s' vertices. Delete those s'(s'−1)/2 ≤ m edges and then any others outside the tour, m in all. Section 2's cut metric gives ratio at least s'.

**Upper bound.** If ⌊N/2⌋ ≤ s, section 2 gives ⌊N/2⌋. Otherwise N ≥ 2s+2, and the following proposition applies.

**Proposition.** Let P(n, s) say: if n ≥ max(3, 2s) points lie on the circle, s ≥ 1, and H is a Hamiltonian graph on them missing m < s(s+1)/2 edges, then H has a Hamiltonian cycle with W ≤ s. P(n, s) holds for all n, s.

The proof is by induction on n. If n ≤ 2s+1, reverse any Hamiltonian cycle if necessary. If M has maximum degree ≤ s−1, use section 2's proposition with a = s−1. So from now on n = 2s+2+k with k ≥ 0, and v is a vertex of largest M-degree g(v) ≥ s. Write d = n−1−g(v) for its degree in H, which is the minimum degree. Since m ≥ s, s ≥ 2. "Degree" without qualification means degree in H, and *gain(K)* is the number of missing edges that touch K.

Let L(t) = L_s(t) = ts − t(t−1)/2. Three facts:
- L(s) = L(s+1) = s(s+1)/2 > m, and L_s(t) + L_{s−t}(u) = L_s(t+u).
- If gain(K) ≥ L(t), then at most (s−t)(s−t+1)/2 − 1 missing edges avoid K.
- (Chvátal) A non-Hamiltonian graph on p ≥ 3 vertices has i vertices of degree ≤ i, for some 1 ≤ i < p/2 (call them a *low set*). They touch at least i(p−1−i) − i(i−1)/2 missing edges.

**Cost of a path.** A path x…y of j ≥ 2 vertices, in one of its two directions, can be put into a step z→z' (z ~ x, y ~ z') raising W by at most f(j) = ⌊j/2⌋ + 1. *Proof.* Closing the path up by y→x gives winding w one way and j−w the other, so choose the direction with w ≤ ⌊j/2⌋. And d(z, x) + d(y, z') − d(z, z') ≤ d(z', x) + d(y, z') ≤ d(y, x) + N. ∎

**Low sets are small.** Suppose s₀ ≥ 1, and a graph on p ≥ 2s₀+2 vertices misses fewer than s₀(s₀+1)/2 edges and has a low set of i vertices. Then 2i ≤ s₀. *Proof.* φ(i) = i(p−1−i) − i(i−1)/2 is concave in i. At i = (p−1)/2 it is (p²−1)/8, and at i = (s₀+1)/2 it is (s₀+1)/2·(p − (3s₀+5)/4) ≥ (s₀+1)(5s₀+3)/8. Both are at least s₀(s₀+1)/2. ∎

**Stripping lemma.** H has a Hamiltonian cycle with W ≤ s if one of these holds:
- (A) some set B of b vertices has gain(B) ≥ L(2b), where 2 ≤ 2b ≤ s+1;
- (B) a Hamiltonian cycle of H contains a path y, v, y' with gain({y, v, y'}) ≥ L(2) = 2s−1 and g(v) ≥ s.

*Proof.* Let Q be any Hamiltonian cycle of H, in case (B) the given one. Keep a set X of vertices, a core K ⊆ X, and integers b, q. Let t = 2b+q, R the complement of X, n₀ = |R|, s₀ = s−t. Initially q = 0, K = B (in (B), K = {v} and b = 1), and X is K with its Q-neighbours. The components of X along Q are called *paths*. The invariants are
1. |X| ≤ 3b+2q, there are at most b paths, and the costs f(j) of the paths sum to at most t;
2. no end of a path is in K;
3. gain ≥ L(t), where gain means gain(K), or in case (B), until it is dropped below, gain(K ∪ {y, y'}).

Adding a vertex and its Q-neighbours to X raises the total cost by at most 2, whether the new vertices start, extend or merge paths, since (j+1)/2 ≤ f(j) ≤ j/2+1. By 3 and m < L(s) = L(s+1), t is neither s nor s+1. It will be seen that t never jumps past s, so t ≤ s−1. Hence s₀ ≥ 1, and n₀ ≥ 2s+2+k−3b−2q = 2s₀+2+k+b. By 3, fewer than s₀(s₀+1)/2 edges are missing inside R.

*Step 1: H[R] has a low set I, |I| = i.* Add I to K, I and its Q-neighbours to X, and i to b. By the previous paragraph 2i ≤ s₀, so t ≤ s. The new gain lies inside R. It is enough that i(n₀−1−i) − i(i−1)/2 ≥ L_{s₀}(2i) = 2is₀ − i(2i−1). As n₀ ≥ 2s₀+2+k+b, the difference is at least i(k+b+½) + i²/2 > 0.

*Step 2: no low set, but some path with ends x, y has at least n₀−b+1 missing edges from {x, y} to R.* Add x, y to K, the next vertex of Q beyond each end to X (they are distinct and in R, as n₀ ≥ 4), and 1 to q. A path that grows by two vertices, or also merges with others, raises the total cost by at most 1. The missing edges counted join R to {x, y}, which is outside K, so they are new. There are at least n₀−b+1 ≥ 2s₀+3+k of them, and s₀ = L_{s₀}(1) are needed.

*Step 3: neither.* R shrinks at each step, so this is reached. H[R] is Hamiltonian, and by induction (n₀ ≥ 2s₀) it has a Hamiltonian cycle T with W(T) ≤ s₀. Each path is blocked from at most n₀−b of the n₀ steps of T, and there are at most b paths, so distinct steps can be assigned greedily. The result has W ≤ s₀ + t = s.

*The bonus in case (B).* When Step 2 is first applied to a path with y or y' as an end, the edges it counts may be among those already counted at y, y'. From that moment, stop counting the gain at {y, y'}. Invariant 3 still holds: let Φ = gain(K) − L(t) + s₀, without the bonus. Initially Φ ≥ s − (2s−1) + (s−2) = −1. Step 1 changes Φ by at least i(k+b+½) + i²/2 − 2i ≥ 0, because b, i ≥ 1. Other Steps 2 change it by at least (s₀+3+k) − 1 > 0. So just after the step in question, gain(K) − L(t) ≥ Φ + 3 + k ≥ 2, with Φ taken just before it. ∎

**Conclusion of the proposition.**

(a) *d ≤ k+2.* gain({v}) = n−1−d ≥ 2s−1 = L(2). Use (A).

(b) *d ≥ k+3, and H−{v, y} is Hamiltonian for y = y₁ or y_d,* where y₁, …, y_d are the neighbours of v in order around the circle starting from v. Take y = y₁. H−{v, y₁} misses at most m − s < s(s−1)/2 edges, and n−2 ≥ 2(s−1), so by induction it has a cycle T' with W ≤ s−1. Let x be another neighbour of v and x→x⁺ its step. If y₁ ~ x⁺, replace the step by x, v, y₁, x⁺. The circular order is x, v, y₁, so d(x, v) + d(v, y₁) + d(y₁, x) = N, and the growth d(x, v) + d(v, y₁) + d(y₁, x⁺) − d(x, x⁺) is at most N. This gives W ≤ s. Otherwise y₁ has at least d−1 non-neighbours, the vertices x⁺. In the same way, putting y_d, v into the step before x finishes the proof unless g(y_d) ≥ d−1.

(c) *d ≥ k+3, and H−{v, y} is not Hamiltonian* (y = y₁ or y_d). It has a low set I of i vertices. They have degree ≤ i+2 in H, so d ≤ i+2. Let B = {v} ∪ I: gain(B) ≥ (i+1)(n−3−i) − i(i−1)/2, which exceeds L(2i+2) by at least (i+1)(k+i) − i(i−1)/2 > 0. "Low sets are small" for s−1 and n−2 gives 2i ≤ s−1, so 2|B| ≤ s+1. Use (A).

(d) *Otherwise g(y₁), g(y_d) ≥ d−1.* At most one missing edge joins y₁ and y_d, so gain({y_d, v, y₁}) ≥ (n−1−d) + 2(d−1) − 1 = 2s+k+d−2 ≥ 2s−1. If H has a Hamiltonian cycle containing the path y_d, v, y₁, use (B).

(e) *If it does not,* let G be H−v with the edge y₁y_d added if absent, p = n−1 vertices. G has no Hamiltonian cycle through that edge. Join non-adjacent pairs with degree sum ≥ p+1 repeatedly. This does not create one (Bondy–Chvátal: there are at least two places to cross over, and one is not the fixed edge), so the result is not complete. In it take a non-adjacent pair u, w with the largest degree sum, deg u ≤ deg w. The sum is at most p, so deg u ≤ p/2. Every non-neighbour of w has degree ≤ deg u, and there are p−1−deg w ≥ deg u − 1 of them. So with i = deg u − 1 ≥ d−2 ≥ 1 there are i vertices of degree ≤ i+1 in H−v, and i ≤ (n−3)/2. They have degree ≤ i+2 in H, so d ≤ i+2, and gain({v} ∪ I) is bounded as in (c). To use (A), 2i ≤ s−1 is needed. The i vertices touch at least ψ(i) = i(n−3−i) − i(i−1)/2 missing edges of H−v, which has at most s(s−1)/2 − 1. ψ is concave, and at i = (n−3)/2 and i = s/2 it is at least (4s²−1)/8 and s(5s−2)/8. Both are at least s(s−1)/2, so i < s/2. ∎

**Remark.** When m ≤ n−3, part (b) alone suffices, for any d: H−{v, y₁} misses at most m−s ≤ n−5 edges, so it is Hamiltonian (Ore), and g(v) + g(y₁) ≥ (n−1−d) + (d−1) = n−2 > m is impossible.

**Degeneracy.** For N ≥ 3m+2 the clique bound can be sharpened: ρ(H) ≤ D+1, where D is the degeneracy of M. A subgraph of minimum degree D has at least D(D+1)/2 edges, so D+1 ≤ s.

*Proof.* Let B be the set of vertices of degree 0 in M, and g(p) the degree of p in M. The other 2m − g(p) edge-ends of M lie outside p, so at most 1 + 2m − g(p) vertices are outside B. Hence |B| ≥ m + 1 + g(p) ≥ 2g(p) + 1 for every p.

Start with B, in C order: W = 1. Add the other vertices so that each v has at most D non-neighbours among the vertices already present. Keep W ≤ D+1.
- If W ≤ D, insert v into a step with both ends adjacent to it. At most 2g(v) < |B| steps are excluded.
- If W = D+1, the window argument of section 2 replaces a path P ⊆ M(v) of b vertices by v and lowers W by b. If b ≥ 1, reinsert P as one path, from p to q, into a step x→x' with x ~ p and q ~ x'. At most g(p) + g(q) < |B| steps are excluded, and all of B is still in the cycle, because P contains no vertex of B. Putting a path of b vertices into a step adds at most b to W. ∎

(The first version of this proof excluded at most m+1 steps, which is wrong when p = q. The bound on |B| repairs it.)

**Failed approaches.** Deleting the high-degree vertices of M and reinserting the Q-paths around them costs 2 for each isolated one, while its missing edges may pay for little more than 1. This is why v is treated separately in (b) to (e). Fixing the deleted set in advance does not work either: what remains need not be Hamiltonian, and a path can have ends that fit nowhere. Both failures produce many new missing edges, which is what Steps 1 and 2 use.

An earlier bound, ρ ≤ 4√m + 1 for every Hamiltonian H, is superseded.

### When does ρ(H) exceed degeneracy + 1?

Write D for the degeneracy of M. For N ≥ 3m+2, ρ(H) ≤ D+1. For smaller N this can fail, and not only for small N.

**A family for every D.** Let D ≥ 1 and p + q = D+1 with p, q ≥ 1. Split the vertices into U, W, A, B with |U| = p, |W| = q, |A| ≥ q+1, |B| ≥ p+1. Let M consist of all pairs inside U ∪ W, all U–A pairs and all W–B pairs. Then M has degeneracy D, H is Hamiltonian, and ρ(H) ≥ D+2. It exists for every N ≥ 2D+4.

*Proof.* M contains K_{D+1}, so its degeneracy is at least D. Vertices of A and B have p, q ≤ D edges of M, and removing them leaves K_{D+1}, so it is D. For a Hamiltonian cycle, alternate U with p+1 vertices of B, alternate W with q+1 vertices of A, and join up through A ∪ B, which is complete in H. Now take the cut S = U ∪ A against W ∪ B. A vertex of U has H-neighbours only in B, and a vertex of W only in A. So the 2(D+1) tour edges at U ∪ W are distinct and all cross. Every H-edge between U ∪ B and W ∪ A joins A to B, so a tour has at least two of those, and they cross too. Every tour crosses at least 2(D+2) times, and a tour C with S as an arc crosses twice. ∎

For D = 1 these are the *double stars*: spanning trees M with exactly two non-leaves u, w, each adjacent to at least two leaves. The exceptions with N = 6 and 7 found earlier are double stars.

**Theorem 3 (forests).** Let M be a forest with H Hamiltonian, N ≥ 6. Then ρ(H) > 2 if and only if M is a double star.

The weight-independent statement has one more exception. A *spider* is a star with centre u and N−3 leaves, two of which, z and z', carry one further pendant vertex each.

**Proposition.** Let M be a forest with H Hamiltonian, N ≥ 6. Every cyclic order has a tour with W ≤ 2, unless M is a double star or a spider.

*Proof.* Induction on N. The cases N ≤ 10 were checked exhaustively (`degeneracy.py theorem`); only N ≤ 9 is used. Let N ≥ 10, with M not a double star or spider, and let g be the M-degree. M has at most N−1 edges. Call two vertices *consecutive* in C−x if they are neighbours on the circle with x removed.

*Fact 1.* If N' ≥ 7, M' is a forest on N' vertices and every M'-degree is at most N'−3, then K ∖ M' is Hamiltonian. Otherwise Chvátal gives i vertices, 2 ≤ i < N'/2, with M'-degree ≥ N'−1−i. They touch at least i(N'−1−i) − (i−1) > N'−1 edges.

*Fact 2 (deletion).* Let z have M-degree at most 1, and suppose H−z has a tour with W ≤ 2. Then H has one too, unless z has an M-neighbour q, C−q is a tour of H−q, and no two consecutive vertices of C−q are both H-neighbours of q (in particular g(q) ≥ (N−1)/2). *Proof.* If W = 1, put z into a step; at most two are excluded. If W = 2, the window argument of section 2 replaces a path of M-neighbours of z by z and lowers W by its length. If the path is empty, we are done. If it is q, the new cycle has W = 1 and so is C−q. Putting q between two consecutive neighbours gives W ≤ 2. ∎

1. *Some u has g(u) = N−3.* Let v, x be its H-neighbours, named so that the circular order is x, v, u. Let R be the other vertices. M has at most two edges besides those at u, none inside R (that would make a triangle with u), so R in circular order is a cycle of H. Let r be the number of vertices of R on the arc from x to v. Putting the path v, u, x into any of the r+1 steps of R that start, end or lie on that arc gives W = 2: the path closed up has winding 1, and d(a, v) + d(x, b) = d(a, b) + d(x, v) for such a step a→b. A step a→b is excluded only by edges va, xb of M, and each excludes at most one step. So we are done unless r ≤ 1 and all are excluded.
   - r = 1, steps a→m→b: M contains one of va, xm and one of vm, xb. {va, vm} and {xm, xb} would close cycles with u. {xm, vm} makes M a double star. {va, xb} makes it a spider.
   - r = 0, one step a→b: both v, u, x and x, u, v can be put there with W = 2. All are excluded only if M contains one of va, xb and one of xa, vb. {va, vb} and {xa, xb} close cycles, and {va, xa}, {xb, vb} make M a double star.
2. *All g ≤ N−4, and g(u) = N−4 for some u.* Let o₁, o₂, o₃ be its H-neighbours in circular order from u. M has at most three other edges. Let z be a leaf of M adjacent to u (at most three M-neighbours of u have another edge). H−z is Hamiltonian by Fact 1. M−z is not a spider (u has degree N'−4, N' = N−1, and no other vertex has degree N'−3). It is not a double star, or M would be one. By induction and Fact 2 we may assume that C−u is a tour of H−u and no two oᵢ are consecutive in it. Let R be all vertices except u, o₁, o₃. In circular order it is a cycle of H, as the only new steps join two M-neighbours of u. At least three vertices of R lie on the arc from o₁ to o₃, so there are at least four steps into which o₃, u, o₁ can be put with W = 2 as in 1. Each of the three other edges excludes at most one.
3. *All g ≤ N−5.* Deleting a vertex leaves a Hamiltonian graph (Fact 1), and never leaves a spider. Call q a *hub* if g(q) ≥ (N−1)/2. There are at most two hubs. Call z *free* if it is isolated in M, or a leaf whose neighbour is not a hub. If z is free and M−z is not a double star, use induction and Fact 2.
   - *No free vertex.* Every component of M has at least two leaves, all adjacent to hubs, so it contains a hub. If M is connected with one hub it is a star, and H is not Hamiltonian. If it is disconnected it has two stars, with at least N−1 edges, which is too many. So M is a path from hub u to hub w with leaves attached to u and w. Counting gives at most one inner vertex. With none, M is a double star. With one, c, both hubs have exactly (N−1)/2 M-neighbours. Let A, B be the leaves at u, w. Deleting a leaf of u, or of w, leaves neither exception. By Fact 2, in C−u the H-neighbours B ∪ {w} of u alternate with the others, A ∪ {c}, and in C−w the set A ∪ {u} alternates with B ∪ {c}. A vertex of A or B next to c would break one of these, so u and w are the neighbours of c, and up to reflection the order is u, c, w, a₁, b₁, …, a_k, b_k. Take the tour u, w, a₁, b₁, …, a_k, then c, b_k.
   - *A free z with M−z a double star*, with hubs u, w and leaf sets A, B, |A| + |B| = N−3, |A|, |B| ≥ 2. The degrees of u and w add up to N−1. If they differ, the smaller, say w, is not a hub. Delete a leaf of w other than the M-neighbour of z. What is left contains z isolated or on a path z, p, …, with three inner vertices, so it is not a double star. Use Fact 2. If they are equal, both are (N−1)/2, and the same deletion at u and at w gives, as above, that A ∪ {w} alternates with B ∪ {z} in C−u and B ∪ {u} with A ∪ {z} in C−w. So u and w are the neighbours of z, and up to reflection the order is u, z, w, b₁, a₁, …, b_k, a_k. Take the tour u, z, w, a₁, b₂, a₂, …, b_{k−1}, a_{k−1}, a_k, then b₁, b_k. It uses no pair of M, since z has no M-edge to u or w.

   In both tours W = 2. ∎

*Proof of Theorem 3.* Double stars have ρ ≥ 3 by the family. Otherwise the proposition gives ρ ≤ 2, except for spiders. By the proof of case 1 (for N ≥ 6), a spider has W ≤ 2 unless the circle without u is z, x, m, v, z', …, with vz, xz' ∈ M and u not between x and v. Then take the tour v, u, x, z, (backwards along the long arc to) z', m. Draw v→u, u→x and m→v forward and the other steps backward. Every edge of C is covered at most twice, so the tour weighs at most 2w(C). ∎

**D ≥ 2.** There is no such clean answer yet. For N = 8 and D = 2 there are 46 exceptions up to isomorphism, with ρ from 10/3 to 4, and not all come from the family above. For N ≤ 7 and D = 2 there are none. *Conjecture:* ρ(H) ≤ D+2 always. Theorem 3 gives it for D = 1. Hill climbing with N = 10, D = 2 (over cyclic orders, and over single balanced cuts) found no counterexample, which is weak evidence.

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

`insertion.py` runs the degeneracy argument of section 3, and an earlier version of the proof of Theorem 1, literally and asserts the inequalities they use.
- `degree`: 6000 random and adversarial M, 1 ≤ a ≤ 9, N from 2a+4. Every tour had W ≤ a+1.
- `stuck`: the stuck state never arose in those runs, so 20000 were built directly (4 ≤ b ≤ 10). All were resolved, with segments of 1 to 7 vertices; about 91% had c = 1.
- `edges`: 20000 M with 1 ≤ m ≤ 15 and N = 3m+2. Every tour had W ≤ degeneracy + 1.
- `search`: an exact search that does not use the proof. 1000 random and adversarial M for each of 20 pairs (N, a) with a ≤ 5 and N ≤ 14. All have a tour with W ≤ a+1, and the clique has none with W ≤ a.

`few_missing.py` runs the proof of Theorem 2 literally and asserts the inequalities it uses. It tests for a low set instead of for a Hamiltonian cycle, so it takes the low-set branches more often than the proof needs to.
- `proof`: 7200 random and adversarial M with the largest m for s, 2 ≤ s ≤ 7, 2s+2 ≤ n ≤ 2s+5. Parts (a) and (b) and the stripping lemma were reached. Parts (c), (d) and (e) never were, so only the written and Lean proofs cover them.
- `strip`: the stripping lemma completed 4992 times over starts of both types, 3 ≤ s ≤ 8, with 94 low sets, 19 ordinary blocked paths and 24 that dropped the bonus.
- `search`: exact search, not using the proof, on 1200 M of the same kind with s ≤ 5.

Exhaustive checks of W ≤ s, using only Theorem 1 and rotation symmetry to cut down the cases: every M with m = 2 and N = 6, 7; with m = 5 and N = 8 to 11; and with m = 9 and N = 10 (55,545,462 M with at least 4 missing edges at vertex 0). Smaller m with the same s follow by deleting more edges outside a tour. This used a throwaway Rust program that is not in the repository.

`degeneracy.py` covers the degeneracy question.
- `theorem`: every forest with H Hamiltonian and 6 ≤ N ≤ 10, over every cyclic order. Winding > 2 is forced exactly for double stars and spiders. (Forests below one that passes are not repeated.)
- `classify`: every M with degeneracy ≤ D and ρ > D+1, by exact winding search and then the cut-game LP. Run for D = 1, N = 6 to 9, and D = 2, N = 6 to 8. The LP values are numerical.
- `family`: the LP confirms ρ ≥ D+2 for every split with D ≤ 4, N ≤ 12, and the spider tour is checked for N ≤ 12.

The hill climbing was a throwaway script.

`layout_check.py` belongs to the superseded block argument.

`safe_edges.py unique` confirms that the section 4 family has one Hamiltonian cycle and ⌊N²/4⌋ + 1 edges for 4 ≤ N ≤ 14, and checks every graph with N ≤ 7.

## Status

Theorem 1 is machine-checked in Lean, with no `sorry` and standard axioms only: `min_degree_upper` and `min_degree_lower` in `lean/TourSuperclass/Blocking.lean`, using the proposition (`exists_good` in `Insertion.lean`) and Dirac's theorem, also proved there. The upper bound holds for pseudometrics and every tour C. The lower bound gives, for each η > 0, a metric space in which every tour of H costs at least min(⌊N/2⌋, N−δ) − η times some tour.

Theorem 2 is machine-checked for every N, with standard axioms only: `missing_upper` and `missing_lower` in `lean/TourSuperclass/Missing.lean`.
- `missing_upper`: in a finite pseudometric space, a loopless graph that contains a tour and misses exactly m edges, m < s(s+1)/2, contains a tour of length at most min(⌊N/2⌋, s) times any tour.
- `missing_lower`: if N ≥ 3, N + m ≤ C(N, 2), s ≥ 1 and s(s−1)/2 ≤ m, then for every η > 0 some metric space has a graph missing exactly m edges that contains a tour, and a tour C of positive length, such that every tour in the graph costs at least (min(⌊N/2⌋, s) − η)·C.

They use the weight-independent proposition (`few`), the stripping lemma (`Strip.lean`), and Chvátal's theorem with and without a prescribed edge (`Chvatal.lean`). The earlier `edges_upper` and `edges_lower` (N ≥ 3m+2, `Edges.lean`) have a separate proof. The Lean proof needs no bonus: in place of invariant 3 it keeps "fewer than s₀(s₀+1)/2 edges are missing inside R" and "at most s₀(s₀+3)/2 missing edges avoid K", which cover both starts. It found no gap in the written proof. The refinement with degeneracy in place of s − 1 is not formalized.

Theorem 3 is machine-checked too, with standard axioms only: `forest_upper` and `forest_lower` in `lean/TourSuperclass/ForestTour.lean`.
- `forest_upper`: in a finite pseudometric space on N ≥ 6 points, a loopless graph that contains a tour, and whose missing edges form an acyclic graph (Mathlib's `IsAcyclic`) that is not a double star, contains a tour of length at most 2 times any tour.
- `forest_lower`: if the missing edges contain a double star, then for every η > 0 some metric space on the same vertices has a tour C of positive length such that every tour in the graph costs at least (3 − η)·C. Neither a forest nor N ≥ 6 is assumed.

The definition to review is `DoubleStar`. It asks for hubs u, w joined by a missing edge, each with at least three missing edges, and every other vertex missing an edge to u or w. For a forest this is the double star above.

The Lean proof does not use the exhaustive check for N ≤ 9. Its induction starts at N ≤ 5, and it stops at "some vertex has exactly two neighbours", which case 1 settles directly. One finite check remains, for 7 vertices and a vertex with exactly 3 missing edges (`Seven.lean`). It is evaluated by the kernel (`decide +kernel`, not `native_decide`). The leaf z in case 2 comes from counting edges, for N ≥ 8. No gap was found in the written proof.

Not formalized: section 1, the degeneracy refinement, the family for D ≥ 2, and sections 4 and 5. They are proved on paper and not refereed. Two web searches (the metric ratio with missing edges; Hamiltonian cycles with few descents) found no prior work, which is weak evidence. Section 4 is known up to the choice of proof. Section 5 is a standard LP duality observation plus a small experiment.

## Open

- For D ≥ 2, which H have ρ(H) > degeneracy(M) + 1? Is ρ(H) ≤ degeneracy(M) + 2 always?
- The highest minimum degree of a uniquely Hamiltonian graph on N vertices.
- Certified against safe at larger N, where integrality gaps are common.
