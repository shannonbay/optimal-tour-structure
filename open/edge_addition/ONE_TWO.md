# Sparse graphs containing a good tour: distances 1 and 2

Issue #30, continuing `GOOD_START.md`. Distances are 1 on the edges of a graph F on N vertices and 2 on all other pairs. Let ℓ(F) be the largest number of edges in a linear forest (disjoint paths) of F. Write opt = opt(K_N), so opt ≥ N, and opt = 2N − ℓ(F), or N if F is Hamiltonian.

**Question.** Can a polynomial-time algorithm find, for every δ > 0, a graph with O_δ(N) edges containing a tour of length at most (1+δ)·opt?

It is **open here**. What follows reduces it to sparsifying F, settles two kinds of F, rules out several natural constructions, and shows that the natural robust strengthening is false. The benchmark is 8/7, the best known approximation ratio (Berman and Karpinski, seen in a search extract), which gives a graph with N edges containing an 8/7 tour. An approximation better than 535/534 is NP-hard (same source), but a sparse graph need not reveal its best tour.

The linking lemma is machine-checked (`linking` and `linking_sparse` in `lean/TourSuperclass/Linking.lean`, standard axioms only). The rest is on paper, not refereed or formalized.

## 1. The length-2 edges cost nothing essential

**Lemma (linking).** Let b ≥ 6 and N ≥ b. There is a graph Z with O(bN) edges, depending only on N and b, such that every linear forest L on the N vertices has a subset L_0 with |L_0| ≥ |L| − 12N/b, and L_0 ∪ Z contains a tour that uses all of L_0.

*Proof.* Cut the vertices into M = ⌊N/b⌋ blocks of size between b and 2b. Z joins all pairs inside a block and between consecutive blocks. *Reserve* 6 vertices in each block, and delete the at most 12M edges of L at them. This is L_0. Its paths, other than the reserved vertices, are *pieces* (a piece may be one vertex).

Form a multigraph on the blocks with an edge for every piece, joining the blocks of its two ends (a loop if they agree). Add two copies of each edge between consecutive blocks, which makes it connected, and a third copy where needed to make all degrees even (the block graph is a path, so a suitable set of third copies exists). Take an Euler circuit. Follow it: at a piece, traverse the piece; on arriving in a block by a chain edge, visit one of its reserved vertices. A block gets at most 6 such arrivals. Put its unused reserved vertices in on the last visit to the block. Consecutive pieces end and begin in the same block, or a chain edge moves to the next block, so all joining edges are in Z. ∎

*The proof checked in Lean is simpler and gives a better constant.* Reserve 2 vertices per block instead of 6, and avoid Euler circuits. Process the blocks from the first to the last. In the current block, join pieces that end there until at most one is left. Lead its ends that lie in this block to the reserved vertices of the next block, so that no piece ends in this block any more. In the last block all pieces end in the same block, so join them into one and close it. If there were p paths covering all vertices, at most p + 4M edges of the tour are not path edges. So 12N/b can be replaced by 4N/b, and b ≥ 2 is enough.

**Corollary.** Let F' ⊆ F have ℓ(F') ≥ ℓ(F) − δN. With b = ⌈12/δ⌉ ≥ 6, F' ∪ Z contains a tour of length at most 2N − ℓ(F) + 2δN ≤ (1+2δ)·opt + O(1). Conversely, let a graph G contain a tour of length at most (1+δ)·opt, and let F' = F ∩ G. Then ℓ(F') ≥ ℓ(F) − 2δN − O(1).

So up to constants in δ, the question is whether one can compute F' ⊆ F with O_δ(N) edges and ℓ(F') ≥ ℓ(F) − δN. `linking.py` runs the proof on 3000 random forests.

## 2. Two kinds of F that are settled

**Sparse F.** If F has O(N) edges, F' = F works.

**Nearly regular F.** If F has a subgraph of maximum degree at most d with at least (1−η)dN/2 edges, then a tour of length at most (1 + η + O(d^{−1/3}))·N can be computed in polynomial time (with high probability). In particular a sparse graph containing it, with N edges.

*Proof.* Such a subgraph of largest size can be found by matching techniques. Every graph of maximum degree d decomposes into at most d/2 + O(d^{2/3}) linear forests, and the decomposition can be computed (Ferber, Fox and Jain, [arXiv:1809.04716](https://arxiv.org/abs/1809.04716), statement seen in a search extract; for d below a constant the claim is trivial). The largest has at least (1−η)(dN/2)/(d/2 + O(d^{2/3})) edges. Link its paths by arbitrary edges of length at most 2. ∎

For d-regular F this covers every d: for small d keep F, for large d the tour itself is nearly optimal.

## 3. Two constructions that fail

**Keeping q random edges at each vertex.** Let F be a Hamiltonian path on n vertices together with D further vertices, D = ηn, each joined to everything. ℓ(F) ≥ n − 1. A path edge is kept with probability at most 2q/(ηn), so for fixed q only O(q/η) path edges are expected to survive. Any other edge of a linear forest has an end in D, so ℓ(F') ≤ 2ηn + O(q/η) on average.

**A largest subgraph of maximum degree d.** Let S, T, t have m vertices each. F joins S to everything in T ∪ t, and T carries a path. Then ℓ(F) = 3m − 1. Every edge has an end in S or lies on the path, so a subgraph of maximum degree d has at most dm + m − 1 edges. One attains this by keeping the path, filling T up to degree d from S, and sending the remaining about 2m edges at S to only 2m/d vertices of t. Its linear forests have at most about 2m + 2m/d edges: a third is lost. Computed exactly (MILP, throwaway code): for (m, d) = (12, 4), (18, 6), (24, 6), ℓ drops from 35, 53, 71 to 29, 41, 55.

The choice of subgraph here is adversarial. A fairer rule (spreading the degrees) survives this example, and is analysed in section 5.

## 4. Where the difficulty is

Give every edge the capacity 1/k and every vertex the capacity 2, and maximize the total. The dual has half-integral optimal vertex prices, which split the vertices into S (price 1), R (price ½) and T (price 0). Edges inside T and between T and R are the only ones not covered by the prices. Each of them adds at least 1/(2k) to the dual value, which is at most N, so there are at most 2kN of them and **all can be kept**.

What remains is the edges at S and inside R. There the optimal fractional solution is spread over many edges and saturates S and R, so there is no shortage of edges. The trouble is that the best linear forest may also use T-edges, and which vertices of T it fills is not known. So the kept edges between S and T have to serve *every* set of vertices of T that may remain free, roughly as well as F does (and similarly inside R). The robust version asks: keep O_δ(N) edges H ⊆ F[S, T] such that for every T' ⊆ T the largest matching between S and T' in H is within δN of that in F.

**The robust version is false.** Goel, Kapralov and Khanna ([SODA 2012](https://www.cis.upenn.edu/~sanjeev/papers/soda12_matching.pdf), Lemma 7.2; the statement was read in the paper, its proof is deferred there to the full version and was not read) give, for every constant δ > 0, bipartite graphs on X and Y with |X| = n, |Y| = 2n whose edges are a union of k = n^Ω(1/log log n) induced 2-matchings M_1, …, M_k, each covering at least (½ − O(δ))n vertices of X. For every r there is also a matching of size at least (1 − O(δ))n between X and T_r, the part of Y covered by M_r.

Take S = X and T = Y, and let H be a subgraph. Some r has |H ∩ M_r| ≤ |H|/k. Since M_r is induced, its vertices X_r ⊆ X have no edges to T_r outside M_r. So a matching between S and T_r in H has at most |X ∖ X_r| + |H|/k ≤ (½ + O(δ))n + |H|/k edges, against (1 − O(δ))n in F. If |H| = o(kn), about n/2 = N/6 are lost. So neither O(N) edges nor N^(1+o(1/log log N)) are enough.

**What this does and does not show.** It rules out this route: any sparsifier that treats the free set T' as arbitrary needs a superlinear number of edges. It does not rule out sparse graphs containing a near-optimal tour. There, the T-edges are part of the input (and all kept), so the algorithm may use them to tell which sets T' can occur. A barrier for the real question would have to hide the right T' computationally, for example by composing many hard instances, as in the exact case of `GOOD_START.md`. In the other direction, the same paper shows that a forest is enough for a factor 3/4 in a related one-sided problem (its Theorem 5.1).

## 5. Five more candidates, and their union (issue #31)

A subgraph F' gives a ratio below 8/7 only if it loses less than about N/7 edges of the largest linear forest, when F is (nearly) Hamiltonian. All of the following lose at least that much. All losses are up to O(1).

**Layers.** Let M_1 be a maximum 2-matching of F, M_2 one of F − M_1, and so on, and F' = M_1 ∪ … ∪ M_c.

*When it works.* F' has maximum degree at most 2c, so by the linear arboricity theorem of section 2, ℓ(F') ≥ (1 − O(c^(−1/3)))·(|M_1| + … + |M_c|)/c. If |M_c| ≥ (1−η)N, the loss is at most (η + O(c^(−1/3)))N.

*When it fails.* With an unlucky choice of the M_i, it can lose N/5, for every fixed c. Take s blocks, each a vertex x_i and an edge t_i t_i', with edges x_i t_i and x_i t_i' (a triangle). Add the critical edges t_i' x_{i+1}, a cycle y_1 z_1 y_2 z_2 … y_s z_s, and all edges x_i y_j. N = 5s.
- ℓ(F) ≥ 5s − 2: the critical edges make one cycle of the blocks.
- M_1 can be the triangles and the y–z cycle, which is all of N. After that every edge touches some x_i, so 2s edges are the most, and M_2, M_3, … can all consist of x–y edges. No critical edge is kept.
- ℓ(F') ≤ 4s. The *missing degree* of a vertex is 2 minus its degree in the forest, so ℓ = N − (total missing degree)/2. Let u_i ∈ {0, 1, 2} be the number of x–y edges at x_i, and a = Σ u_i. On the y–z cycle, the a x–y edges use a of the 2s places at the y_j, so at most 2s − a edges y–z are used, and the z_j are missing at least a in degree. In block i at most 2 of the 3 triangle edges are used, and at most 1 + (2 − u_i) of them. The degrees in the block add up to at most 4, 5, 4 for u_i = 0, 1, 2 (for u_i = 2 the only triangle edge is t_i t_i'), so at least 2, 1, 2 are missing. So the total missing degree is at least Σ_i (2, 1, 2 for u_i = 0, 1, 2) + a with a = Σ u_i, which is at least 2s. Since ℓ = N − (missing degree)/2, ℓ(F') ≤ 5s − s = 4s. ∎

Exact computation agrees: for s = 6, 8, 10 (c = 2, 3 further layers, each verified to be maximum), ℓ drops from 29, 39, 49 to 24, 32, 40. Requiring triangle-free 2-matchings does not save it: with blocks of 4 vertices (x_i and a path of 3) the loss is about N/6. Computed: from 35, 47 to 30, 40.

**Layers with ties broken at random** also lose about N/5. Remove the critical edge t_s' x_1 from the triangle example, so ℓ(F) ≥ 5s − 3. Then M_1 is *forced*: M_1 must use all N edges it can. Every z_j and every t_i has degree 2, so their edges are used and the y_j are full. t_s' has degree 2 now, so x_s t_s' is used, x_s is full, t_{s−1}' x_s is not used, and so on back to x_1. So there are no ties at M_1 to break well.

Let M_2 be uniform among the maximum 2-matchings of the rest. They saturate every x_i, using the y_j (complete) or the critical edge at x_i. Let N_k be the number of those with k critical edges. From one with k, replace a critical edge at x_i by an edge to a y_j that is not full and not joined to x_i. There are k free places at the y_j, so at least k/2 − 1 choices. Each result arises in at most 2s ways (choose x_i and the edge to undo). So k(k/2 − 1)·N_k ≤ 2s·N_{k−1}, which gives N_k ≤ N_{k−1}/2 for k ≥ 4√s, and E[k] ≤ 4√s + O(1). Later layers are the same up to replacing k/2 − 1 by k/2 − 1 − 2c. So c layers keep O(c√s + c²) critical edges on average, and each raises ℓ(F') by at most 1: the loss is N/5 − O(√N) for fixed c.

`layers.py random` confirms that M_1 is unique for s = 6 (integer programming). For s = 10, 20, 40, 80, 160, a Markov chain sample of a uniform second layer keeps 3.4, 5.1, 6.9, 12.0, 17.3 critical edges on average, close to √(2s). Taking maximum 2-matchings of largest random weight, three layers keep 6, 13, 17, 17, 23 of 9, 19, 39, 79, 159.

**Layers and all edges at low-degree vertices.** Repeatedly removing vertices of degree at most D and keeping all their edges costs at most DN edges. In the example that would keep the critical edges, since t_i' has degree 3. Adding D + 1 vertices W that are joined to all t_i, t_i', z_j, and carry a cycle of their own, hides them: W has O(1) vertices, so it changes ℓ by O(1), M_1 can contain the cycle on W, and later layers can saturate W by edges to the z_j. So this also loses about N/5 for fixed D and c.

**Evenly spread subgraph alone.** Choose F' of maximum degree d on one side and as even as possible on the other. Take vertex sets S_1, S_2, T_1, T_2, T_3 of sizes s, s, s, 2s, s, with S_1–T_2 and S_2–T_1 complete, a critical cycle alternating between S_1 and T_1, a path alternating between S_2 and T_3, and a cycle on T_2. Spreading the d edges of each vertex of S_1 ∪ S_2 evenly keeps no critical edge, and T_1 can only be reached through S_2, which T_3 needs. The loss is about s = N/6. Computed with a minimum-cost flow (ties broken against the critical edges) for s = 6, 8, 10 and d = 6: ℓ drops from 35, 47, 59 to 29, 39, 49.

**All of them together** do not beat 8/7 either. Let F' be the union of an evenly spread subgraph of maximum degree d, c successive maximum 2-matchings, and all edges at vertices of degree at most D. For fixed c, d, D there are F for which this loses N/7 − O(1), if ties are broken badly, so the ratio is at least 8/7 − o(1).

*Example.* Take the s triangle blocks x_i, t_i, t_i' and the critical edges t_i' x_{i+1}. Add *two* rings, y_1 z_1 y_2 z_2 … and a_1 b_1 a_2 b_2 …, each with 2s vertices, all edges x_i y_j, and all edges t_i' a_j. N = 7s.
- ℓ(F) ≥ 7s − 3.
- *Spread.* Keep all block and ring edges, d − 2 edges x_i y_j at each x_i and y_j, and d − 2 edges t_i' a_j at each t_i' and a_j. Every vertex then has degree min(d, its degree in F). No subgraph of maximum degree d has more edges or more even degrees at any vertex, however evenness is measured. No critical edge is kept.
- *Layers.* M_1 is all block and ring edges, which is N. Every remaining edge touches some x_i or some a_j, so later layers have at most 4s edges, and can consist of 2s edges x–y and 2s edges t'–a.
- *Low degrees.* Critical edges join vertices of degree at least s + 3.
- *ℓ(F') ≤ 6s.* Let u_i and v_i be the numbers of forest edges x_i–y and t_i'–a. On the rings, the z_j are missing at least Σ u_i in degree and the b_j at least Σ v_i, as in the layers example. Block i uses at most 2 of its 3 edges, so its three vertices are missing at least 6 − 4 − u_i − v_i. The total missing degree is at least 2s, so ℓ(F') ≤ 7s − s. ∎

`layers.py combined` builds F', asserts each of these properties (each layer is verified to be maximum), and computes ℓ exactly: for (s, d) = (6, 4), (6, 6), (8, 6), (10, 8), ℓ drops from 41, 41, 55, 69 to 36, 36, 48, 60, which is N − N/7 each time.

**What survives.** With blocks of m + 1 vertices (x_i and a path of m), the same count gives a loss of N/(m+5). So if the layers are required to be *triangle-free* 2-matchings, the example only loses N/8 (computed: 47 to 42, 63 to 56), and the combination is not refuted. The natural candidate is therefore: an evenly spread subgraph, and layers of maximum 2-matchings without short cycles. Maximum triangle-free 2-matchings (with edges used at most once) are known to be computable in polynomial time (recalled, not checked). Nothing is proved about this candidate. A rule that breaks ties well in the spread step is not excluded either.

`layers.py` runs the computations. Apart from the random-tie example, the counterexamples break ties adversarially. For the layers-only triangle-free variant and the evenly spread subgraph alone the loss is computed and argued, not proved.

## Open

- The question above. Its one-sided matching version is answered (no).
- Any polynomial-time sparse graph containing a tour better than 8/7 for every F.
- Does an evenly spread subgraph together with several maximum *triangle-free* 2-matchings guarantee a ratio below 8/7? (With unrestricted 2-matchings it does not.)
