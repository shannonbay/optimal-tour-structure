# Sparse graphs containing a good tour: distances 1 and 2

Issue #30, continuing `GOOD_START.md`. Distances are 1 on the edges of a graph F on N vertices and 2 on all other pairs. Let ℓ(F) be the largest number of edges in a linear forest (disjoint paths) of F. Write opt = opt(K_N), so opt ≥ N, and opt = 2N − ℓ(F), or N if F is Hamiltonian.

**Question.** Can a polynomial-time algorithm find, for every δ > 0, a graph with O_δ(N) edges containing a tour of length at most (1+δ)·opt?

It is **open here**. What follows reduces it to sparsifying F, settles two kinds of F, rules out two natural constructions, and shows that the natural robust strengthening is false. The benchmark is 8/7, the best known approximation ratio (Berman and Karpinski, seen in a search extract), which gives a graph with N edges containing an 8/7 tour. An approximation better than 535/534 is NP-hard (same source), but a sparse graph need not reveal its best tour.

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

The choice of subgraph here is adversarial. A fairer rule (spreading the degrees) survives this example, and is not analysed.

## 4. Where the difficulty is

Give every edge the capacity 1/k and every vertex the capacity 2, and maximize the total. The dual has half-integral optimal vertex prices, which split the vertices into S (price 1), R (price ½) and T (price 0). Edges inside T and between T and R are the only ones not covered by the prices. Each of them adds at least 1/(2k) to the dual value, which is at most N, so there are at most 2kN of them and **all can be kept**.

What remains is the edges at S and inside R. There the optimal fractional solution is spread over many edges and saturates S and R, so there is no shortage of edges. The trouble is that the best linear forest may also use T-edges, and which vertices of T it fills is not known. So the kept edges between S and T have to serve *every* set of vertices of T that may remain free, roughly as well as F does (and similarly inside R). The robust version asks: keep O_δ(N) edges H ⊆ F[S, T] such that for every T' ⊆ T the largest matching between S and T' in H is within δN of that in F.

**The robust version is false.** Goel, Kapralov and Khanna ([SODA 2012](https://www.cis.upenn.edu/~sanjeev/papers/soda12_matching.pdf), Lemma 7.2; the statement was read in the paper, its proof is deferred there to the full version and was not read) give, for every constant δ > 0, bipartite graphs on X and Y with |X| = n, |Y| = 2n whose edges are a union of k = n^Ω(1/log log n) induced 2-matchings M_1, …, M_k, each covering at least (½ − O(δ))n vertices of X. For every r there is also a matching of size at least (1 − O(δ))n between X and T_r, the part of Y covered by M_r.

Take S = X and T = Y, and let H be a subgraph. Some r has |H ∩ M_r| ≤ |H|/k. Since M_r is induced, its vertices X_r ⊆ X have no edges to T_r outside M_r. So a matching between S and T_r in H has at most |X ∖ X_r| + |H|/k ≤ (½ + O(δ))n + |H|/k edges, against (1 − O(δ))n in F. If |H| = o(kn), about n/2 = N/6 are lost. So neither O(N) edges nor N^(1+o(1/log log N)) are enough.

**What this does and does not show.** It rules out this route: any sparsifier that treats the free set T' as arbitrary needs a superlinear number of edges. It does not rule out sparse graphs containing a near-optimal tour. There, the T-edges are part of the input (and all kept), so the algorithm may use them to tell which sets T' can occur. A barrier for the real question would have to hide the right T' computationally, for example by composing many hard instances, as in the exact case of `GOOD_START.md`. In the other direction, the same paper shows that a forest is enough for a factor 3/4 in a related one-sided problem (its Theorem 5.1).

## Open

- The question above. Its one-sided matching version is answered (no).
- Any polynomial-time sparse graph containing a tour better than 8/7 for every F.
- Does a fair degree-constrained subgraph (spreading the degrees as evenly as possible), or a union of several, work?
