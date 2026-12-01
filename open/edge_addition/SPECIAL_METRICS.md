# Powers of sparse graphs contain good tours (issue #34)

**Status.** The theorem and corollaries 1 and 3 are proved on paper, not refereed or formalized. Corollary 2 also uses a published spanner theorem, of which only the statement was seen (abstract, and a later paper that quotes it). The cube conjecture is open. Checks: `powers.py`. Not a novelty claim: a short search found no such statement, but Rao–Smith and the doubling TSP papers were not read.

A spanner alone is not enough. For points on a line the path is an exact spanner, and it contains no tour.

S^h joins vertices at most h edges apart in S.

## Theorem

Let S be a connected graph with positive weights, at least 3 vertices and maximum degree D. Every closed walk in S through all vertices, of weight w, yields a Hamiltonian cycle in S^(3D−2) of weight at most w (each edge weighted by the shortest-path distance in S).

*Proof.* Remove pairs of copies of an edge while more than two copies are used. Degrees stay even and the support is unchanged, so there is an Euler circuit of weight at most w. Each edge is used at most twice, so each vertex occurs at most D times. Say the circuit has m positions. If m < D, choose any occurrence of every vertex; all gaps are at most m ≤ 3D − 2. Otherwise cut it into ⌊m/D⌋ blocks of D consecutive positions, the last one extended to at most 2D − 1. Any j blocks hold at least jD positions, hence at least j different vertices. By Hall's theorem we can choose a different vertex for each block, and an occurrence of it in that block; for the other vertices choose any occurrence. Every block has a chosen position, so consecutive chosen ones are at most (D − 1) + (2D − 1) = 3D − 2 apart (if there is one block, at most m ≤ 2D − 1). Visiting the vertices in this order is a Hamiltonian cycle, and it shortcuts the circuit. ∎

S^(3D−2) has at most N·D^(3D−2) edges. The proof is constructive and takes polynomial time, given the walk.

## Corollaries

1. **No loss in bounded-degree graph metrics.** In the shortest-path metric of a weighted graph S with maximum degree D, S^(3D−2) contains an *optimal* tour. (Replace every step of an optimal tour by a shortest path.)
2. **Doubling and Euclidean metrics.** If S is a (1+ε)-spanner with maximum degree D, S^(3D−2) contains a (1+ε)-optimal tour. Such spanners exist with D = (2 + 1/ε)^O(dim) (Chan, Gupta, Maggs, Zhou). So O_{ε,dim}(N) edges suffice. This answers the question in #34 for these metrics: a fixed power of a spanner fixes it.
3. **Contrast with the barrier (`BARRIER.md`).** The theorem needs a bounded-degree spanner. Metrics with distances 1 and 2 have none in general: for ε < 1 a (1+ε)-spanner must contain every pair at distance 1, and there can be about N²/2 of them.

The graph is easy to compute from a spanner, but finding the good tour in it is a separate problem; the doubling PTAS is not used here.

## Which power is needed?

At least 3: the spider with three legs of length 2 has no Hamiltonian cycle in its square (checked; this is known).

**Cube conjecture.** For every connected weighted graph S with at least 3 vertices, S^3 contains an optimal tour of the shortest-path metric, with no condition on degrees.

For trees it is Sekanina's theorem with the weights tracked: the tour uses every edge of the tree exactly twice, which is optimal (recalled; not reproved here). `exact` found the least power to be at most 3 in 600 random weighted graphs with N ≤ 10, where the theorem gives 4 to 10. `cube` found no violation in 408 weighted graphs with 5 to 7 vertices and 281 larger sparse ones with at most 12 (only those whose cube is not complete). This is weak evidence: small cubes are nearly complete.

**A failed attempt.** Induction on an Eulerian multigraph M: take a cycle C through a given edge, and traverse the components of M − C recursively at their attachment vertices. It breaks when a component meets C in several vertices: all but one of them are then visited elsewhere, so the cycle can have long runs of unselected vertices. A proof has to balance which of the two visits those vertices.

## Open

- Prove or refute the cube conjecture, or prove any power independent of D.
- Planar metrics: light sparse spanners have unbounded degree, so neither the theorem nor, without a degree condition on the cube's size, the conjecture settles them.
- Read Rao–Smith and the doubling TSP literature for prior art.
