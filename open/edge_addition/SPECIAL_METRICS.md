# The cube of a sparse graph contains a good tour (issue #34)

**Status.** The theorem and the first sentence of corollary 2 are machine-checked (`cube_tour` and `cube_spanner` in `lean/TourSuperclass/Cube.lean`, standard axioms only), except for the running time. They hold for walks in S and any metric on its vertices. Not refereed. Corollary 2 also uses a published spanner theorem, of which only the statement was seen (abstract, and a later paper that quotes it). Checks: `cube_theorem.py` runs the proof literally; `powers.py` has brute-force checks. Prior art is discussed below; no source found states the theorem, but the closest ones come near.

A spanner alone is not enough. For points on a line the path is an exact spanner, and it contains no tour. S³ joins vertices at most 3 edges apart in S.

## Theorem

Let S be a connected graph with positive weights and at least 3 vertices. Every closed walk in S through all vertices, of weight w, yields a Hamiltonian cycle of S³ of weight at most w (pairs weighted by the shortest-path distance in S). It is found in polynomial time.

*Proof.* Let M be the multigraph of the edges of the walk: connected, spanning, all degrees even. As long as there is a cycle (possibly two parallel edges) whose removal keeps M connected and spanning, remove it. Degrees stay even and the weight does not grow.

**Two forests.** Let T be a spanning tree of M. The rest M − T contains no cycle C, since M − C would contain T. So M is the union of a tree and a forest. Root both; the *head* of an edge is its child, the other end its *tail*. Every vertex is the head of at most two edges.

**Choosing A.** At every vertex, pair the two edges it is the head of, if there are two (*head pair*), and pair up the edges it is the tail of, leaving out one if their number is odd (*tail pairs*). Every edge is in at most one head pair and at most one tail pair, so the pairs form paths and cycles in which the two kinds alternate. The cycles are even, so the edges have a 2-colouring in which the two edges of each pair differ. Let A consist of one colour class and all edges in no head pair, and B of the others. Then

1. of each head pair exactly one edge is in A, and an edge in no head pair is in A;
2. of each tail pair at least one edge is in A.

*Every vertex is the head of at most one edge of A, and at most half of its edges are in B.* The first claim is (1). For the second, a head pair has one edge in B, a single head edge none, every tail pair at most one, and a left-over tail edge at most one. So the number of B-edges is at most half the degree, rounded up, and the degree is even.

**The circuit.** At every vertex, pair the edges so that no two B-edges are paired, which the last claim allows. This splits M into closed trails. If two trails meet at a vertex, with pairs {a, b} and {c, d} there, replacing them by {a, d}, {c, b} or by {a, c}, {b, d} merges the two trails. One of these avoids a pair of B-edges: each old pair has an edge in A, say a and c, and {a, d}, {c, b} both have one. As M is connected, we reach one Euler circuit in which no two consecutive edges are both in B.

**Selecting.** For every edge of A, select the occurrence of its head at that edge. This selects at most one occurrence of each vertex. Select any occurrence of the remaining vertices. Any three consecutive positions of the circuit span two consecutive edges, one of which is in A, so one of the three positions is selected. So consecutive selected positions are at most 3 steps apart, and visiting the vertices in this order is a Hamiltonian cycle of S³ that shortcuts the circuit. ∎

Power 3 is best possible: the spider with three legs of length 2 has no Hamiltonian cycle in its square (checked; this is known).

## Corollaries

1. **No loss in graph metrics.** In the shortest-path metric of a connected weighted graph S, S³ contains an *optimal* tour. (Replace every step of an optimal tour by a shortest path.)
2. **Spanners.** If S is a t-spanner of a metric, S³ contains a tour of at most t times the optimum. It has at most N·D³ edges if S has maximum degree D ≥ 2. For doubling and Euclidean metrics there are (1+ε)-spanners with D = (2 + 1/ε)^O(dim) (Chan, Gupta, Maggs, Zhou). So O_{ε,dim}(N) edges contain a (1+ε)-optimal tour, which answers the question in #34 for these metrics. (For a single metric this is weaker than the known PTAS, whose tour has only N edges; the cube's point is that it works for all weights of S at once. See `UNIVERSAL.md`.)
3. **Fit with the barrier (`BARRIER.md`).** With distances 1 and 2, a (1+ε)-spanner with ε < 1 contains all pairs at distance 1, and there can be about N²/2 of them.

The cube contains the good tour; finding it is a separate problem. The theorem turns any good closed walk in S into one.

## Checks

- `cube_theorem.py`: 2,833 random walks in trees, sparse, complete and scale-free graphs. The claims of the proof are asserted, and the result is checked with networkx distances.
- `powers.py cube`, `exact`: brute force, done before the proof was found and independent of it. An optimal tour was always in the cube (689 weighted graphs whose cube is not complete, N ≤ 12; and 600 random ones with N ≤ 10).
- `powers.py walk`, `euclid`: an earlier, weaker theorem with power 3D − 2, by Hall's theorem on blocks of D positions of the circuit. An–Kleinberg–Shmoys have 2D − 1 by the same method.

The Lean proof differs in details: the forests come from Hall's theorem (a set with more edges than vertices contains a nonempty even set, by counting parities), and the circuit is a longest closed trail built from orbits of a permutation.

## Prior art (searched 1 December 2026)

"Read" means that the relevant passage was read; the rest is from abstracts or other papers' descriptions. No source found states the theorem. That is not proof of novelty: the search was by keyword, and the papers marked unread could contain it.

| Source | What it has | How it compares |
|---|---|---|
| Sekanina; Karaganis | The cube of a connected graph is Hamiltonian (-connected) | No lengths. Unread |
| Andreae–Bandelt 1995 (unread), described in [de Berg et al.](https://arxiv.org/abs/1001.0236) (Section 2 read) | For a *tree*, the cube has a Hamiltonian cycle that uses every edge exactly twice | The case where the walk is a doubled tree |
| [An–Kleinberg–Shmoys](https://arxiv.org/abs/2012.14233), Lemmas 2 and 3 (read) | A circuit visiting each vertex at least once and at most k times gives a Hamiltonian cycle of G^(2k−1), by Hall's theorem on blocks of k positions | **Our earlier 3D − 2 theorem is a weaker form of this**: same proof, and 2D − 1 is better. For k = 2 it gives the cube. It does not say how to bound visits by 2 without adding weight |
| [Mömke 2015](https://arxiv.org/abs/1412.6755), Claims 3.5, 3.7 (read through a reader agent) | A spanning Eulerian graph of *maximum degree 4* becomes a Hamiltonian cycle whose edges replace paths of at most 3 edges | Same conclusion with a degree hypothesis, and with a finer use of the edges. The degree bound comes from a relaxation, not from a given walk |
| Path-matching Christofides: Böckenhauer et al. 2002 (unread), [Krug 2013](https://www.numdam.org/item/ITA_2013__47_3_293_0/) (algorithm and statements read, proofs not given there) | An Eulerian graph made of a spanning tree and an acyclic path matching becomes a Hamiltonian cycle, at cost β²·c under the β-relaxed triangle inequality | **Closest.** After thinning, our walk is exactly a tree plus an acyclic edge-disjoint path matching. The factor β² suggests tour edges replacing at most 4 edges, so thinning plus this method probably gives power 4. Power 3 is not stated |
| Rao–Smith 1998 (unread) | Near-optimal tours may be restricted to a light spanner (as closed walks) | The spanner idea behind corollary 2 |

**What seems to be new** is the sharp power 3 for every connected graph, with no loss in length and no degree condition, and so corollary 1. The ingredients (thinning, Hall blocks, tree plus path matching, bounded skipping) are known or close to known. Anyone presenting this should cite the papers above and first read Böckenhauer et al. 2002, Andreae–Bandelt 1995 and Andreae 2001.

## Failed attempt

Induction on an Eulerian multigraph M: take a cycle C through a given edge and traverse the components of M − C recursively. It breaks when a component meets C in several vertices: the cycle can then have long runs of unselected vertices. The minimality of M in the proof above is what avoids this. For arbitrary Eulerian multigraphs it is false: an Euler circuit of K₉ has 36 positions and 9 selected ones, so some gap is at least 4.

## Open

- Planar metrics: sparse (1+ε)-spanners can have unbounded degree, so the cube can be dense (a star's cube is complete). Fewer edges may do, since only particular pairs are used.
- Read Böckenhauer et al. 2002, Andreae–Bandelt 1995, Andreae 2001 and Rao–Smith.
