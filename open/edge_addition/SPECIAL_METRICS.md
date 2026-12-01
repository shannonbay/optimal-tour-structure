# The cube of a sparse graph contains a good tour (issue #34)

**Status.** The theorem is proved on paper, not refereed or formalized. Corollary 2 also uses a published spanner theorem, of which only the statement was seen (abstract, and a later paper that quotes it). Checks: `cube_theorem.py` runs the proof literally; `powers.py` has brute-force checks. Not a novelty claim: that the cube of a connected graph is Hamiltonian is Sekanina's theorem. Short searches did not find the version with lengths, but the work after Sekanina, Rao–Smith and the doubling TSP papers were not read.

A spanner alone is not enough. For points on a line the path is an exact spanner, and it contains no tour. S³ joins vertices at most 3 edges apart in S.

## Theorem

Let S be a connected graph with positive weights and at least 3 vertices. Every closed walk in S through all vertices, of weight w, yields a Hamiltonian cycle of S³ of weight at most w (pairs weighted by the shortest-path distance in S). It is found in polynomial time.

*Proof.* Let M be the multigraph of the edges of the walk: connected, spanning, all degrees even. As long as there is a cycle (possibly two parallel edges) whose removal keeps M connected and spanning, remove it. Degrees stay even and the weight does not grow.

**Two forests.** Let T be a spanning tree of M. The rest M − T contains no cycle C, since M − C would contain T. So M is the union of a tree and a forest. Root both; the *head* of an edge is its child, the other end its *tail*. Every vertex is the head of at most two edges.

**Choosing A.** At every vertex, pair the two edges it is the head of, if there are two (*head pair*), and pair up the edges it is the tail of, leaving out one if their number is odd (*tail pairs*). Every edge is in at most one head pair and at most one tail pair, so the pairs form paths and cycles in which the two kinds alternate. There is a set A of edges, with B the others, such that

1. of each head pair exactly one edge is in A, and an edge in no head pair is in A;
2. of each tail pair at least one edge is in A.

Indeed the cycles are even, so alternate A and B. On a path, run along it from one end, choosing that end so that it has no head pair, if there is such an end; otherwise choose it so that it has no tail pair, if it can be chosen so. If the first edge has no head pair, put it and its tail partner into A. Otherwise put the first edge into A. From there alternate B, A, B, A, …: each head pair is entered at an A-edge and left at a B-edge, and each later tail pair goes from B to A. A path whose last edge has no head pair ends with a tail pair, so that edge is in A, as required. (A path has no head pair at at least one end unless both its end pairs are head pairs, and then both ends lack a tail pair.)

*Every vertex is the head of at most one edge of A, and at most half of its edges are in B.* The first claim is (1). For the second, a head pair has one edge in B, a single head edge none, every tail pair at most one, and a left-over tail edge at most one. So the number of B-edges is at most half the degree, rounded up, and the degree is even.

**The circuit.** At every vertex, pair the edges so that no two B-edges are paired, which the last claim allows. This splits M into closed trails. If two trails meet at a vertex, with pairs {a, b} and {c, d} there, replacing them by {a, d}, {c, b} or by {a, c}, {b, d} merges the two trails. One of these avoids a pair of B-edges: each old pair has an edge in A, say a and c, and {a, d}, {c, b} both have one. As M is connected, we reach one Euler circuit in which no two consecutive edges are both in B.

**Selecting.** For every edge of A, select the occurrence of its head at that edge. This selects at most one occurrence of each vertex. Select any occurrence of the remaining vertices. Any three consecutive positions of the circuit span two consecutive edges, one of which is in A, so one of the three positions is selected. So consecutive selected positions are at most 3 steps apart, and visiting the vertices in this order is a Hamiltonian cycle of S³ that shortcuts the circuit. ∎

Power 3 is best possible: the spider with three legs of length 2 has no Hamiltonian cycle in its square (checked; this is known).

## Corollaries

1. **No loss in graph metrics.** In the shortest-path metric of a connected weighted graph S, S³ contains an *optimal* tour. (Replace every step of an optimal tour by a shortest path.)
2. **Spanners.** If S is a t-spanner of a metric, S³ contains a tour of at most t times the optimum. It has at most N·D³ edges if S has maximum degree D ≥ 2. For doubling and Euclidean metrics there are (1+ε)-spanners with D = (2 + 1/ε)^O(dim) (Chan, Gupta, Maggs, Zhou). So O_{ε,dim}(N) edges contain a (1+ε)-optimal tour, which answers the question in #34 for these metrics.
3. **Fit with the barrier (`BARRIER.md`).** With distances 1 and 2, a (1+ε)-spanner with ε < 1 contains all pairs at distance 1, and there can be about N²/2 of them.

The cube contains the good tour; finding it is a separate problem. The theorem turns any good closed walk in S into one.

## Checks

- `cube_theorem.py`: 2,833 random walks in trees, sparse, complete and scale-free graphs. The claims of the proof are asserted, and the result is checked with networkx distances.
- `powers.py cube`, `exact`: brute force, done before the proof was found and independent of it. An optimal tour was always in the cube (689 weighted graphs whose cube is not complete, N ≤ 12; and 600 random ones with N ≤ 10).
- `powers.py walk`, `euclid`: an earlier, weaker theorem with power 3D − 2, by Hall's theorem on blocks of D positions of the circuit.

## Failed attempt

Induction on an Eulerian multigraph M: take a cycle C through a given edge and traverse the components of M − C recursively. It breaks when a component meets C in several vertices: the cycle can then have long runs of unselected vertices. The minimality of M in the proof above is what avoids this. For arbitrary Eulerian multigraphs it is false: an Euler circuit of K₉ has 36 positions and 9 selected ones, so some gap is at least 4.

## Open

- Planar metrics: sparse (1+ε)-spanners can have unbounded degree, so the cube can be dense (a star's cube is complete). Fewer edges may do, since only particular pairs are used.
- Read Rao–Smith, the doubling TSP literature and the work after Sekanina for prior art.
