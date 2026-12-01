# Pairs that contain an optimal tour for every weighting

Issue #34. Let S be a connected graph on N ≥ 4 vertices. A weighting gives every edge a positive weight, and the distances are those of shortest paths in S. U(S) is the least number of pairs that contain an optimal tour for *every* weighting. By the cube theorem (`SPECIAL_METRICS.md`), U(S) is at most the number of edges of S³.

**Status.** Proved on paper, not refereed or formalized. The direction "outerplanar ⇒ one tour" is close to known: Kalmanson (1975) showed that his inequalities make the cyclic order optimal, and Deineko, Rudolf and Woeginger that a master tour exists exactly for Kalmanson matrices (both from abstracts and later papers). Recent preprints connect Kalmanson metrics with outer faces ([arXiv:2607.02883](https://arxiv.org/abs/2607.02883), [arXiv:2606.25827](https://arxiv.org/abs/2606.25827), seen in search extracts only). Short searches did not find the characterization. Checks: `universal.py`.

## Theorem

U(S) = N, that is, some tour is optimal for every weighting of S, if and only if S is outerplanar.

*Proof, outerplanar ⇒ one tour.* Adding edges in the plane, S is a spanning subgraph of a Hamiltonian outerplanar graph; let its boundary cycle be the order of the vertices. Take a, b, c, d in this order, and shortest paths in S from a to c and from b to d. Both run in the disc, so they share a vertex x (S is drawn without crossings). The four pieces from x give walks from a to b and c to d, and from a to d and b to c. Hence

d(a,c) + d(b,d) ≥ max( d(a,b) + d(c,d), d(a,d) + d(b,c) ).

Draw the vertices on a convex polygon in this order. If a tour has two crossing edges ac and bd, replace them by ab and cd, or by ad and bc; one of the two gives a tour. It is no heavier by the inequality, and shorter in the polygon's Euclidean length. So this ends, at a tour without crossings, which is the boundary cycle. So the boundary cycle is no heavier than any tour. ∎

*One tour ⇒ outerplanar.* Suppose S is connected and not outerplanar. Then it has a minor K₄ or K₂,₃, and as S is connected the branch sets can be chosen to cover all vertices. Suppose a tour is optimal for all positive weightings. By continuity it is optimal for non-negative ones. Give weight 0 to a spanning tree of each branch set, a large weight to all edges that are not used, and weights to the edges of the minor. The optimum is that of the minor, since points at distance 0 cost nothing. Shortcut the tour to one representative of each branch set. The cyclic order that remains weighs at most the tour, so it is optimal for the minor, whatever the weights.

A 4-cycle with unit weights on four points has only one optimal tour, the cycle itself (weight 4, the two others weigh 6).
- **K₄.** It contains three different 4-cycles; make the other two edges heavy. The order of four points would have to be all three. Contradiction.
- **K₂,₃**, with sides {u, v} and {a, b, c}. Let cu have weight 0 and cv be heavy. The rest is the 4-cycle u, a, v, b, so in the order u and v separate a from b. Likewise a from c, and b from c. But u and v leave only two arcs for three points. Contradiction. ∎

## What it means for adding edges

Let S be a connected outerplanar graph with any weights, and let the metric be its shortest paths. The boundary tour is optimal among all N(N−1)/2 pairs. So once it is known, no added pair ever helps, in any order, and the tour does not depend on the weights. For every other graph S, each tour is beaten for some weights, and then adding pairs does help some graph that contains only that tour.

## Which pairs are needed otherwise

`universal.py` removes pairs of the cube greedily while 250 sampled weightings keep an optimal tour. This only estimates U(S), since other weightings may need more.

| S (N = 8, spider 7) | edges | pairs of S³ | kept | at 1, 2, 3 steps |
|---|---|---|---|---|
| path, star, spider, cycle, fan, 2×4 grid (all outerplanar) | | | N | |
| wheel | 14 | 28 | 14 | 14, 0, 0 |
| 3-cube graph | 12 | 28 | 20 | 12, 8, 0 |
| K₃,₅ | 15 | 28 | 23 | 15, 8, 0 |
| K₂,₆ | 12 | 28 | 23 | 12, 11, 0 |
| theta (three paths of length 3) | 9 | 28 | 19 | 9, 10, 0 |

Pairs three steps apart were hardly ever needed (only in the spider), although the cube cannot be replaced by the square in general.

## Checks

- `converse`: all 992 connected graphs with 4 to 7 vertices. A tour optimal for all weightings with weights 1 and 1000 (for N = 7 or more than 9 edges, 150 sampled ones) exists exactly when the graph is outerplanar. Enumeration of all tours, no use of the proof.
- `outerplanar`: 400 random connected outerplanar graphs with N ≤ 10. The inequalities hold and the boundary order is optimal (Held–Karp).

## Open

- U(S) for planar S, or in terms of the treewidth. Is it O(N)?
- Is U(S) = O(|E(S)|) in general?
