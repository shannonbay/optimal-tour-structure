# Which edges should be added to a known tour, and how many?

Issues #30 and #34. A tour C is known, on N points with a metric. opt is the weight of the best tour of K_N, and ρ = w(C)/opt, so 1 ≤ ρ ≤ N/2. Adding k chosen edges gives the graph C + F.

**Status.** The law and its two-cluster lower bound on the line are machine-checked (`added_edges` and `added_edges_line` in `lean/TourSuperclass/Added.lean`, standard axioms only). The rest is proved on paper, not refereed, except where noted. No literature search has been done on these statements. Checks: `added_edges.py`.

**Results**
1. *The law for k edges.* One can choose k edges so that C + F has a tour of weight at most (1 − k/N)·w(C) + (3/2)·opt. On the line this is best possible up to the additive term, and 3/2 is the best constant for all N and k together.
2. *So a constant factor needs a constant fraction of N edges*, even on the line, and (1+ε) needs Ω(N). N edges suffice, trivially.
3. *A final set.* In a metric with a (1+ε)-spanner S of maximum degree D, add the at most N·D³ edges of S³. Then whatever is added afterwards, in any order, shortens the optimum by a factor at most 1+ε in total.
4. *One edge.* In the line metric one edge can still shorten the optimum by ⌊(N+1)/3⌋. So doubling metrics do not help a poor start.

## 1. The law for k edges

**Theorem.** For 1 ≤ k ≤ N there is a set F of k edges such that C + F contains a tour of weight at most (1 − k/N)·w(C) + (3/2)·opt.

*Proof.* C consists of N edges. By averaging over the N windows of N − k consecutive edges, one of them, a path from a to b, weighs at most (1 − k/N)·w(C). It has N − k + 1 vertices; let R be the other k − 1. A path from b to a through all of R has k edges, and with the window it makes a tour. Let T be an optimal tour of K_N shortcut to R ∪ {a, b}, of weight at most opt. (If k = N then a = b, and T itself closes the tour.) Go from b round T through R, omitting a, to the last vertex x of R, and then to a. The part from b to x and the step from x back to b weigh at most opt together, by the triangle inequality, and d(x, a) ≤ opt/2, since any distance is at most half of any tour through both points. (If R is empty, d(b, a) ≤ opt/2.) ∎

With an α-approximate tour in place of T it is polynomial-time, with (3/2)α·opt.

**3/2 is sharp.** Let N ≥ 5 be odd, s = (N−1)/2, and let the points be equally spaced on a circle of length N, with distances along the circle. Let C take steps of s; it is a tour since gcd(s, N) = 1. Every edge of C has length s, so w(C) = sN, and opt = N. Take k = N − 1. The tour must keep an edge of C, say {0, s}, which covers one of the arcs between 0 and s. Draw the other steps along shorter arcs and count how often each of the N gaps is crossed. The counts all have the same parity.
- Odd: the points strictly between 0 and s must be reached, so of the s gaps under the edge at most one is crossed only once. (Between two such gaps the points would be cut off.) The total is at least N + 2(s−1).
- Even: at most one gap is not crossed, as the tour is connected. The total is at least 2(N−1) ≥ N + 2(s−1).

So the excess over (1 − k/N)·w(C) = s is at least N + s − 2, that is (3/2 − 5/(2N))·opt. This needs k = N − 1, where one edge of C is forced.

**Lower bound, large ρ.** Let N be even, and C alternate between two clusters, at distance 1 on the line and of negligible size. A tour of C + F has at least N − k edges of C, and each costs 1, while opt = 2. So its weight is at least (N − k)·(opt/2) = (1 − k/N)·w(C), as w(C) = N.

**Lower bound, any scale.** Let the points be 1, …, N on the line, L ≥ 2 and 2L | N. In every block of 2L consecutive points, let C alternate between the first and second half (1, L+1, 2, L+2, …), then go to the next block. All but at most N/(2L) of its edges have length at least L − 1. So a tour of C + F weighs at least (N − k − N/(2L))(L − 1), while opt = 2(N − 1) and w(C) < N·L + 2N.

**Corollary.** Fix c ≥ 1. There are tours C on the line, with ρ(C) bounded by a constant depending on c only, for which no o(N) added edges give a tour within factor c. (Take L with L − 1 ≥ 8c. If k ≤ N/4, the weight is at least (N/2)(L − 1) ≥ 4cN > c·opt, since 1 − 1/4 − 1/(2L) ≥ 1/2.)

So even in the simplest doubling metric, the number of edges needed is Θ(N), and N are enough (the edges of an optimal tour).

## 2. A final set of edges

If H ⊇ S³ for a (1+ε)-spanner S, then opt(H) ≤ (1+ε)·opt, by the machine-checked `cube_spanner`. Every H' ⊇ H has opt ≤ opt(H') ≤ opt(H). So along any sequence of additions after S³ the product of the single-step ratios is at most 1+ε.

For the goal of this directory: in doubling metrics, adding edges to any graph with a known optimal tour reduces to a bounded-degree set of *essential* edges. All others together are worth at most a factor 1+ε. This is an existence statement about optima: after adding S³, the new optimal tour still has to be found. A closed walk in S of weight W gives a tour of weight at most W in polynomial time (on paper).

In general metrics there is no such set of O(N) edges computable in polynomial time, unless P = NP and subject to the published results in `BARRIER.md`.

**This is not the cheapest set.** Bartal, Gottlieb and Krauthgamer (2012) have a randomized PTAS for TSP in doubling metrics (abstract read). Its tour is a (1+ε)-optimal set of only N edges, computed in polynomial time, so there the final set of S³ is not needed. What S³ adds is that it does not depend on the weights of S, and that it loses nothing in graph metrics. See `UNIVERSAL.md` for the number of pairs needed for all weights.

## 3. One edge, on the line

The construction in `EDGE_ADDITION.md` uses distance 1 across an arc S and ε inside. Put S at 0 and the rest at 1 on the line, perturbed by at most ε. As ε → 0 the ratio tends to ⌊(N+1)/3⌋, which is checked for 5 ≤ N ≤ 9. So r(N) restricted to metrics on the line has the same lower bound. After S³ has been added, the same step is worth at most 1+ε.

## Checks

- `upper`: 400 random metrics (plane, two clusters, circle, random), N ≤ 8, all tours and all k. The excess over (1 − k/N)·w(C) was at most 1.000·opt. This was misleading: see the next item.
- `exact`: the worst excess over all metrics, by LP over every tour C, for N ≤ 8. It is 8/7 for N = 7 and 9/8 for N = 8, both at k = N − 1, and at most 1 for every other k and N ≤ 8.
- `circle`: the excess of the sharp example, by Held–Karp for odd N from 5 to 13: exactly 3/2 − 5/(2N).
- `clusters`, `line`: the lower bounds, by enumeration for N ≤ 8.
- `onestep`: section 3.

## Open

- The best constant when k = κN for a fixed κ < 1. The sharp example has k = N − 1. An earlier version of this file guessed the constant 1 for all k, which is false.
- Choosing the k edges best for a given C is hard in general (k = N is TSP). How well can it be approximated in doubling metrics?
