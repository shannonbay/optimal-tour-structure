# Which sparse graphs are guaranteed to contain a good tour?

Issue #30. If opt(G_0) ≤ c·opt(K_N), then no edge or sequence of edges added to G_0 improves the tour by more than c. So what matters is the starting graph. Notation: N points with a metric; ρ(G) is the supremum over all metrics of opt(G)/opt(K_N), as in `../tour_blocking/TOUR_BLOCKING.md`; α is the independence number.

**Results**
1. *Chosen without looking at the metric.* A guarantee of c needs about N²/(2c) edges, and about N²/(2(c−1)) are enough. So no graph with O(N) edges has a constant guarantee.
2. *Computed from the metric.* N edges give 3/2 (Christofides).
3. *Exact.* A polynomial-time algorithm cannot always find a graph with O(N^{2−ε}) edges that contains an optimal tour, unless NP ⊆ coNP/poly, even with weights 1 and 2. This is a corollary of a published theorem, which was seen in a search extract only.

The bounds in 1 are machine-checked, with standard axioms only, in `lean/TourSuperclass/GoodStart.lean`: `guarantee_edges` (stated as N² ≤ 2c·|E| + cN, for 2c + 2 ≤ N), `hubs_upper` and `hubs_lower`.

## 1. Without looking at the metric

**Lower bound.** Let c ≥ 1 be an integer with c < ⌊N/2⌋. If ρ(G) ≤ c then G has at least N(N−c)/(2c) edges.

*Proof.* If α(G) ≥ c+1, take an independent set S of c+1 ≤ N/2 vertices. Put distance 1 across S and ε inside. Every tour of G crosses δ(S) 2(c+1) times, and the best tour of K_N costs about 2, so ρ(G) ≥ c+1. Hence α(G) ≤ c, and Turán's theorem gives α ≥ N²/(2|E|+N). ∎

**Upper bound.** Let c ≥ 2 and N ≥ 2c. Let G have c *hubs* adjacent to every vertex, and split the other N−c vertices into c non-empty cliques. Then c ≤ ρ(G) ≤ c+1. With equal cliques G has about N²/(2c) + cN edges.

*Proof.* One vertex from each clique gives an independent set of c ≤ N/2 vertices, so ρ ≥ c.

Let C be any tour of K_N, and h_1, …, h_c the hubs in the order of C. Take the tour h_1, K_1, h_2, K_2, …, h_c, K_c, where K_i is the i-th clique in circular order starting from h_i. It is in G, because hubs are adjacent to everything. Draw every step forward along C. From h_i through K_i to its last vertex x covers d(h_i, x), and d(h_i, x) + d(x, h_{i+1}) is d(h_i, h_{i+1}) or that plus N. Summing over i, the hubs go round once, so the total is at most N + cN. So the winding number is at most c+1, and the tour weighs at most (c+1)·w(C). ∎

So the fewest edges that guarantee c lie between N(N−c)/(2c) and about N²/(2(c−1)) for fixed c ≥ 3.

`good_start.py tours` checks the tour on 20,000 random orders and clique sizes. `good_start.py exact` computes ρ for equal cliques with 2 ≤ c ≤ N/2 and 4 ≤ N ≤ 8 (numerical LP): it is exactly c in all nine cases. Whether ρ = c always is open.

## 2. Computed from the metric

The graph may depend on the distances. A Christofides tour has N edges and weighs at most 3/2·opt(K_N), so as G_0 it caps the gain from all later additions at 3/2. (Slightly better constants are known; not used here.) Existence is trivial, since an optimal tour has N edges. The question is what can be *computed*.

A graph that contains a good tour need not show where it is. Finding the best tour in a sparse graph is still hard, so hardness of approximating TSP does not by itself rule out computing a sparse graph that contains a tour better than 3/2.

## 3. Exact containment

**Corollary.** Let ε > 0. Suppose a polynomial-time algorithm returns, for every metric on N points with distances 1 and 2, a graph with O(N^{2−ε}) edges containing an optimal tour of K_N. Then NP ⊆ coNP/poly.

*Proof.* Given a graph F on N vertices, give its edges length 1 and other pairs length 2. Let G be the output and F' the edges of F in G. If F is Hamiltonian, every optimal tour has length N and uses only edges of F, so F' is Hamiltonian. If F is not, neither is F' ⊆ F. So F' is an equivalent instance of Hamiltonian cycle with O(N^{2−ε}) edges, which takes O(N^{2−ε} log N) bits. Jansen and Pieterse showed that (directed or undirected) Hamiltonian cycle has no generalized kernel of size O(n^{2−ε'}) unless NP ⊆ coNP/poly ([arXiv:1509.07437](https://arxiv.org/abs/1509.07437); statement seen in a search extract, the paper was not read). ∎

It concerns the worst case. It does not exclude pruning rules that keep few edges on typical instances, or graphs containing a (1+δ)-optimal tour.

## Open

- Can a polynomial-time algorithm always find a graph with O(N), or o(N²), edges that contains a tour better than 3/2·opt? Better than (1+δ) for every δ?
- Is ρ = c for cliques joined through c hubs?
- The exact number of edges needed for a guarantee of c.
- Classes of metrics where a sparse graph with a (1+δ)-optimal tour can be computed. Spanners give a good closed walk in Euclidean and doubling metrics; a strict tour inside the spanner is the question here. Not searched.
