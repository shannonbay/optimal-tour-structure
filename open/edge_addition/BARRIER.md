# A conditional barrier to sparse graphs containing a near-optimal tour

Issue #32. Distances are 1 on a graph F with N vertices and 2 elsewhere, ℓ is the largest size of a linear forest, and opt is the length of the best tour, as in `ONE_TWO.md`.

**Theorem (P ≠ NP).** There is an absolute constant δ₀ > 0 such that, for every C, no polynomial-time algorithm returns, for every F, a graph with at most C·N edges containing a tour of length at most (1+δ₀)·opt, unless P = NP.

The order of quantifiers matters: δ₀ does not depend on C. So "for every δ, a graph with O_δ(N) edges and a (1+δ)-optimal tour" is impossible in polynomial time, whatever the dependence on δ. Finding a (1+δ₀)-optimal tour was already NP-hard. The point is that a sparse graph which merely *contains* one cannot be computed either.

It does **not** settle whether 8/7 can be beaten (#31): δ₀ is a small constant that is not computed here.

**Status.** Proved on paper from two published ingredients, not refereed. Its two elementary parts are machine-checked in `lean/TourSuperclass/Barrier.lean`, with standard axioms only:
- `interface_sound` and `interface_complete` (the interface lemma, with the better constant 2D in place of 2D + 1);
- `selector_search` (the selector lemma, without running times: fewer than k prefixes are kept at every stage, and the search finds a solution exactly when there is one).

The combination in section 4 is machine-checked too, in `lean/TourSuperclass/Combine.lean`, with the published ingredients as hypotheses: `RS` (a graph containing k disjoint induced matchings) and `IsEnc` (an encoding of the formulas by constraints with outputs, with a gap).
- `combine_sound`: a linear forest with small excess contains all but 6(2x + e) edge ends of the copies of M_r for some satisfiable φ_r, where x is the excess and e the number of wrong outputs.
- `barrier_constants`: the order of the constants. δ depends only on ρ, A, D, ζ, then K also on C.
- `selector_of_sparse`: composing an encoder with any algorithm that returns at most CN edges containing a linear forest of excess at most δN, whenever one without excess exists, gives an explicit function that returns at most K of the k formulas, including a satisfiable one if there is any.

Not formalized: the two published ingredients, the constraint-system steps that build the encoding from them (constant-size CNFs, expander clouds, the weight w), running times, and the translation between tours and linear forests (a factor in δ₀, section 4).

The published ingredients are:
1. *Ruzsa–Szemerédi graphs*: Goel, Kapralov and Khanna, Lemma 7.1. The statement was read; its proof is deferred to their full version and was not read.
2. *PCPs of proximity*: Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan ([full version](https://people.csail.mit.edu/madhu/papers/2004/bghsv-full.pdf)), Definition 2.3, Proposition 2.5 and Theorem 3.3 with constant t. The definition and the proposition were read, and the parameters of Theorem 3.3 as restated in their section 3.2; the proof was not.

The reduction from constraints to paths (the interface lemma) is proved below and checked exactly by computer on small formulas.

## 1. The idea

Let G_0 be a bipartite graph on m vertices whose edges are a union of k *induced* matchings M_1, …, M_k, each with at least ρm edges. Let S_r be the set of vertices of M_r. Induced means that inside S_r the only edges are those of M_r.

Attach to G_0 a verifier that lets a path system leave exactly the vertices S_r free, and only if a formula φ_r is satisfiable. A near-optimal linear forest must then use almost all of some M_r with φ_r satisfiable. A sparse subgraph can contain a large part of only a bounded number of the M_r. So from the sparse graph one reads off a bounded set of indices that contains a satisfiable formula, if there is one. This is a *selector*, and selectors solve SAT.

## 2. Selectors solve SAT

**Lemma.** Let K < k be constants. Suppose a polynomial-time algorithm, given k formulas, returns at most K of them, including a satisfiable one whenever one exists. Then P = NP.

*Proof.* Given ψ with n variables, keep a list of restrictions of ψ, at first just ψ. For each variable in turn, replace every formula in the list by its two restrictions. While the list has at least k members, apply the algorithm to k of them and discard the k − K or more that it does not return. If some member of the list is satisfiable, this stays true. The list never has more than 2k members, and after n rounds its members are constants. The total number of calls is at most O(kn). ∎

## 3. The interface lemma

A linear forest has *missing degree* 2 − deg(v) at v. Give some vertices a private *leaf*: a neighbour of degree 1. The *excess* of a linear forest is its total missing degree minus the number of leaves of the graph. A leaf is always missing at least 1, so the excess is the sum over vertices of non-negative terms: 2 − deg for ordinary vertices and 1 − deg for leaves. If a vertex with a leaf, and the leaf, have no excess, the leaf edge is used and the vertex has exactly one other edge.

Let Φ be a CNF formula with clauses of bounded size in which every variable occurs at least once and at most D times. Some variables are marked as *outputs*.

**Construction of J.**
- *Occurrence.* For every literal in every clause take four vertices p, q, u, w. u and w have leaves. Arrange them in a *block* p, q, u, w if the literal is positive and u, p, q, w if it is negative.
- *Clause.* For a clause with literals 1, …, h, join q_i to p_{i+1} (cyclically) through a middle vertex m_i of degree 2.
- *Variable.* Take the blocks of its occurrences in a row. Inside a block the first and third of the three consecutive pairs are *F-edges* and the second is a *T-edge*. Consecutive blocks are joined by T-edges. If the variable is not an output, join the last block to the first by a T-edge. This is an even cycle in which F- and T-edges alternate. If it is an output, add vertices c, c' with leaves and *slots* v, v' with leaves, T-edges from c to the first block and from the last block to c', and F-edges v c and c' v'. This is a path from v to v' that begins and ends with F-edges and alternates.

J has bounded degree (at most 3 without outside edges) and O(|Φ|) vertices.

**Lemma.** Let F be J together with any additional edges between slots.
(a) *Completeness.* Let an assignment satisfy Φ. Use all leaf edges, all edges at the middle vertices, and for each variable its T-edges if it is true and its F-edges if it is false. This has no cycle, and no excess except that both slots of every true output have one place left. If these places are filled by a perfect matching of additional edges, the result is a linear forest without excess.
(b) *Soundness.* Let L be a linear forest of F with excess x. For all but 2x variables, L uses exactly the F-edges or exactly the T-edges of the variable. Read off the assignment (arbitrarily for the others). It violates at most (2D+1)x clauses. If an output that was read as false is not among the exceptions, its slots have no additional edge; if it was read as true, each slot has exactly one.

*Proof.* (a) A cycle in this subgraph contains no leaf, so it avoids all vertices with leaves. The rest of the vertices are the p, q and m. A vertex p or q has its middle edge and one variable edge, which leads to its partner if the literal is false and to a vertex with a leaf if it is true: the pair pq is an F-edge for a positive literal and a T-edge for a negative one. So a cycle would run round one clause and use all its pq edges, and all literals of that clause would be false. An additional edge joins two slots, which have leaves, so it lies on no cycle.

The degrees are as claimed: every vertex of the variable cycle or path, except the slots, is in exactly one T-edge and exactly one F-edge.

(b) Call a variable *spoiled* if a vertex of its blocks, its c, c', v, v', one of their leaves, or a middle vertex next to one of its p or q has excess. A vertex or leaf belongs to one variable and a middle vertex to at most two, so at most 2x variables are spoiled. For an unspoiled variable, all middle edges and leaf edges at its vertices are used, so every vertex other than a slot is in exactly one edge of the variable's cycle or path. An even cycle has exactly two perfect matchings, the F-edges and the T-edges. On the path, the vertices other than the two ends are covered by the matching, which must again be all F-edges or all T-edges. A slot without excess has its leaf edge and one more: its F-edge if the variable is false, an additional edge if it is true.

A clause whose variables are all unspoiled and whose middle vertices have no excess is satisfied, because otherwise L would contain its cycle. At most 2x·D clauses contain a spoiled variable and at most x have a middle vertex with excess. ∎

**Checks** (`barrier.py`, exact integer programming). For 120 random formulas with up to 4 variables and 7 clauses the least excess is 0 exactly when the formula is satisfiable. For 60 formulas and every set of outputs, offering outside edges to the slots exactly of the true outputs gives excess 0 exactly when that assignment of the outputs extends to a satisfying one. With two induced matchings guarded by two formulas, the least excess is 0 exactly when one of them is satisfiable, and deleting the matching of the only satisfiable one makes it positive.

*In Lean* a formula is given by its occurrences of literals, a permutation going round each clause, and one going round the blocks of each variable. An output is a block without its middle T-edge, and its two middle vertices are the slots, so every variable has one cycle of blocks. A middle vertex with excess spoils the variable of its own clause, which removes the extra x from the count. `acyc_of_isAcyclic` and `isAcyclic_of_acyc` connect the "no cycles" condition to Mathlib's `IsAcyclic`.

(An earlier draft assumed this lemma and used a different read-out gadget, which is no longer needed.)

## 4. The construction

Fix C. Let ρ be the absolute constant of ingredient 1 (matchings of at least ρm edges), and choose k > K(C) (below) and a fixed bipartite graph G_0 on m vertices that is a union of k induced matchings with at least ρm edges each. By ingredient 1 superconstantly many matchings of linear size are possible, so such a G_0 exists for every k. It has constant size.

**Constraints.** Given formulas φ_1, …, φ_k, let W ⊆ {0,1}^m be the set of indicator vectors of those S_r for which φ_r is satisfiable. A circuit of polynomial size checks membership with a witness (r and a satisfying assignment). By ingredient 2 there is a verifier with constantly many queries to an m-bit string y and a proof, and logarithmic randomness, that accepts every y ∈ W with some proof with certainty, and rejects with probability at least η' if y is at relative distance more than η from W. Here η is a small absolute constant to be chosen and η' depends on η only. Write every check as a CNF of constant size. Let R be the number of checks.

Replace every proof bit by a cloud of copies, one for each time it is queried, and every bit y_i by a cloud containing one copy for each query and w more copies, w = ⌈R/m⌉. Put equality constraints along the edges of a bounded-degree expander on every cloud. Let Φ be the resulting CNF. Every variable occurs a bounded number D of times, and |Φ| = Θ(R). The outputs are the w extra copies of each y_i.

If an assignment violates x' clauses of Φ, then by expansion all but O(x') copies agree with the majority of their cloud, and the majority values of y and the proof violate O(x') checks.

**The graph.** Take J for Φ and 2w disjoint copies of G_0, in which the two slots of the j-th extra copy of y_i are the vertex i of the copies 2j−1 and 2j. So the additional edges are the edges of the copies of G_0. Call the result F. N = Θ(R), with absolute constants, and mw ≥ R. (The weight w makes the copies of G_0 a constant fraction of F although m is constant.)

**If some φ_r is satisfiable,** take y = the indicator of S_r, its proof, and all copies of M_r. By (a), F has a linear forest without excess, because M_r is a perfect matching of S_r.

**Conversely,** let L be a linear forest of F with excess x ≤ δN. By (b), at most O(x) clauses are violated, so O(x) checks by the majority values. For δ small compared with η', the majority string y is within η of the indicator of some S_r with φ_r satisfiable. All but O(x) outputs agree with y and are unspoiled. So, apart from at most (2η + O(δ))·mw slots, a slot that belongs to a vertex of S_r has exactly one additional edge and the others have none. An additional edge between two unexceptional slots lies in a copy of G_0 and joins two vertices of S_r, so it belongs to the copy of M_r, because M_r is induced. The copies of M_r have 2w|M_r| edges in all, and L contains all but (2η + O(δ))·mw of them. Since |M_r| ≥ ρm, for η and then δ small compared with ρ, L contains at least half of them. These constants do not depend on k or C.

**Selecting.** Let δ₀ = δ/4, say, and run the assumed algorithm on F. If some φ_r is satisfiable, then opt ≤ N + (number of paths) is at most 2N, and the output contains a tour of length at most (1+δ₀)·opt. Its edges of length 1 form a linear forest (or a Hamiltonian cycle, from which one edge is removed) with at least ℓ(F) − 2δ₀N − O(1) edges, so with excess at most 4δ₀N + O(1). Adjusting δ₀ by a constant factor, this is at most δN for large N. So the output contains at least half of the copies of M_r for some r with φ_r satisfiable.

Return all r for which the output contains at least half of the copies of M_r, that is, at least w|M_r| ≥ ρmw edges. The M_r are disjoint and the output has at most CN = O(C·mw) edges, so at most K(C) = O(C/ρ) indices are returned. (If there are none, no φ_r is satisfiable.) Section 2 gives P = NP. ∎

## 5. Remarks

- *More edges.* With G_0 growing with n, k = m^Ω(1/log log m), so the same argument rules out N^(1 + c/log log N) edges for some c > 0. Here the matchings must also be constructible in polynomial time.
- *Randomized algorithms.* An algorithm that succeeds with high probability gives NP ⊆ BPP instead.
- *Why the candidates of `ONE_TWO.md` fail.* They are polynomial-time rules with a bounded degree, so some F defeats each of them for small δ. The explicit examples there are much simpler and give larger losses.
- *Consistency.* The argument uses that F has many edges. When F has O(N) edges, F itself is a sparse graph containing an optimal tour, and no contradiction arises: the copies of G_0 alone have at least 2kρmw edges, with k larger than K(C).

## Open

- Read the proofs of ingredients 1 and 2.
- What is the largest δ₀ this gives? Is there a barrier at 8/7, or at any explicit constant?
- Is there an unconditional version for restricted kinds of algorithm?
