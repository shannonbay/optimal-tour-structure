# A conditional barrier to sparse graphs containing a near-optimal tour

Issue #32. Distances are 1 on a graph F with N vertices and 2 elsewhere, ℓ is the largest size of a linear forest, and opt is the length of the best tour, as in `ONE_TWO.md`.

**Conditional theorem (proof outline).** Assume the interface lemma below. There is an absolute constant δ₀ > 0 such that, for every C, no polynomial-time algorithm returns, for every F, a graph with at most C·N edges containing a tour of length at most (1+δ₀)·opt, unless P = NP.

The order of quantifiers matters: δ₀ does not depend on C. So "for every δ, a graph with O_δ(N) edges and a (1+δ)-optimal tour" is impossible in polynomial time, whatever the dependence on δ. Finding a (1+δ₀)-optimal tour was already NP-hard. The point is that a sparse graph which merely *contains* one cannot be computed either.

It does **not** settle whether 8/7 can be beaten (#31): δ₀ is a small constant that is not computed here.

**Status.** This is an outline that leans on two published ingredients and one lemma that was not worked out in full. It is not refereed or formalized, and should be read with that in mind.
1. *Ruzsa–Szemerédi graphs* (Goel, Kapralov and Khanna, Lemma 7.1, statement read; proof in their full version, not read).
2. *PCPs of proximity* with constant query number and polynomial length (Ben-Sasson et al.; Dinur and Reingold). Recalled, theorem statements not seen.
3. *Interface lemma*, below. It is the standard gap-preserving reduction from bounded-occurrence constraint satisfaction to paths in bounded-degree graphs (Papadimitriou and Yannakakis prove MAX SNP-hardness of this problem), with a read-out gadget added. The reduction is recalled and its details are **not** checked here. The read-out gadget is.

## 1. The idea

Let G_0 be a bipartite graph on m vertices whose edges are a union of k *induced* matchings M_1, …, M_k, each with at least ρm edges. Let S_r be the set of vertices of M_r. Induced means that inside S_r the only edges are those of M_r.

Attach to G_0 a verifier that lets a path system leave exactly the vertices S_r free, and only if a formula φ_r is satisfiable. A near-optimal linear forest must then use almost all of some M_r with φ_r satisfiable. A sparse subgraph can contain a large part of only a bounded number of the M_r. So from the sparse graph one reads off a bounded set of indices that contains a satisfiable formula, if there is one. This is a *selector*, and selectors solve SAT.

## 2. Selectors solve SAT

**Lemma.** Let K < k be constants. Suppose a polynomial-time algorithm, given k formulas, returns at most K of them, including a satisfiable one whenever one exists. Then P = NP.

*Proof.* Given ψ with n variables, keep a list of restrictions of ψ, at first just ψ. For each variable in turn, replace every formula in the list by its two restrictions. While the list has at least k members, apply the algorithm to k of them and discard the k − K or more that it does not return. If some member of the list is satisfiable, this stays true. The list never has more than 2k members, and after n rounds its members are constants. The total number of calls is at most O(kn). ∎

## 3. The read-out gadget

Strands of the verifier pass through pairs of vertices p, q. For a slot pair v, w (the same vertex of G_0 in two copies of it, each with a private tail, so that v and w have one free place), take vertices g, h, g' and edges pq, pg, gh, hg', g'q, gv, g'w. The *missing degree* counts unused places.

**Fact** (checked exhaustively, `barrier.py`). There are exactly two states with no missing degree:
- *bit 0:* pq, gh, hg', gv, g'w are used, and v and w have no other edge;
- *bit 1:* pg, gh, hg', g'q are used, and v and w each use an edge outside the gadget, which can only be an edge of G_0.

Without the middle vertex h there would be a third state.

So a slot vertex is available to edges of G_0 exactly when its bit is 1, and the bit can be read by the verifier from whether pq is used.

## 4. The interface lemma (assumed)

A *constraint system* has Boolean variables, each in a bounded number of constraints of bounded size.

**Interface lemma.** There are absolute constants a, b such that the following holds. Given a constraint system Γ of size n with some variables marked as *outputs*, one can construct in polynomial time a graph J of bounded degree with at most a·n vertices, with a read-out gadget for every output variable, and a number β, such that:
- *completeness:* every assignment satisfying Γ is realized by a linear forest in which every gadget of J shows the assigned bit, with missing degree β + O(1) outside the slots;
- *soundness:* every linear forest in which the missing degree, slots included, is at most β + x defines an assignment that violates at most b·x constraints, and all but b·x read-out gadgets are in the state with no missing degree that shows the assigned bit.

## 5. The construction

Fix C. Choose k > K(C) (below) and a fixed bipartite graph G_0 on m vertices that is a union of k induced matchings with at least ρm edges each, ρ an absolute constant. By ingredient 1, matchings of linear size can be superconstantly many, so such a G_0 exists for every k. It has constant size.

Given formulas φ_1, …, φ_k of size n, let L be a large even number, polynomial in n. Consider the language W of strings of length mL that repeat the indicator vector of S_r L times, for some r with φ_r satisfiable. It is in NP, so by ingredient 2 there is a system of constraints of bounded size on mL input variables and polynomially many proof variables, such that strings in W have a proof satisfying everything, and for strings at relative distance more than η from W every proof violates at least an η' fraction. By repeating one of the two parts, the numbers of input and proof variables are made equal up to a constant factor, and by equality constraints along expanders every variable occurs a bounded number of times. (Both are standard.) Let Γ be the system, with the input variables as outputs, and J the graph of the interface lemma.

Take L disjoint copies of G_0. Their vertices are the slots, each with a private tail. Pair the copies, and let the two copies of a vertex in a pair of copies share a read-out gadget, whose bit is the corresponding input variable. F is the union of J, the copies, and the tails. N = Θ(mL), with absolute constants.

*If some φ_r is satisfiable,* take the assignment for S_r with its proof, and all L copies of M_r. Every slot vertex with bit 1 uses its edge of M_r, and those with bit 0 use their gadget edge. So the missing degree is β' + O(1), where β' is β plus the fixed contribution of the tails.

*Conversely,* let L' be any linear forest with missing degree at most β' + x, x = δN. By soundness at most bx constraints are violated, so for small δ the input string is within η of the string of some S_r with φ_r satisfiable. All but O(x) read-out gadgets show their bit, and all but x slot vertices use their free place. A slot vertex whose gadget shows 0 uses it for the gadget edge. So L' uses G_0-edges only between vertices showing 1, up to O(x) exceptions. Up to (η + O(δ))mL exceptions these vertices are those of S_r in all copies, and the edges of a copy of G_0 inside S_r are those of M_r, because M_r is induced. All but O(x) + O(η)mL of the vertices of S_r in the copies use such an edge. Choosing η and then δ small compared with ρ, L' contains at least half of the edges of the copies of M_r. These constants do not depend on k or C.

**Selecting.** Run the assumed algorithm on F with δ₀ small compared with δ. If some φ_r is satisfiable, its output contains a tour of length at most (1+δ₀)·opt, hence a linear forest of F of size at least ℓ(F) − 2δ₀N, and the missing degree of that forest is at most β' + δN for large N. So the output contains at least half of the copies of M_r for some r with φ_r satisfiable. Return all r for which it contains at least half of the copies of M_r, that is, at least ρmL/2 edges. The M_r are disjoint and the output has at most CN = O(C·mL) edges, so at most K(C) = O(C/ρ) indices are returned. If more than K(C) were returned, or none, no formula is satisfiable or the assumption fails, and any K(C) may be returned. Section 2 gives P = NP. ∎

## 6. Remarks

- *More edges.* With G_0 growing with n, k = m^Ω(1/log log m), so the same argument rules out N^(1 + c/log log N) edges for some c > 0. Here the matchings must also be constructible in polynomial time.
- *Randomized algorithms.* An algorithm that succeeds with high probability gives NP ⊆ BPP instead.
- *Why the candidates of `ONE_TWO.md` fail.* They are polynomial-time rules with a bounded degree, so some F defeats each of them for small δ. The explicit examples there are much simpler and give larger losses.
- *Consistency.* The argument uses that F has many edges. When F has O(N) edges, F itself is a sparse graph containing an optimal tour, and no contradiction arises: the copies of G_0 alone have about kρmL edges, with k larger than K(C).

## Open

- Prove the interface lemma in full, or find a published reduction that gives it.
- Read the sources for ingredients 1 and 2.
- What is the largest δ₀ this gives? Is there a barrier at 8/7, or at any explicit constant?
- Is there an unconditional version for restricted kinds of algorithm?
