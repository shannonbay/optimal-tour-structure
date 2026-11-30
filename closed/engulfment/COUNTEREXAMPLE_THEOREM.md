# Engulfment of the optimal tour fails for every nontrivial (N, k)

G'_k is a minimum-weight edge set of K_N that contains a Hamiltonian cycle and has minimum degree ≥ k.

**Theorem.** For every N ≥ 5 and 3 ≤ k ≤ N−2 there are metric edge weights, with values in {4, 6, 7, 8}, such that the optimal tour C_min and G'_k are both unique and C_min ⊄ G'_k.

The range is complete: G'_2 is an optimal tour, and G'_{N−1} = K_N. Because the optima are unique, existential and universal containment both fail.

**Corollary.** For N ≥ 5 and 3 ≤ k ≤ N−2, the statement "E(G'_{j−1}) ⊆ E(G'_j) for all 3 ≤ j ≤ k, for some choice of optima" is false: chaining it would give C_min ⊆ G'_k. (This does not say which step fails.)

## Lemma 1 (weights)

Suppose F is a graph on N vertices and C a Hamiltonian cycle of K_N with

1. C = P + e, where P ⊆ F is a Hamiltonian path and e ∉ F;
2. F contains some Hamiltonian cycle;
3. F has minimum degree ≥ k and exactly ⌈kN/2⌉ edges.

Give weight 4 to P, 7 to e, 6 to F∖P, and 8 to everything else. Then C is the unique optimal tour and F is the unique G'_k.

*Proof.* w(C) = 4(N−1) + 7 = 4N + 3. Another tour does not contain all of P (the only tour containing P is P + e), so it has at most N−2 edges of weight 4 and at least two of weight ≥ 6, and costs at least 4(N−2) + 12 = 4N + 4.

By 2 and 3, F is feasible for G'_k. Any feasible H has at least ⌈kN/2⌉ = |F| edges, at most N−1 of which have weight 4 and the rest weight ≥ 6. So w(H) ≥ 4(N−1) + 6(|F|−N+1) = w(F). Equality forces |H| = |F| and all weights in {4, 6}, i.e. H ⊆ F, so H = F. ∎

The weights are metric because 8 ≤ 4 + 4. Adding a small constant to every weight preserves the argument and makes all inequalities strict, so the failure survives small perturbations.

## Lemma 2 (reduction to a mixed graph)

Let R be the cycle 0,1,…,N−1 on Z_N. Suppose J is a graph with no edge of R, minimum degree ≥ k−2 and ⌈(k−2)N/2⌉ edges. Suppose J is *mixed*: it contains some but not all of the distance-2 pairs {c−1, c+1}. Then F = R ∪ J satisfies Lemma 1 for some C.

*Proof.* Going around the cycle of centres c, there are adjacent centres with one pair in J and the other not. After rotating and possibly reflecting, {−1, 1} ∈ J and e = {0, 2} ∉ J. Let P = R − {1,2} − {0,−1} + {−1,1}. This is the Hamiltonian path 0, 1, −1, −2, …, 2, whose ends are joined by e. So P ⊆ F, e ∉ F, and C = P + e is a tour. F contains the Hamiltonian cycle R, has minimum degree ≥ k, and has N + ⌈(k−2)N/2⌉ = ⌈kN/2⌉ edges. ∎

## Lemma 3 (mixed graphs exist)

For N ≥ 5 and 1 ≤ r ≤ N−4 there is a mixed J with no edge of R, minimum degree ≥ r and ⌈rN/2⌉ edges.

*Proof.* Let D_s be the set of distance-s pairs and Q the complement of R, which is (N−3)-regular.

*Two building blocks.*
- X = D_2 − {0,2} − {3,5} + {0,3} + {2,5}, for N ≥ 7. It is 2-regular and lies in D_2 ∪ D_3. It is mixed, since it lacks {0,2} and has {1,3}.
- M, for N ≥ 6 and h = ⌊N/2⌋: take the pairs {i, i+h} for 0 ≤ i < h, and replace {0,h} and {2,h+2} with {0,2} and {h,h+2}. It is a matching in Q, perfect if N is even and missing only N−1 if N is odd. It is mixed, since it has {0,2} and lacks {1,3}.

Let X_r = X ∪ D_4 ∪ … ∪ D_{3+(r−2)/2}, for even r. It is r-regular and mixed when the distances used are below N/2, i.e. for 2 ≤ r ≤ N−5 (N odd) or 2 ≤ r ≤ N−6 (N even).

*Cases.*
- **N = 5** (so r = 1): J = Q − {0,2} − {1,3} = {{0,3}, {1,4}, {2,4}}.
- **r = N−4, N ≥ 6:** J = Q∖M. Degrees are N−4, except one vertex of degree N−3 if N is odd.
- **r = 1, N ≥ 6:** J = M, plus the edge {N−1, h} if N is odd. That edge has distance h ≥ 3, so J is still mixed.
- **r even, 2 ≤ r ≤ N−5:** J = X_r. (For N even, r ≤ N−6 by parity.)
- **N even, r odd, 3 ≤ r ≤ N−5:** J = Q∖X_{N−3−r}. Complementing in Q preserves mixedness.
- **N odd, r odd, 3 ≤ r ≤ N−6** (so N ≥ 9): put s = (N−1)/2 ≥ 4. X_{r−1} uses distances at most (N−3)/2 < s. D_s is a Hamiltonian cycle, since gcd(s, N) = 1. Taking alternate edges around it, starting and ending at the same vertex, gives (N+1)/2 edges that cover that vertex twice and every other vertex once. Let J be X_{r−1} together with these edges.

In each case the edge count is ⌈rN/2⌉. ∎

The theorem follows from Lemmas 3 (with r = k−2), 2 and 1. ∎

## Remark: the failure is small

In these examples R has N−2 edges of weight 4 and two of weight 6, so it costs 4N + 4. Since C_min is the unique tour of cost 4N + 3 and weights are integers, R is the best tour inside G'_k and the relative gap is 1/(4N+3). Other instances are much worse: see `open/gap_bound/GAP_BOUND.md`.

## Verification

`python closed/engulfment/counterexample_family.py verify` checks:
- the hypotheses of Lemma 1 for all 666 pairs with 5 ≤ N ≤ 40;
- both optima and their uniqueness by exhaustive search, for all k with N ≤ 7;
- the same by Held–Karp and MILP, for all k with N ≤ 12.

**Lean.** The theorem is machine-checked for all N ≥ 5 and 3 ≤ k ≤ N−2 (`counterexample` in `lean/TourSuperclass/Counterexample.lean`), including the metric property and the uniqueness of both optima. It depends only on Lean's standard axioms.

The Lean proof uses Lemma 1 as above but replaces Lemmas 2 and 3 with a shorter argument, so it does not check those two lemmas as written, nor the instances built by `counterexample_family.py`:

- *Rotation.* If F contains the cycle R and a chord {a, b} but not {a−1, b−1}, then R − {a−1, a} − {b−1, b} + {a, b} + {a−1, b−1} is a tour whose only edge outside F is {a−1, b−1}. So any F that is not invariant under rotation works.
- *Construction.* If kN is even, take a circulant (Harary) graph containing difference s but not s', where 2 ≤ s, s' ≤ N/2, and replace {0, s} and {s', s+s'} with {0, s'} and {s, s+s'}. Degrees are unchanged, {1, 1+s} stays and {0, s} goes. For k even, s = k/2 and s' = k/2 + 1. For k odd and N even, s = N/2 and s' = (k+1)/2. If k and N are both odd, the Harary graph itself is not rotation invariant.

The written proof has not been refereed.
