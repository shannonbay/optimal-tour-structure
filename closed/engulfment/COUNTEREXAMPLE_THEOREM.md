# Engulfment of the optimal tour fails for every nontrivial (N, k)

G'_k is a minimum-weight edge set of K_N that contains a Hamiltonian cycle and has minimum degree ≥ k.

**Theorem.** For every N ≥ 5 and 3 ≤ k ≤ N−2 there are metric edge weights, with values in {4, 6, 7, 8}, such that the optimal tour C_min and G'_k are both unique and C_min ⊄ G'_k.

The range is complete: G'_2 is an optimal tour, and G'_{N−1} = K_N. Because the optima are unique, existential and universal containment both fail.

**Corollary.** For N ≥ 5 and 3 ≤ k ≤ N−2, the statement "E(G'_{j−1}) ⊆ E(G'_j) for all 3 ≤ j ≤ k, for some choice of optima" is false: chaining it would give C_min ⊆ G'_k. (This does not say which step fails.)

The proof has three steps. Lemma 1 reduces the theorem to finding a suitable graph F. Lemma 2 shows that F is suitable as soon as it contains the cycle 0, 1, …, N−1 and is not invariant under rotation. Lemma 3 builds such an F from a Harary graph. The Lean proof and `counterexample_family.py` use the same three steps and the same graphs.

## Lemma 1 (weights)

Suppose F is a graph on N vertices and C a Hamiltonian cycle of K_N with

1. C = P + e, where P ⊆ F is a Hamiltonian path and e ∉ F;
2. F contains some Hamiltonian cycle;
3. F has minimum degree ≥ k and exactly ⌈kN/2⌉ edges.

Give weight 4 to P, 7 to e, 6 to F∖P, and 8 to everything else. Then C is the unique optimal tour and F is the unique G'_k.

*Proof.* w(C) = 4(N−1) + 7 = 4N + 3. Another tour does not contain all of P (the only tour containing P is P + e), so it has at most N−2 edges of weight 4 and at least two of weight ≥ 6, and costs at least 4(N−2) + 12 = 4N + 4.

By 2 and 3, F is feasible for G'_k. Any feasible H has at least ⌈kN/2⌉ = |F| edges, at most N−1 of which have weight 4 and the rest weight ≥ 6. So w(H) ≥ 4(N−1) + 6(|F|−N+1) = w(F). Equality forces |H| = |F| and all weights in {4, 6}, i.e. H ⊆ F, so H = F. ∎

The weights are metric because 8 ≤ 4 + 4. Adding a small constant to every weight preserves the argument and makes all inequalities strict, so the failure survives small perturbations.

## Lemma 2 (rotation)

Let R be the cycle 0, 1, …, N−1 on Z_N. Suppose F contains R, has minimum degree ≥ k and has exactly ⌈kN/2⌉ edges. Suppose some chord {a, b} is in F but its shift e = {a−1, b−1} is not. Then F satisfies Lemma 1 with

C = R − {a−1, a} − {b−1, b} + {a, b} + {a−1, b−1}.

*Proof.* C is the Hamiltonian cycle that runs b−1, b−2, …, a, then b, b+1, …, a−1, then back to b−1 (Pósa's rotation of R along the chord). Its only edge outside F is e, so P = C − e ⊆ F. F contains the tour R. ∎

The step from {a, b} to {a−1, b−1} is rotation by −1. So any F satisfying the first sentence of the lemma works unless it is invariant under rotation.

## Lemma 3 (construction)

For N ≥ 5 and 3 ≤ k ≤ N−2 there is an F as in Lemma 2.

*Proof.* Let H be the Harary graph on Z_N: all pairs at cyclic distance 1, …, ⌊k/2⌋, and, if k is odd, also the pairs {i, i + ⌊N/2⌋} for 0 ≤ i < N/2 (N even) or 0 ≤ i ≤ (N−1)/2 (N odd). It contains R, has minimum degree k and ⌈kN/2⌉ edges.

**N and k both odd.** Take F = H and write h = (N−1)/2. Since k ≤ N−2, the distances up to ⌊k/2⌋ are less than h. The pair {0, h} is in H. Its shift {−1, h−1} = {2h, h−1} is also at distance h, but it is not {i, i+h} with 0 ≤ i ≤ h: that would need i = h−1 and i+h = 2h, or i = 2h. So a = 0, b = h works.

**Otherwise** H is a k-regular circulant graph. Choose distances s in H and t not in H with 2 ≤ s, t ≤ N/2:
- k even: s = k/2 and t = k/2 + 1;
- k odd, N even: s = N/2 and t = (k+1)/2.

Both choices are in range because 3 ≤ k ≤ N−2. Let

F = H − {0, s} − {t, s+t} + {0, t} + {s, s+t}.

Since s ≠ t and s + t < N, the vertices 0, s, t, s+t are distinct. The removed pairs are at distance s, so they are in H, and the added ones are at distance t, so they are not. Every degree is unchanged, and R stays because s ≥ 2. The pair {1, 1+s} is in H and is not one of the two removed. Its shift {0, s} was removed. So a = 1, b = 1+s works. ∎

The theorem follows from Lemmas 3, 2 and 1. ∎

## Remark: the failure is small

In these examples R has N−2 edges of weight 4 and two of weight 6, so it costs 4N + 4. Since C_min is the unique tour of cost 4N + 3 and weights are integers, R is the best tour inside G'_k and the relative gap is 1/(4N+3). Other instances are much worse: see `open/gap_bound/GAP_BOUND.md`.

## Verification

**Lean.** The theorem is machine-checked for all N ≥ 5 and 3 ≤ k ≤ N−2, including the metric property and the uniqueness of both optima. It depends only on Lean's standard axioms. The parts are in `lean/TourSuperclass/`: Lemma 1 is `lemma1` (`Weights.lean`); Lemma 2 is `rotate` and `Good.counterexample`, Lemma 3 is `switch_good` and `odd_good`, and the theorem is `counterexample` (`Counterexample.lean`).

**Computer checks**, independent of Lean. `python closed/engulfment/counterexample_family.py verify` checks:
- the hypotheses of Lemma 1 for all 666 pairs with 5 ≤ N ≤ 40;
- both optima and their uniqueness by exhaustive search, for all k with N ≤ 7;
- the same by Held–Karp and MILP, for all k with N ≤ 12.

The written proof has not been refereed. An earlier version used a different construction (commit `2da3035` and before).
