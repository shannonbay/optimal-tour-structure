# Referee report: open/edge_addition/POOLS.md (issue #37)

**Status:** review by one AI agent, asked to look for errors; not a referee's report. The reviewer's scripts are not in the repository.

Reviewer: independent AI referee, paper only (no Lean). Repo unchanged.
Scripts (this folder): `lemmaC.py`, `thmA.py`, `blocklemma.py`.

## Summary verdict
Every proof I checked holds line by line, with one real error: Theorem G's
claim that the factor depends "on t and m only". The proof gives
k <= k_B + Delta_B + 2, and Delta_B can be as large as D + m. So the factor also
depends on D. The issue #37 comment says "t, m and D", which contradicts
POOLS.md. Corrected, the theorem is proved: for fixed t, m and D,
the pairs number O(N) and the factor is constant. There are also minor gaps
(below). No counterexample to any corrected statement.

## Theorem A (Phi/2 <= c <= Phi): correct
- Upper bound: T is an MST of the weighting. d <= d_T. The optimum is over all
  tours, and its steps expand to a closed spanning walk of S, so opt >= w(T).
  Then len(H) <= sum_e w_e cross_T(H,e), and max_w min_H = Phi_T by scaling.
- Lower bound: weights w_e + eps on T and M on the other edges. All of them are
  positive, so no continuity argument is needed. Then d = d_T and
  opt <= 2(w(T) + (N-1)eps). Since len(H) >= sum w cross, the ratio is
  >= Phi_T/2 - o(1).
- Minimax: the game is finite (tours in G against edges of T), and w on the
  simplex is the mixed strategy over edges. Correct.
- Phi = Psi = k(C) for a single tour: fundamental cuts of spanning trees are
  exactly the bonds. Correct. U_c <= V_c and V_{2c} <= U_c: correct.
- Check (`thmA.py`): 25 random S with N=6 and random pair sets. Phi is exact,
  from an LP over all tours in G and all spanning trees. The proof's weighting
  gave a ratio >= Phi/2 in every instance (always about Phi/2). A hill-climb over
  weightings never went above Phi; the largest value was 0.75*Phi.

## Lemma N: correct
With eps inside A and B and weight 1 on the bond, opt <= 2 + O(eps). Every
crossing step costs >= 1. So the number of crossings is <= 2c, there are at most
c runs in A, and pc(G[A]) <= c. The remark about bond sides that overlap in at
most one vertex is only heuristic. It is right for a disjoint family: the pairs
inside the sides are disjoint, and the sum of |A_i| - c is <= 2|E(S)|. But it
says nothing about combining overlapping constraints in other ways.

## Lemma C: correct (minor omission)
I followed the induction case by case. The crossing counts are as claimed and
every jump has length <= 3. The base case T = single edge (T_a = {a}, a1 = b,
T1 = {b}) is not stated but is trivial. `lemmaC.py` implements the proof's
construction literally and checks it on 12,200 cases (random trees up to 40
vertices, all pairs in stars and paths up to 24 vertices): exact counts in every
case. The author's `cubepath.py` checks existence, not the construction, by
Held-Karp with total crossing equal to 2(n-1) - d(a,b). That is valid: parity
and the lower bounds 1 and 2 force the exact counts. It does test the claim.

## Pool Lemma: correct; converse: correct
- The vertices within P-distance 3 number <= D^3 - D^2 + D <= D^3, so
  |G| <= N D^3/2.
- The T-path of a step lies in the union of the T-paths of its <= 3 W-edges.
  Summing gives cross_T(H,f) <= 2k. Then Theorem A.
- Converse: a tour minus one edge has T-congestion <= Psi. Special cases
  (P = S; P = a Hamiltonian path of an order with bounded k(C)): correct.

## Block Lemma: correct
- Degree: a vertex has pairs only in its top block, and is a proxy only there.
  This gives D + D + 2 + 1.
- T cap B is a spanning tree of B. The renamed W_B, reduced to a spanning tree
  of B - v_B, together with the chains, is a spanning tree of S.
- Load in block B: <= k from W_B, <= deg_{W_B}(v_B) <= D from renaming on
  path(p_B, v_B), and <= 2 from chain edges. Chain edges at cut vertices inside
  B load only the child blocks.
- `blocklemma.py`: independent implementation with P_B = E(B), W_B = T cap B.
  1,500 cases (random block graphs, MST trees). W is a spanning tree inside the
  pool, the degree is <= 2D+3, and the congestion is <= D+3 in all of them.

## Theorem G: correct after fixing the statement
Per block I verified:
- q <= (t-1)C(m,2) (2-connectivity plus K_{2,t}).
- Connectors <= |H| - 1. T-hat is bipartite H / contracted components, and in
  the Steiner subtree every connector has degree >= 2.
- deg Q_x < t. Branch sets {x}, K, and t neighbours, each T-adjacent to x.
- Components of Q_x <= (m-1)(t-1):
  - every component of Y contains a heavy vertex other than x;
  - each Z touches Y, by a light edge to a non-leaf or by its second heavy
    neighbour;
  - fewer than t of the Z touch one component of Y.
- Load: R_x edges load only K and the edge K-x, each fewer than t times. R_0
  edges and attachments load each tree edge at most once.

In fact k_B <= t + 2m - 2 + (t-1)m(m-1) for m >= 2, because q cancels between
|R_0| <= pieces - q and m + q - 1. So the stated k_B is conservative.

**Error.** "constant factor depending on t and m only". The stated bound is
k <= k_B + Delta_B + 2 with Delta_B <= max(D+m, ...). The Delta_B term comes from
the Block Lemma's renaming of v_B when v_B is light (W_B degree up to D).
`blocklemma.py` shows this: a wheel with n rim vertices plus a pendant edge at
the hub, rooted at the pendant, D = n, m = 0, and T the hub star. The
constructed W has congestion exactly n (5, 10, 20, 40). The pool itself may still
be good (the rim path plus (h,p) has congestion 2), so D-independence is not
disproved. It is just not proved.

Fix: state the factor as 2(k_B + max(D+m, m+(t-1)m^2) + 2), depending on t, m
and D. The qualitative claim (fixed t, m, D gives O(N) pairs at a constant
factor) stands.

Minor points:
- "If m >= 2" in the Q_x component count should read "if |H| >= 2". When
  |H| = 1, Y is empty and Q_x is connected.
- "Ding-type augmentations ... not 2-summed into unbounded chains" in the
  coverage list is not argued.

## Failed approaches (section 6)
- **4. Fixed W is equivalent to one good tour.** Correct: Lemma C, Psi = k(C),
  and the converse via a Hamiltonian path. Bounded degree is not even needed.
  The zigzag-bond count is correct.
- **1, 2, 3. 2-sum composition, prescribed endpoints, hub splitting.**
  Heuristic: plausible obstacles to *those constructions*, not impossibility
  results.
  - In 2, the graph in which the "Hamiltonian path from X_p to X_q" lives is not
    specified, so the claim "only if q = p +/- 1 or at an end" cannot be checked.
  - In 1, "needs 2 + 2 on f" is not explained.
- **5.** Fine as a remark. It says itself that the claim is shown only for fans.

## Author's scripts
- `cubepath.py`: tests Lemma C's statement exhaustively for small n. Good.
- `test1.py`: tests only the inequalities in the upper bound of Theorem A
  (len <= sum w cross, opt >= w(MST)) at random weights. It does not test the
  lower bound or Phi exactly. The wheel value "Phi = 4" is a maximum over 40
  random trees, so it is a lower estimate. That is consistent with the theory
  (Phi = k(C)).
- `theoremG.py`: every family is a single block with S - H connected (q = 1)
  and H given by hand, not defined by degree > D.
  - It never exercises the case of several components of B - H (the q
    attachments and the |H| >= 2 component argument).
  - It never exercises the Block Lemma.
  - It does not check K_{2,t}-freeness or deg Q_x < t; it records them as stats
    only.
  - It does test that W is a spanning tree inside the pool and measures its
    congestion.
  - So the section 4 check sentence is accurate, but the checks cover less of
    Theorem G than "Checks" suggests.
- `ffx.py` / `adv.py`: the open case only. The paper reports them as
  inconclusive, correctly.
