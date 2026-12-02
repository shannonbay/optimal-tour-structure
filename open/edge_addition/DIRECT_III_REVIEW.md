# Referee review of open/edge_addition/DIRECT_III.md (issue #43), step III

**Status:** review by one AI agent, asked to look for errors; not a referee's report. The reviewer's scripts are not in the repository.

Reviewer: independent AI agent, no Lean, repo unchanged. Read: DIRECT_III.md in full, DIRECT.md step III,
DIRECT_REVIEW.md, the statements of Linked, ZEvent, XEvent, Row, SRow, Row.k2, Row.xl, SRow.relabel, core,
hasModel_of_sets in lean/TourSuperclass/Events.lean. Author scripts were read only after my own tests.

## Verdict

Step III is correct as written, up to presentation gaps (listed below), none of which needs a new idea.
I found no counterexample. Every proof was re-derived line by line; the claims the author flagged as weakest
(III.7 (d)/(f), III.15 (f)) were tested directly on real path decompositions; III.16 and III.17 were tested with my
own adversarial strip generator and a brute-force event finder.

## Lemma by lemma

- III.1-III.3: correct. III.3: "the rest after y lies in V[i', j]" needs S_j ∩ V[i, i'] ⊆ S_{i'}; it holds.
- III.4: correct (append ≤ p vertices to the P(q+1) order; restriction by III.2 is valid since S_{i_l} ∩
  V[i_{l-1}, i_l - 1] ⊆ S_{i_l - 1}).
- III.5: correct. Gap: in (b) an edge of G[U] may lie only in a bag with index ≤ i or > j; then both ends are in
  S_i (resp. S_j) and the edge is also in B_{i+1} (B_j). One sentence.
- III.6: correct; any minimum separator works (only III.5 (d) is used). Confirmed with leftmost and rightmost
  separators.
- III.7: correct. (d): the converse inclusion is right (take l maximal with v ∈ Right_l ∪ c_l). The phrase
  "(III.6 for cut vertices)" is not the reason; Y ∖ ∂Y ⊆ Right_s ∩ Left_{e+1} follows from the equality in (d)
  directly. (f): correct; when it is used in III.15 (f) one also needs "a vertex of V(K) ∖ K_g is not in
  c_{d_{g-1}}" (because c_{d_{g-1}} ⊆ X_g); implicit.
- III.8: correct; Row.meet holds for Q_g = K_g because K_g ∩ c_k = the K-corners only (III.15 (f)); for q ≥ 3 the
  pieces themselves would fail meet, as the author says. Contig correct.
- III.9, III.10: correct; III.10 is indeed not needed (every order is evaluated on admissible partitions only).
- III.11 (Lemma F): correct (paper proof; it is NOT machine-checked; only `core` is). Checked each case: the
  reduction of P_a, P_b to paths, the use of `core` (k1 = 0 < i0 because x ≠ a; k2 > i0 because x ≠ b' resp. a'),
  the straight case Z-event for (Q_1, P_b). Consistent with 12,602 brute-force event checks below.
- III.12: correct.
- III.13: correct; the "ends of the run" exception of DIRECT.md indeed does not exist: the proof shows a symbol
  unless both rails lie in every cut of Y.
- III.14: correct (needs r ≥ 2t-1; Z_g in odd blocks are disjoint because b moves in the even blocks).
- III.15: correct. (b) from III.13 and the definition of symbols; (d), (e) correct; (f) correct (interval property
  holds for any connected subset of Y).
- III.16: correct. ≤ 7 runs, |T1| ≤ 6, |T2|+|T3| ≤ 3 (the T3 path argument needs ℓ_g ∈ Left_{d_g}, true because
  a moves in block g), T4 hub model valid. All bounds attained in my test and never exceeded.
- III.17: correct. (a) ≤ 6 components with a corner (≤ 4 through ∂Y ∩ V(K), ≤ 2 exceptional), each present on an
  interval of block-boundary cuts, so ≤ 12 changes. (b) Facts 1 and 2 are right (Fact 2 again uses that both
  rails move in the block); |Π| = 1 gives a monochromatic K_g, |Π| = 2 gives exactly Lemma F's hypotheses, swapped
  labels force the event branch. (c) the row with event linkages in Z-blocks and rail segments elsewhere (incl.
  X-blocks: XEvent carries no linkage) is an SRow; SRow.relabel, ZEvent/XEvent.relabel, then Row.k2 (t Z-events in
  distinct pieces, needs l > 0, S connected) and Row.xl (n = m-1 ≥ 1 X-events, e strictly monotone) apply within
  their hypotheses. |T_ev| ≤ (t-1)+(m-2). Total t+m+11 non-nice blocks.
- III.18: correct; all cases covered (s = 0 including q = 0; s ≥ 1 with r ≤ 2t-2 or r ≥ 2t-1). The order of (i)-(iii)
  covers Y exactly once (III.15 (c)). The budget "≤ 2 exceptional components" is used separately by the trivial
  groups and by each K; that is legitimate (each is an upper bound). Constants: small_s, large_s majorize the
  counts (junctions ≤ q + #type-(ii) are inside (t-1)C(q,2)(κ'+1) + 2q).
- III.19: correct; recursion (R) matches the lemmas; κ_q ≥ κ_{q+1} and ≥ p-1 for the i = j case.
  Closed form verified against (R) for w ≤ 6, t, m ∈ [2, 11] ∪ {50, 300}: never exceeded.
  Erratum: for t = m = 3, w = 1, (R) gives f ≈ 2^30.0, not "about 2^31" (w = 0: 2,627 confirmed; w = 2: 2^67.6;
  w = 3: 2^132.2).

## Minor

- Notation clash: s is both the run start (Y[s, e], d_0 := s) and |Σ(Y)|.
- III.15 (f) and Fact 2 rely on "rails of K move in every block" (so corners at the two cuts differ and lie on
  opposite sides); worth saying explicitly for the Lean plan.
- The status table's "Nothing is conjectured" is fair; but Lemma F is paper-only.

## My tests (scratchpad/reviewiii)

- t_confine.py 300: real random path decompositions (p = 3..6, N = 12..40), 900 intervals, 1,980 runs with random
  block-boundary sequences, random K of 1-2 rails, both extreme separators. Checked III.5 (a)-(d), III.6, III.7 (d)
  equality and boundary property, III.7 (f) left and right, interval property (66,727 components), III.13 (2,363
  rail-rail edges), III.15 (f) corner claim (3,510 edges K_g -> V(K) ∖ K_g), K_g connected (1,408). No failure.
- t_strip.py (own generator, runs built directly, adversarial local search over partitions good for (Y, ∂Y), a
  superset of admissible): single_z 100 runs x 1000 steps: max runs 7, |T1| 6, |T2|+|T3| 3, |T4| 6 with 6,846
  K_{2,|T4|} models verified; single_noz 200 x 1500: T4 = ∅ always. pair 300 x 800: 31,016 partitions, |𝒞| = 6
  attained, max Π-changes 8 (bound 12), every non-nice block outside T_Π ∪ T_exc (16,821) satisfies Lemma F's
  hypotheses, and in the 12,602 with |K_g| ≤ 16 an event was found by brute force (Z by path enumeration, X by
  connected-set enumeration).
- t_rec.py: recursion vs closed form, examples.

## Author's scripts

iii_strip.py builds runs directly, so confinement (III.7 (f), III.15 (b), (f)) holds by construction there: it tests
the counting of III.13-III.17, not confinement (the author's "tested only indirectly" understates it: on built runs
it is not tested at all). iii_cuts.py tests III.5, III.6, pieces, W_l ∩ W_l' and rows on real decompositions, but not
III.7 (d) equality nor (f). My t_confine.py covers that gap. iii_end.py's end-to-end check is vacuous, as stated.
