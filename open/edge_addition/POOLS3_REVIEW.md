# Referee review of open/edge_addition/POOLS3.md (issue #37), Theorem TI

**Status:** review by one AI agent, asked to look for errors; not a referee's report. The reviewer's scripts are not in the repository.

Reviewer: independent AI referee. No Lean. Repo unchanged. Scripts in this folder (rv_common.py, rv1_exhaustive.py,
rv2_random.py, rv3_ratio.py), written before reading the author's scripts.

## Definitions checked against lean/TourSuperclass/TypeOne.lean
`TypeOne`: C = 0..n-1 in S; `once`: a chord crosses at most one other chord; `quad`: if chords ab, cd cross then
(a~c and b~d) or (a~d and b~c) (~ = CycAdj). Crossing in the linear order of Fin n equals crossing on the cycle.
Consequence (used throughout): a chord xy can only be crossed by (x+1)(y+1) or (x-1)(y-1) (the mixed choice
(x+1)(y-1) lies in one arc and cannot cross). So a crossed quad is x, x+1, y, y+1 with chords xy, (x+1)(y+1),
sides x(x+1), y(y+1); in the notes' naming a=x, c=x+1, b=y, d=y+1, cyclic order a, c, ..., b, d, ....
The structure POOLS3 uses (each chord crossed at most once, crossing chords have C-adjacent ends) is exactly the
Lean definition. Quads <-> crossing pairs bijectively (each crossed chord is in exactly one quad).

## O1 — correct
Chords at x crossed via x+1 are crossed by (x+1)(y+1); two such, xy and xy' (y before y' from x), give
(x+1)(y'+1) whose arc from x+1 contains y but not x, so it crosses xy as well: violates `once`. Hence <= 1 crossed
chord at x via x+1, <= 1 via x-1, deg_X <= 2, deg_P0 <= 4, |X| <= N, |P0| <= 2N. The same argument shows that every
quad with side x(x+1) is {x u, (x+1)(u+1)}, so a C-edge is a side of <= 1 quad. Two quads CAN share a vertex
(x in a quad with x+1 and one with x-1) and even two vertices; this is harmless (sides are distinct).
Exhaustive check n <= 9: deg_X <= 2 and sides distinct in all 16,651 type-I chord sets.

## Lemma L — correct after a one-line fix
Claim: sides of Q2 != Q1 lie in one component of C - ac - bd. The written proof says a2b2 must avoid crossing
"two" chords; it also has to exclude a2b2 crossing exactly one of ab, cd. Fix: ab already crosses cd, so if a2b2
crossed ab (or cd), `once` for ab (or cd) forces a2b2 = cd (or ab), i.e. Q2 = Q1. So a2b2 crosses neither, and the
four cases (a2=b or b2=a) and (a2=c or b2=d) each give b=c, a2b2 = bd, a2b2 = ca or a=d: all impossible. Checked.

## Lemma H — correct (induction should be stated abstractly)
F = C - (sides of twisted quads) + (their chords); sides distinct and chords distinct, so F is 2-regular.
Minimal inner arc E_I of a twisted quad: by L, a twisted Q2 with a side in E_I has both sides there and a strictly
shorter arc, contradiction; hence no twisted quad uses a C-edge of E_I, and b, c get no other change, so F contains
a-b-(E_I)-c-d. Contracting to the edge ad gives the cycle C' = (d..a) + ad. Needed for the induction (not written):
(i) the hypothesis must be the abstract statement "cycle + set of 4-tuples (a,c,b,d) in cyclic order a,c..b,d with
distinct sides, pairwise laminar in the sense of L => twisting gives one cycle"; (ii) laminarity and cyclic order are
inherited by C' (by L applied to Q1 vs Q3, all of a,c..b,d lies in one component of C - sides(Q3), so contraction
preserves components); (iii) ad is not a side of any remaining quad (it is a new edge), so it survives in F' and
F = F' with ad subdivided. C' may be a 2-cycle (if d..a is one edge); then no quads remain. All fine.
Checked: all 35,580 subsets of quads of all type-I graphs n <= 9 give one Hamiltonian cycle; 20 random subsets
each for 300 random type-I graphs n <= 60 (up to 17 quads).

## Lemma Q — correct
Twist change on cut A = (#chords crossing) - (#sides crossing): ab|cd -> -2; 1|3 -> 0; trivial -> 0;
ac|bd -> +2; ad|bc -> 0 (all four cross). For a twisted quad the T-quartet is ab|cd, and every T-edge split of
{a,b,c,d} is then trivial, 1|3 or ab|cd, so +2 never occurs. Conversely a fundamental cut splitting a quad ab|cd
forces quartet ab|cd, so every such quad is twisted. The twist set depends only on T (quartets are global, not
per cut), and contributions of different quads add because sides/chords are disjoint across quads. So
|F_T ∩ δA_f| = 2r - 2u(A_f) exactly.

## Lemma U — correct
Both sides of a fundamental cut are connected. Inter-run B-chords (>= r-1, since runs + chords of S[B] are
connected) are true chords; both open arcs contain A-vertices; an S[A]-path between them needs an edge between the
open arcs avoiding x, y, which must be a chord crossing xy (C-edges between the arcs pass through x or y). So each
inter-run B-chord is crossed by an A-chord, giving a quad split A-chord|B-chord; injective by `once`.
Remark: combined with Lemma H/Q (twisting the quads split by A gives a Ham. cycle crossing 2r - 2u >= 2) one gets
u(A) = r - 1 exactly for every bond. Confirmed: equality in all 694,153 bonds of all type-I graphs n <= 9.

## Lemma B — correct after fixing the statement
As written ("B ∩ A = ∅") it is false/unclear: the argument needs A = V \ B (the other open arc lies in A only
then). With A = V \ B the proof is right (an uncrossed chord is a 2-cut, B lies in one arc). Verified on both
sides of all bonds n <= 9. Not used by Theorem TI.

## Theorem TI and U_2(S) <= 2N — correct
F_T ⊆ P0 is a Hamiltonian cycle (H) crossing every fundamental cut exactly twice (Q + U, and >= 2 trivially).
Hence W = F_T - edge is a spanning tree in P0 of T-congestion <= 2, and Ψ(P0) <= 2, so by Theorem A
(c <= Φ <= Ψ; upper bound uses the MST, any T would do) c(P0) <= 2 and U_2(S) <= |P0| <= 2N (indeed
|P0| = N + 2·#quads <= 2N). No Ding or K_{2,t} needed for this statement.
Checks: every spanning tree of every type-I graph n <= 7 (21,044 (S,T) pairs) and 30 random/star/chord-biased
trees for each graph n = 8, 9 (536k pairs): F_T Hamiltonian, ⊆ P0, max crossing 2. 300 random type-I graphs
n <= 60 x 15 trees: same. End to end (rv3_ratio.py): 150 graphs n = 6..9, 6 weightings each (tree-biased),
exact Held–Karp: best tour in P0 / opt <= 1.161 (bound 2).

Caveat on scope: the "Consequences" paragraph (feeding k_p = 2, Δ_p = 4 into Theorem R) inherits the open status
of Theorem R (gap per POOLS2_REVIEW, the z-fix), of the augmentation step [S], and of Ding's structure theorem; and
of whether Ding's "type-I" pieces are exactly Lean `TypeOne` graphs with the reference cycle given. Not reviewed
here beyond noting that TI itself is unconditional.

## Author's scripts (read after forming the view)
common.is_type_one matches the Lean definition. Generators are restricted (polygon dissections with both
diagonals added in some 4-faces; ladder strips with fans and ears), not all type-I graphs; t5/t7 test F_T (cycles,
crossing) on random/star/climbed trees, t4 tests the bond inequality, t6(a) Lemma H only on strips, t1/t2 exact MILP
min-congestion W ⊆ P0 (tests the pool claim, not F_T). They test what is claimed, on narrower families than an
exhaustive enumeration; my exhaustive n <= 9 enumeration covers all type-I graphs.

Minor text issues: Lemma Q's parenthetical "ac|bd and ad|bc impossible" is right but ad|bc would be harmless anyway
(net 0); the first observation in "Quartet/twist idea" (checked by cases) is what Lemma Q proves.
