# Lemma 5.7 and Theorem 5.1 of Ding, arXiv:1702.01355v1

**Status.** Written by one AI agent and reviewed once by an independent AI agent (`DING_57_REVIEW.md`), who found no error in 5.7R and one constant to tidy (applied below: cut at about rung 10). The marks "proved" and "verified" are the author's. Examples A and B of 1.2 are confirmed by separate code (`ding_57.py`); error C is confirmed by the reviewer's own construction. The reviewer re-derived 5.7R (0), (1), (3), (4) (redoing the Deep Lemma's enumeration independently) and (5), the assembly steps (f) and (h), and error C. Checked on random instances by the reviewer, not re-proved line by line: 5.7R (2) and the fan contraction. Step (g) of the assembly is unclear after review. Checked by one agent only (the author): 3.1, 3.2, 3.4, 4.1–4.5 (with the repair of 4.2), 5.2, 5.3, 2.x. Quoted and checked by nobody: Ding's 1.2 (used in 3.1) and 3.3. The scripts `step.py` and `deep.py` named below, and the reviewer's scripts, are not in the repository. Nothing here is in Lean.

Symbols read from `pdftotext -layout` of the PDF (it keeps primes, <=, union; it loses the bar of "not in").
Only v1 exists on arXiv; a search by title/author found no journal version or erratum.

Conventions. "int3" = internally 3-connected. A criterion used below (his proof of 2.3): a 2-connected graph that is not a
cycle is int3 iff for every 2-cut {u,v}: exactly two components, one of them a single vertex, and uv not an edge.
A strip S has pairs of ends (a,b),(c,d). If ab is an edge of G, take it into S. "Pruning" a subgraph of a ladder = take its 2-core.
If a strip lacks ab, then (min degree >= 2) a and b have chords; noncrossing is impossible, so they cross, and type-I gives
the cell a~x,y, b~x,y with x,y next on the paths. Then the sides of a and b can be swapped (swap fact).

# 1. Lemma 5.7
## 1.1 What the text says
"J as described in Lemma 5.6", "maintaining the same corners": the 8-cycle, so J HAS both end edges. There is no reading in which J lacks ab:
5.6's J is the full 8-cycle (and with the ends cut off it would not have min degree 2).
J IS a minor of S0 with the same corners, also if ab is missing: contract by; then b~a (from ay); both b and a go on along their
paths. S0 has 8 rungs, use e3..e6 for the two chords. So G' is a minor of G and K2,n-free. NO ERROR here. [proved]
## 1.2 Definite errors in the step (step.py)
A. "G' is int3" FALSE: G has a vertex w of degree 2 with neighbours a,b; ab not an edge. In G' w hangs on the edge ab.
   S0 is maximal if a,b have further outside neighbours. Example: ladder of 10 (or 14) pairs with crossing cells at the ends, K4 outside,
   each corner joined to two vertices of K4, plus w. G int3, G' not (computer-checked).
   Also false if G = S0, or S0 + one vertex on c,d, or S0 + two vertices w1~a,b, w2~c,d (x1, x8 adjacent of degree 2).
B. "no fans of length >= 8" FALSE: a fan of length 7 with centre a whose last rim vertex r is adjacent to b, ab not an edge. In G' b
   is adjacent to a and becomes the new rim end: length 8 (computer-checked: 7 -> 8, both int3).
C. The way back FALSE: a second strip S1 with ends a,b, starting with plain paths a u.., b v..: in G' it has end edge ab. In G that edge
   is missing and a, b have degree 1 in S1: not a strip of G with these corners (degree condition); it must be shortened.
   (Example C in step.py: G, G' int3. Confirmed by the reviewer's own construction: K5 outside, S0 maximal, S1 hung on (a,b).)
These are constructions for the STEP. The strip can be as long as one wants, so |G| >= p is no obstacle. They are not
counterexamples to the qualitative lemma, which is proved below with other constants. Whether 5.7 holds with exactly "< p" and ">= 8" is
not determined (p = f4.5 is any function that works for 4.5).
## 1.3 What is right
(c) S0 maximal, J embedded in a strip T of length >= 6 of G': T has more than the 8 vertices of J (6 disjoint rungs need 12). x1x8 is
crossed by no chord of T (its ends would be interior vertices of J). Put S0 for J (swap fact if needed): a strip
of G properly containing S0. Contradiction. [proved, if no w]   (e) |G'| < |G|. [proved]

## 1.4 Repaired statement
5.7R. Let G be int3, K2,n-free, without fans of length >= 3 (as in 5.1). Let M = 60n, p' = f4.5(n,M). Let m=30 <= all strips below (M scaled by m).
Then G = graph on Q plus <= p'/4 pairwise almost disjoint strips of length >= m, |Q| <= 2p'.
(M only has to be large enough: M = 100 n m, say; constants are not optimised.)
Proof.
(0) If |V(G)| <= |V(S)|+3 for some such strip S: done. Otherwise choose a family 𝒮 of pairwise almost disjoint strips of length >= m of G with
 |union of the vertex sets| maximum, then |𝒮| minimum.
(1) Replace every S in 𝒮 by J (8-cycle, end edges present), one after the other; delete all degree-2 vertices w with neighbours a,b, where ab is an end
 pair. Result G'. w is in no other strip S_i of 𝒮 (a,b would both be corners of S_i and neighbours of w in S_i. w interior: the path
 a w b is too short. w a corner: its path neighbour among a,b is not a corner). Minor: ab comes from w or from the cell.
(2) G' is int3. Let G1 = G/aw (or no w) + missing ab, cd. Unsubdividing keeps int3. Adding ab keeps it: not both a,b have degree 2
 (same neighbours x,y); if a has degree 2 its neighbours are x,y != b; so this is adding an edge to a 3-connected graph, perhaps after subdividing an
 edge not at b. Let T = corners with an edge outside S (after w's are deleted; ac, ad, bc, bd count). |T| <= 2 would mean |V(G)| <= |V(S)|+3: excluded.
 2-cut {u,v} of G': both outside int J: components correspond to those of G1-{u,v} (int J and int S are both connected to all
 remaining corners). u in int J, v not: J-{u,v} is connected, or u=x2, v=x8 isolates x1 (or symmetric). If x1 not in T, allowed (x2x8 is no edge);
 if x1 in T, it reaches x4 or x5 outside, or {x1,x8} would be a 2-cut of G1 with adjacent vertices. u,v in int J: {x2,x3}: J rest connected.
 {x2,x7}, {x2,x6}: two rests, each containing a full end pair or {x1,x8},{x4,x5} on different sides; joined outside, since |T| >= 3
 contains a full end pair, say a,b, and otherwise {a,b} would be an adjacent 2-cut or a cut vertex would exist. QED
 Computer check D: 3000 random (strip, outside) pairs, 0 failures.
 [Checked on random instances by the reviewer, not re-proved line by line: 2803 + 1971 valid int3 instances, 0 failures.]
(3) Fans. F a fan of length >= 3 of G'. Centre has degree >= 5, so is no interior vertex of a J. x2 in F: its rim neighbour in F that is interior to F
 is x3 or x7 (or x1..., with centre z=x1 the only possible centre); x3, x7 have degree 3 and are not adjacent to x1: impossible. So F contains no interior vertex of any J.
 So no interior vertex of F is a corner of a J (all its neighbours are in F). New edges join corners of a J, hence in F can only be the spokes of the two rim ends. Cutting F back to
 the next spokes gives a fan of G, with length >= |F|-2. So: no fans >= 3 in G => none >= 5 in G'. (All J at once; no accumulation.)
(4) Suppose |G'| >= p'. 4.5 gives a strip T of length >= M in G'.
 DEEP LEMMA. If an interior vertex of J lies in T with >= 6 rungs of T on both sides, J is embedded in T. Proof: a chord passes at most one rung, so all
 of J is in the interior of T and all edges of J are edges of T. Restrict the two lists P1,P2 to V(J): path edges of J are consecutive,
 x2,x3,x6,x7 have both list neighbours in J, chords cross <= 1 other, crossing ones have consecutive ends. All 362880 distributions enumerated (deep.py):
 only the 4 ladder positions. QED   (This replaces 5.5 and 5.6.)
 Cut T at about the 10th rung on each side. (Moving a cut, below, shifts it by <= 3 rungs; from rung 7 that would leave only >= 4 rungs, not the 6 the Deep Lemma needs, next to the moved cut.) Cut at a rung uv if uncrossed, else if f = u-v+ crosses it at the pair (u-,v) before the cell: no chord passes (it
 would cross uv, or f, as second one). If the cut runs through an embedded J, move it outward to the end pair of J. Now every J is embedded in T, or no interior vertex of J is in T,
 and then a common vertex is a corner of J, and of T (an interior vertex of T has all its neighbours in T): almost disjoint.
 Pairs a,b with a deleted w, interior to T, are end pairs of embedded J's. There are < n: in G the (lifted) P1, P2 are hubs and the w leaves of a K2,n. Cut T
 at these pairs (no J straddles them) and keep a segment with >= (M-20-n)/n >= m+12 rungs (M = 60n, m = 30, n >= 2).
 Lift: S_j for embedded J_j (swap fact), drop end edges not in G, take the 2-core. Dropped vertices lie on the dangling ends, carry no chord
 other than an end edge; each end loses <= 1 rung; embedded S_j have min degree 2 and survive. Result T'': strip of G of length >= m, almost disjoint
 from the other members of 𝒮. Replace the embedded S_j by T''. The union of vertex sets does not shrink; it grows if T embeds <= 1 of the J's
 (interior vertices of T are in no J_i that is not embedded; > 8+4 vertices); otherwise |𝒮| falls. Contradiction. So |G'| < p'.
(5) Interiors of the J are disjoint: |𝒮| <= p'/4. Q = V(G') minus those interiors, plus <= 2|𝒮| w's. QED
No induction, so no termination question.

# 2. The other lemmas
3.1 verified (given 1.2, quoted). 3.2 verified. 3.3 quoted. 3.4 verified.
4.1 verified. 4.2 verified with a repair of constants: in (iii), case (1) the crosses f_k,e_k lie in [k-1,k+1], take every other one. In case (3) the 2n
  nested intervals split by orientation AND by which end grows; use f3.3(4n). Leaf of a big cross: swap the two tracks, the skipped segment is adjacent to
  both. Case (2): intervals cannot omit a middle element. (iv), pigeonhole, (1),(2) verified. The strip may start with a cell.
4.3, 4.4, 4.5 verified (last step of 4.5: drop <= 1 edge at each end, cut at a rung or before a cell).
  The edges among the four end vertices of P', Q' beyond the strip go to the base.
5.2, 5.3 verified. 5.4, 5.5, 5.6 only read; no error found; NOT needed (Deep Lemma; fan version below). 5.7 error, repaired (1.4).
6.x not in question. 2.8 (no common neighbour) verified: after the choice of pq with P[x,p] shortest, a path from the x-side to the y-side avoiding {p,q}
  either jumps on P or on Q (then p or q is inside a long R), or is an edge p'q'; pp', qq' are path edges, else swap tracks. If {p,q'} != {a,b}, the same for {p,q'}: jump on P,
  jump on Q, an edge P[x,p)-Q(q',..] contradicts the choice, an edge Q[x,q')-P[p',y) gives R = q'' q' q. So p=a,q'=b, and symmetric p'=c,q=d; other bridges would
  attach to {a,c} or {b,d} only: adjacent 2-cut. So G = K3,3\e. Common neighbour: verified.
2.7 verified (the reference cycles run through z, z has no chord, chord xy crosses nothing).

## Assembly of 5.1 (repaired)
Wheels with subdivided rims and one subdivided spoke: base of <= 7 vertices + a fan. K2,3: base.
Contract maximal nontrivial fans to basic ones: G'. Minor, int3 (2-cut analysis; checked on random instances by the reviewer, not re-proved line by line: a 2-cut of G' containing x2 or x3 and z would give in G the 2-cut {z,s} with z,s adjacent, s an interior spoke vertex; cuts avoiding x2, x3 lift). No fans >= 3: each basic F' is maximal in G' (an extension lifts,
5.3); a maximal fan other than these is almost disjoint from them, hence a fan of G, contradiction. (G' a wheel => G a wheel.) [followed and repaired]
5.7R gives strips S_i. Shorten each:
 (f) If x2 or x3 of a basic fan F' is deep in S_i, F' is embedded in S_i: all five vertices are interior; x2's list neighbours are two of x1,x3,x0. {x1,x0}: x3 is on the other
  list with both list neighbours among {x4} (x0 is not there): no. {x0,x3}: x0 x2 x3 consecutive, x0x3 on one list not consecutive: no. So x1x2x3x4 on one path, x0 on the other.
 (g) [Unclear after review: only argued briefly, no counterexample found.] Cut near each end at a rung (or before a cell). A fan F' embedded in S_i but cut by it: then the cut (p,q) has x1 < p <= x4, q <= x0 ; move the cut to (x4,x0), or if a chord g=(x4+,x0-) crosses
  x0x4, to (x4+,x0). No chord passes: it would be a second one crossing x0x4 or g. No other fan is cut: a fan with centre x0 starts at x4 (then there is no g); one with rim at x0
  to the right has its centre >= x4 (x4 excluded if g, since x4x0+ crosses g); to the left it would cross x0x2 and x0x3.
 Then 2-core. Fans have min degree 2 and survive. Now each F' is embedded in S_i° or has no interior vertex in it, hence almost disjoint.
 (h) The removed parts are bounded: at one vertex z only boundedly many chords, because the 3rd to 3rd last neighbours have degree <= 3 (a second chord would cross two chords
  at z), and G' has no fan >= 3; degree-2 vertices are not adjacent. So two rungs occur within a bounded number of vertices. (Replaces "100".)
 Strip corners are interior vertices of the S_i: all distinct. Fans not embedded: remove the two noncentre ends and shorten to the next spokes;
  the new noncentre corners are interior rim vertices of the F: distinct, of degree 3, so no centres, and not in any S_i°.
  (If only two spokes are left, the piece is a triangle or a 4-cycle: put it in the base.) Their number is <= |Q'|/2. Embedded ones are expanded in the strip: the chords x0x2, x0x3 are uncrossed
  (a chord crossing one crosses two of x0x2,x0x3,x0x4 or x0x1...). Min degree >= 2 from the 2-core.
 The base Q is all vertices not interior to a piece (the cut-off strip ends may contain parts of fan pieces).
 So: strips share no corners; a shared corner is the centre of a fan and (centre of a fan or strip corner): the augmentation rule. Bounded base. QED

# 3. DingStructure
Implied by: section 2 as repaired in DING_AUDIT B (proper sums) + 5.1 as repaired here. Field by field:
 Piece: n>=3, TypeOne = P; ne/kind = his "common end / no common ends"; path_cycle+chord = "chords between the two paths of C\{ab,cd}"; removed/degree = F, min degree >= 2.
 Same as his, not stricter; chord counts (length) are not asked for, as in his.
 Augmentation: corner (<->), disjoint, adj, share = his definition; `share` lets two centres or a centre and a strip corner coincide, no more; that is his rule, and 5.1's construction obeys it.
 TwoSum: his 2-sum, edge xy iff in a summand. Satellites with the same joins are allowed.
 Built: his (P u A_m)^m with more (2-connected, >= 4 vertices), available from the proof (not from 1.5's statement). S=C3: typeOne has no >= 4 condition. K1, K2 excluded by TwoConn.
 K2,3 (n>3): J=0, 5 vertices. m = max(rounds, base bound), `step` pads the rounds. Rooting: radius <= n-1 rounds. n <= 3: dingStructure_of_large.
No mismatch found.
