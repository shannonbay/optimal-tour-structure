# Referee notes on DING_57.md (5.7R, assembly of 5.1, error C)

**Status:** Review by one AI agent, asked to look for errors; not a referee's report.

Independent review, written before reading the other agent's scripts (the other agent's working files were not opened).
The reviewer's scripts are not in the repository: deep_enum.py, step2.py / step2w.py, fancon.py, errC.py, common.py (int3 checker = Ding's definition:
unsubdivide degree-2 vertices, require nonadjacent degree-2 vertices, nonadjacent neighbours, simple 3-connected result).

## 5.7R

(0) Extremal choice / trivial case. Correct. If |V(G)| <= |V(S)|+3, Q = corners + <= 3 vertices, one strip.
Lexicographic choice (max |union|, then min |family|) is well defined (finite). Empty family allowed.

(1) w in no other strip: correct. a,b in S cap S_i are corners of both (almost disjoint); w interior of S_i would
need degree 3 (if a,b same end pair) or a path of length 2 between ends (other pairs); w a corner of S_i: its S_i path
neighbour is interior of S_i, but both neighbours a,b are corners. Minor claim: correct. J is obtained by contracting
P1, P2 segments and deleting the other chords; missing ab comes from the cell (contract b with its path neighbour y,
then ay gives ab) or from w. All operations are inside interiors of strips or at w, so they commute across strips.
Small point: the convention "if ab in G take it into S" may put ab into two strips that share the end pair;
harmless (edge sets in Lean `adj` are a union).

(2) G' int3. Not re-proved line by line; the reduction to G1 = G/aw + ab + cd is right (unsubdividing w keeps int3;
adding ab to a subdivided 3-connected graph keeps int3 because a,b cannot both be degree 2 with the same neighbours
x,y, and a degree-2 corner subdivides xy with b not in {x,y}). |T| >= 3 is invariant under the other replacements.
Random test (step2.py, step2w.py): strips of length >= 3 (scaled down), random cells, missing end edges, 1-3 strips
sharing an end pair, w vertices, corner-corner edges, random outside: 2803 + 1971 (w-biased; 417 with w deleted) valid int3 instances, 0
failures. Verdict: correct (checked, argument plausible).

(3) Fans grow by <= 2. Correct; I re-derived it: an interior vertex of J cannot be centre (degree 3), interior rim
vertex (its centre would be x1 and x3/x7 would need a spoke to x1) or a rim end (same). Hence interior vertices of F
are not in any J, their G- and G'-edges coincide (they are not corners, so not next to a w or an interior of S),
the only possible new edges are the two end spokes, and cutting to the next spokes gives a fan of G of length L-2.

(4) Deep Lemma. Reduction correct: J is within J-distance 3 of an interior vertex, a T-edge passes <= 1 rung, so
with >= 6 rungs each side J lies in int T and E(J) subset E(T). Finite part re-done independently (deep_enum.py):
all 9*8! = 362880 side/order distributions, adjacency flags free only for corner-corner pairs (extra G' edges
allowed), constraints: same-side J edges consecutive and T-adjacent, interior vertices have two T-path neighbours
which are J-neighbours, every chord crosses <= 1 other, crossing chords have T-adjacent ends. Exactly the 4 ladder
placements survive. Correct.
Cutting: correct; x1x8 of an embedded J is an uncrossed rung (a crossing chord would use x2 or x7). Moving the cut
to the end pair of a straddling J moves it <= 3 rungs, so a constant margin is needed (cut at rung 7 leaves >= 4,
not 6, for vertices next to the moved cut; a J on the far side of the moved cut has no interior vertex in the kept
segment, so this is harmless). Constants should be stated as "cut at rung 10" to be clean.
< n w-pairs: correct (lifted P1,P2 are disjoint connected hubs; distinct w's, one per pair by int3).
Segment length: <= n pieces, (M-20-n)/n >= m+12 for M = 60n, m = 30. OK.
Lift + 2-core: correct. Pruning cascades only through chordless path vertices; S_j has min degree 2 so survives;
an interior rung x1x8 missing in G is just a deleted chord (type-I is closed under deleting chords). Lifted T''
has its interior edges in T'' (interior corners of embedded S_j have no w, no non-embedded strip).
Almost disjoint from the remaining family: correct (an interior vertex of T'' that is a corner of a non-embedded
S_i would put an interior vertex of J_i in the deep segment). Also almost disjoint from J's embedded in T outside the
segment. Union does not shrink (2-core contains every min-degree-2 subgraph, so V(S_j) subset V(T'')); strictly grows
with <= 1 embedded (>= 8 rungs of the segment outside one J are new interior vertices); else |family| drops.
Length of T'' >= m: each J's 4 rungs are replaced by >= m rungs of S_j; boundary losses bounded. Correct.

(5) Counting: correct (disjoint 4-vertex interiors, |G'| < p').

## Assembly of 5.1
Fan contraction int3 ("believed"): proof sketch: a 2-cut of G' containing x2 (or x3) and z would, in G, give the
2-cut {z, s} with adjacent z s for an interior spoke vertex s, forbidden; cuts avoiding x2,x3 lift. Random test
fancon.py: 1163 valid instances (1-3 fans, shared centres, shared rim ends, arbitrary nontrivial fans, not only maximal ones), 0 failures. Not-fan-of-length->=3: the argument in DING_57 is right given 5.3 in G'.
(f) correct (re-derived). (g) plausible, terse; the rule "move the cut to (x4,x0) / (x4+,x0)" is checked only in
prose; no counterexample found. (h) correct in substance (at most ~6 chords per vertex since q3..q_{k-2} form a fan
of G'; degree-2 vertices nonadjacent). Corner rule and Lean `Augmentation`: matches (`share`, `corner`, `disjoint`,
`adj`); Q must be defined as all vertices not interior to a piece (the cut-off strip ends may contain parts of fan
pieces).

## Error C
Confirmed by errC.py: K5 outside, S0 maximal (cells at both ends, each corner has outside neighbours not adjacent
to its partner, so no corner can become interior of a larger strip), S1 hung on (a,b) with plain paths a-u0, b-v0.
G and G' int3; S1 is a strip of G' only with ab; in G, a and b have degree 1 in S1, ab not in G.

## Dependencies left for DingStructure
Quoted, not checked by anyone: Ding 1.2 (used in 3.1) and 3.3 (Ramsey for 0-1 matrices).
Checked only by the other agent (not by me): 3.1, 3.2, 3.4, 4.1-4.5 (with its constant repair of 4.2), 5.2, 5.3,
2.x and DING_AUDIT B; 4.5 must deliver a strip whose interior vertices have all their edges in it (its (1)).
Checked here: 5.7R, the fan-contraction step, (f), (h), error C; (g) plausible only.
Not needed: 5.4-5.6.

## Verdict
No error found in 5.7R; one constant to tidy (cut depth vs the Deep Lemma's 6 rungs). Assembly correct in
substance; (g) and the int3 of the fan contraction rest on short arguments plus random tests, not full proofs.
DingStructure is justified conditional on the dependencies above.
