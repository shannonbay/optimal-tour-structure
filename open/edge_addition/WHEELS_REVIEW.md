# Review of open/edge_addition/WHEELS.md (issue #37)

**Status:** review by one AI agent, asked to look for errors; not a referee's report. The reviewer's scripts are not in the repository.

Reviewer: independent AI agent, 2 Dec 2026. No Lean. Nothing in the repo was changed.
I read the paper and the relevant parts of UNIVERSAL.md, checked every proof by hand, and wrote my own scripts
(t1test.py, t1control.py, myexact.py, kcheck.py, thm2.py; not in the repository) before looking at `wheels/`.

## Verdict
No fatal errors found. All proofs hold up, though Theorem 1 needs a clarified statement and two small repairs
to its proof. Every table value I recomputed independently agrees exactly. Some wording is loose (fans, "chords
inside sectors"), and one constant could be improved.

## Theorem 1 (planar, k inner vertices): correct after a clarification
*Statement.* "The cyclic order r_1 … r_n in which they appear around the outer face" is ambiguous when the
outer facial walk repeats vertices (cut vertices, pendant trees, S not 2-connected). Fix: choose **one corner of
the outer face per vertex of R** and take R in the order of those corners along the facial walk. Equivalently,
take the rotation at a new vertex z placed in the outer face and joined once to each vertex of R. Any such
choice works. The proof only uses z, and z can always be drawn this way, because the outer face of a connected
plane graph is an open disc whose boundary is traced by the facial walk.

*Crossing lemma.* P is a concatenation of shortest paths, so it is a walk, not necessarily a path, and
"the closed curve z a P c z" need not be a Jordan curve. Fix: take an a–c path P0 inside P. If P0 contains b
or d, Q meets it at once. Otherwise z a P0 c z is a simple closed curve, the edges zb and zd leave z into
different sides (the rotation at z is a, b, c, d), and Q avoids z, so it meets P0 at a vertex because the
drawing including z is plane.

*Uncrossing.* Checked in detail. The operation is a 2-opt move on the tour edges uu′ and vv′. Both
reconnections cost no more, because d(u,u′) = d(u,x) + d(x,u′) and d(v,v′) = d(v,x) + d(x,v′). I checked
which reconnection is valid for both orientations of the two steps: forward/forward gives {ab, cd} and
forward/backward gives {ad, bc}, and the new chains are exactly as stated. Termination: T′ changes from
crossing diagonals ac, bd to ab, cd or ad, bc, so its Euclidean length in strictly convex position drops
strictly. There are finitely many T′, and a non-crossing Hamiltonian cycle on convex points is the boundary. ✓

*Count.* The pairs are the |R| consecutive R–R pairs, all k|R| inner–outer pairs and all C(k,2) inner–inner
pairs. C(k,2) ≤ k(k+1), so this is ≤ (k+1)N. The monotonicity under deleting edges is exact, not only a limit:
a weight larger than the total weight of the subgraph reproduces its metric. ✓

*Script check (t1test.py).* Random plane graphs (N = 5–9, edges deleted down to trees), with every face tried
as the outer face and k ≤ 3. R was ordered by a **random corner choice**, and 4 weighting types were used.
The best "R + chains" tour was compared with Held–Karp: 10,244 tests, 5,536 of them with a non-simple outer
face, and 0 failures. Control (t1control.py, R in a random order): 760 failures in 1,612 tests, so the test can
detect failures.

## Wheels: correct
- Upper bound: Theorem 1 with I = {h} gives 2n. ✓
- Spoke forcing: h has exactly one vertex at distance 1, because d(h, r_j) = min(10, 1 + rim distance) ≥ 2
  even for large n, so the bound n + 2 is attained and forces the step h r_i. ✓
- Rim forcing: the Hamiltonian cycles of W_n are exactly "rim − r_j r_{j+1} + two spokes", and n ≥ 4 is
  needed. ✓
- Held–Karp with each pair forbidden, for W9 and W12: the optimum rises by 2 in both the spoke and the rim
  case. Exact U(W4, W5, W6) = 8, 10, 12, every pair forced (myexact.py). ✓
- *"Outerplanar + one vertex" class.* Correct as an upper bound. But **fans are outerplanar**, so k = 0 and
  U = N (the table has F6 with U = 6), and listing them with the k = 1 graphs is misleading. "Wheels with chords
  inside sectors between consecutive spokes" only makes sense when some spokes are missing: in a full wheel
  each sector is a triangle. Reword as "partial wheels".
- Two-wheel remarks (k = b + 1, the bound (b+2)(2b+1)) and K₂,ₙ (k = n − 2) are correct. In fact the finer bound
  |R|(k+1) + C(k,2) ≈ n²/2 for K₂,ₙ matches U to the leading term, not just up to a factor 2.

## Theorem 2 (Ω(N·D)): correct; the constant can be improved
- Block lemma: correct. The d_S metric restricts to d_G, excursions contain no G-edges, and gluing gives
  equality exactly (d(z⁻, y⁺) = d(z⁻, z) + w(e) + d(y, y⁺)).
- The step "W_{G_j} segment = p v_j q, with no excursion" is correct. Tightness forces every segment to be a
  shortest path, the only path of length 2 is p v_j q, there are no bridges at positions 1…b−1 or at the hub,
  and v_j is not a tour vertex between p and q because p and q are consecutive in T|G_j.
- Counting: each pair serves ≤ 4 (i, i′); asymptotics ✓.
- thm2.py: M = 2, b = 3 and 4, random weights elsewhere. Forbidding the four pairs raises the Held–Karp
  optimum by exactly 1, and opt = Σ opt(parts) + 2Σ w(bridges) to 1e-6. ✓
- Remark: K_{2,D} blocks with bridges at a leaf give, by the same block lemma, about N·D/2 instead of N·D/16.

## Lemma 3 and exact U: correct
- Normal cone ⊆ R^E_+, so its interior is strictly positive ✓. Both directions ✓. Multiplicity ≤ 2 ✓.
- The family test is actually safer than claimed. If T is not realisable by m, then c_w(T) ≥ w·m + t, not
  just + t/2. Either its routing dominates a minimal candidate v ≠ m (margin ≥ t), or it dominates m strictly
  (adds ≥ min w ≥ t).
- My own method (myexact.py) uses vectorised {0,1,2}^E enumeration and a **primal** vertex test: m is a vertex
  iff m ∉ conv(other minimal) + R₊. It uses **integer** weights whose strict-optimality margins are verified
  exactly, sets F_m = {T : c_w(T) = w·m} in integers, and solves a MILP.

| S | vertices (paper / mine) | U (paper / mine) | forced |
|---|---|---|---|
| W4, W5, W6 | 99, 311, 976 / same | 8, 10, 12 / same | all |
| K2,3, K2,4, K2,5 | 18, 56, 160 / same | 8, 12, 18 / same | edges |
| K2,6 | 432 / 432 | 24 / 24 (MILP timed out at 24; lower bound by (a) + forced) | 12 |
| X3 | 56 / 56 | 12 / 12 | 8 |
| theta | 36 / 36 | 16 / 16 | 9 |
| two wheels b=3 | 961 / 961 | 14 / 14 | 6 |
| W5 + chord | 604 / 604 | 13 / 13 | 11 |
| spider 3×2 | 1 / 1 | 7 / 7, S² not good | 3 |

S² is good for theta, X3 and K2,4, and not for the spider. ✓ The minimal candidates include non-vertices
(K2,4: 57 minimal, 56 vertices); the paper is consistent with this.

## Spider: correct
The legs are contiguous, because the Euler circuit of the doubled tree traverses each leg c→x→ℓ→x→c. Each
leg has one leaf end, only the gap containing c can take two leaf ends, and the gaps without c that contain a
leaf end need distance ≥ 3. This gives ⌈(t−2)/2⌉ such pairs, or t − 2 within the cube. ✓

## K₂,ₙ conjecture: correct as stated (exact for n ≤ 6), and the lower bound holds for all n
The explicit set "edges + leaf pairs − a maximum matching" is good for n = 4, 5, 6. Removing any further
leaf pair or any edge breaks it (kcheck.py). **Improvement:** every edge u–a is forced for all n. Take
w(v–x) = ε for leaves x ≠ a, w(u–x) = 1 for all leaves including a, and w(v–a) heavy. The places are then
u, a and V = {v, other leaves}. A tour with a between two V-vertices costs ≥ 6, and with a next to u it costs
4 + O(ε). (Held–Karp check for n = 6, 7, 8: 4.01 → 6.01.) With UNIVERSAL (a), this gives
U(K₂,ₙ) ≥ 2n + C(n,2) − ⌊n/2⌋ for all n. The conjecture therefore reduces to showing that the explicit set is
good.

## Author's scripts
- `exactu.py` implements Lemma 3 as described. It uses a constraint-generation dual LP with a float threshold
  t ≤ 1e-7 for "not a vertex", which is not exact in principle, but its counts agree with my exact primal test
  on every graph I ran.
- `wheel.py` tests only k = 1 with the rim as a simple Hamiltonian cycle (wheels, partial wheels with chords
  in sectors, edge deletions), plus the control. It does not test k ≥ 2 or non-simple outer faces, the cases
  where the statement is ambiguous; my t1test.py covers those.
- Both scripts test what the paper says they test.

## Minor
- The summary's "Lemma 3 (exact characterization …)" is fine. "Exact up to floating-point LP tolerances" is
  honest. Integer verification, as in mine, would remove that caveat.
