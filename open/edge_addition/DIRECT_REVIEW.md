# Referee notes on open/edge_addition/DIRECT.md

**Status:** Review by one AI agent, asked to look for errors; not a referee's report.

Reviewer: independent agent. I read the proof line by line before looking at the author's scripts. I did no Lean work and changed nothing in the repo.

## Verdict
I found no fatal error. Every step checks out on paper, after the local repairs below. Two counting constants in III.3 are wrong (6 and 8), but bounded constants replace them. Several steps the text leaves implicit need a sentence or two each; I supply them below. I rate the theorem as **proved modulo write-up**, with medium-high confidence. I checked II(b) hardest and found no gap there, but it is the longest chain, so a second reader would still help.

## 0. Events and the Core Lemma: correct
- The glued-row lemma holds: Z sets avoid the terminals, and the Q_i meet only in terminals. For X-events, merge A2^i with the Q_{i+1}-set through the shared terminal (or through the linkage paths). Columns have no internal edges, which matches X_m.
- Core Lemma: all three cases are correct. In the X case, a ≠ x because p ∈ Q1[<x], and y ≠ b′ because q ∈ Q2[>y], so the four terminals are distinct.
- Note: an event defined by connected sets is equivalent to the path version. Move the parts of H_i − P_i next to Z into Z. My brute force uses this.

## I. 2-connected → 3-connected: correct
- I.1 holds, and the torsos are minors.
- On T′: the split-adhesion argument is right. Non-T′ children are monochromatic in the colour of u and v, so they cost 0. Every child at a split adhesion is in T′, which is what makes (2) exact. The restriction of a bond to a T′ torso is a bond: an A-path cannot pass a split adhesion.
- Leaves: the Z's are disjoint. A vertex in two leaf sides would lie in the adhesion. Removing the A∩Z keeps A connected. Correct.
- Degree-2 chains: Lemma E and the same-pair case each give an event. Triangles with different pairs are kind (2).
- The constant H is loose but finite.

## Lemma E: correct
In the disjoint case, Left ≠ ∅ because xy ≠ e. The first Left→Right edge of the Q−{x,y} path is neither e nor f. In the shared case, az ∉ {e, f}, and Q−a is connected.

## II. 3-connected without K_{2,t} ⇒ bounded path-width: correct as far as I can see
- **Lemma K, K1:** correct. Rerouting through edge-disjoint spans is consistent.
- **Lemma K, K2:** the exit step is correct. The edge leaving Y goes to P∖I, because open I has no feet and members of 𝓜 are not adjacent to W.
  - At termination, the foot strictly between u and w can be the end y of I. That is still fine.
  - B∈𝓜 case: the Z_g = [left foot, u_g] are disjoint. End gaps add 2.
  - Chord case: classes come from interval perfection, and (∗) applies to each class.
  - A chord can serve two gaps (one at each end), which affects only the constant.
- **Case (a):** correct.
  - The leaf legs are Z's for hubs σ and the non-leaf part.
  - A tree with fewer than t leaves is covered by fewer than t paths.
  - D_i ⊂ S−P lies in 𝓜 for W ∋ σ, and every a_i is a foot.
  - Alternate indices put a foot strictly between, so the D_i lie in distinct gaps (or have feet in their spans, at most (t−1)² of them).
- **Case (b):**
  - Insulation is correct. The N's in U are components of S−σ_{≤b}, distinct from W. The middle third makes the end vertices interior. The ring property follows: rings k−1, k, k+1.
  - Left–right bridges: "a bridge … for many k" should read "bridges". A left ring holding an attachment of a bridge over b_0 contains a foot for P=σ_{≤b_0}, and the converse also holds. Correct.
  - Covering: I checked the level arithmetic. With v and v′ two rings inside the zone, a bridge with an attachment in (v′, v) and one beyond v has all its attachments within levels level(v)±2. Those are zone levels, so a left attachment is excluded, and so is U_r. Correct.
  - Chain: the greedy choice must range only over bridges with all attachments in the right zone. The text leaves this implicit. With that restriction, r_{j−1} ≤ l_{j+1} < r_j ≤ l_{j+2} holds and the rails are disjoint.
  - End: D_i ⊂ N_i has attachments within about 3 rings of N_i, and rung ends on R1 are feet. Correct.
- **Citation:** checked, correct. BRST (JCTB 52 (1991) 274–283): with no F minor (F a forest), pw ≤ |V(F)|−2, and this is sharp. Diestel, CPC 1995, is a short proof; Seymour (arXiv 2309.05100) gives a shorter one. The proof uses it correctly: F has 6n vertices and is a subcubic tree, so an F minor gives a topological F.
- Sanity check: the statement agrees with Ding. 3-connected type-I graphs are bounded, and fans and strips have bounded path-width.

## III. Bounded path-width ⇒ bounded k: correct after small fixes
1. **λ monotone on subintervals:** needed for "(then = q)". It holds: take the segments of the disjoint paths between their last hit of S_{i′} and their first hit of S_{j′}.
2. **Missing step:** "subsets of W_j have orders ≤ κ′" needs every good partition of W_j (boundary c_j ∪ c_{j+1}) to extend to a good partition of β_j ∪ β_{j+1}.
   - Fix: colour the Menger paths S_{i_{j−1}} → c_j (they lie in Left_j) and c_{j+1} → S_{i_{j+1}} (in Right_{j+1}) like their endpoint in the cut.
   - Then colour all other vertices by BFS from coloured neighbours. Any component without a coloured vertex contains a boundary vertex, because G is connected.
   - This creates no new components that miss the boundary.
3. Each c_j lies within the rails, so off-rail components attach only to rail vertices. Left_j and Right_j are separated by c_j. Correct.
4. "An edge between two rails, not both trivial, gives a symbol in the run" is false at the two ends of a run: both rails can be stationary up to c_last. This is harmless, since the edge then sits at an end vertex of K, which is allowed.
5. "A moving rail has ≤ 1 H-neighbour": correct. The Z_g are disjoint because b moves in X_{2g+1}, and path interiors are off the cuts.
6. **Order for a pair K:** all a-parts must come first, in block order, and then all b-parts. Interleaving them per block would alternate in every clean block. The wording "for every K and every rail a of K" allows the correct reading. State it explicitly.
7. **Single K:**
   - **"≤ 6 colour runs" is wrong; the bound is ≤ 7.** B A B A B A B is possible, with both exceptional components in the two interior B-runs.
   - The A-run, B-run and hub arguments (hub z, plus the rail with B∩K substituted in the special blocks) are correct.
8. **Pair K:**
   - The AA/BB-run bounds are correct.
   - **"All but ≤ 8 mixed blocks" is not justified.** A split block, where A∩K has two components each holding one corner, gives an exceptional component only together with the next split block in the same mixed run, or with the run's end where the next cut is BB. So the bound is about (#mixed runs) + 2 per colour, roughly 14 or more. It is still a constant.
   - Lemma F: hypotheses met, M_a and M_b occur in every block (so a≠a′), and the events lie in a row of blocks along rails a, b. Correct.
9. **Lemma F:** correct. All cases check: swap → Core or Z; straight, with something of P_a in B → vertex u ∈ P_a∩B → Z for (Q1, P_b), or Core.

## Scripts (mine)
The reviewer's scripts named here are not in the repository.
- `ev.py`: independent brute-force events using connected sets.
  - Core Lemma: 124 random instances meeting the hypotheses, all with events.
  - Lemma F: 161 + 1,021 event-free two-path graphs (`evF2.py`; 705 with attached components). Every split partition is clean. Each has exactly one split partition, as Lemma F predicts.
  - Lemma E: 45 random dense cases on 8 vertices, plus 105 random cubic 3-connected graphs on 6, 8 and 10 vertices (`evE2.py`). All have events.
- No counterexample found.

## Author's scripts (direct/)
- **events.py:** testE is exhaustive and fine. testF checks only part of Lemma F's conclusion: it flags a partition only if P_a meets B, P_b meets A, or the linkage is swapped. It never tests components (both-attached ones, or ones of the wrong colour), so "tested" overstates it. My test covers the full conclusion.
- **steps.py:**
  - testK checks only that an exit bridge exists with a foot between, in one random configuration family. It does not test the K1/K2 bounds.
  - testI checks part I on random 2-sums, which is reasonable.
- **rails.py:** checks the III.1 skeleton (cuts, Left/Right separation, rails hitting each cut once) and that restricting good partitions is monotone. It does not test III.2 or III.3 (symbols, blocks, counting), nor the W_j extension claim. DIRECT.md itself admits that the III.3 counting is untested.
