# Referee report: open/edge_addition/POOLS2.md (issue #37)

**Status:** review by one AI agent, asked to look for errors; not a referee's report. The reviewer's scripts are not in the repository.

Independent AI review, paper only (no Lean read beyond the definitions of `Built`, `TwoSum`,
`Augmentation`, `Piece`, `TypeOne`). Repo unchanged. Scripts in this folder:
`common.py`, `blockprime.py`, `lemmaR.py`, `zfix.py`, `typeone.py`, `stripcheck.py`.

## Summary
| Result | Verdict |
|---|---|
| Block Lemma' | correct |
| Theorem G' (factor 2(k_B+4), t and m only) | correct |
| Lemma R | correct as stated (2-sums along an edge e_i) |
| Theorem R | correct after a fix: Ding's 2-sums glue at degree-2 vertices z, z', not at edges; stated constants change |
| Lemma K4 (3-connected type-I = K4; 2-separations) | correct |
| Augmentations [S] | unclear as written; I see a short completion (below) |
| Correction to POOLS.md coverage; strip is type-I | correct (type-I checked by script) |
| Bond lower bound for pools; "< t components" | correct |
| Failed approaches 1-3 | heuristics about specific constructions; 1 is plausible, 2 and 3 underspecified |

No counterexample to any stated result.

## Block Lemma'
Checked line by line.
- Spanning tree: W_B - v_B has deg_{W_B}(v_B) components, each containing exactly one z_i; the z-chain
  joins them into a spanning tree of B - v_B; z_i z_{i+1} are in the pool, since z_i are in N_{P_B}(v_B).
  The cut-vertex chains attach each child part to v_B through p_B. So W is a spanning tree inside P for every T.
- Load on a T-edge f of block B: W_B - v_B gives <= k (T-paths of pairs inside B stay in B, T cap B is a spanning
  tree of B). For the z-chain, the vertices below f in T cap B rooted at v_B form a preorder interval, so the chain
  crosses f at most twice. The <= 2 chain pairs at p_B load only path(p_B, v_B) in B. Chain pairs at other cut
  vertices of B, and all pairs of other blocks, have T-paths outside B. Total <= k + 4.
- Degree: a vertex is in B - v_B only for its top block, so it has <= Delta pairs of P_B, <= Delta - 1 in the clique
  on N_{P_B}(v_B), <= 2 as a proxy and 1 as a cut vertex: <= 2Delta + 2.
- Test (`blockprime.py`, 400 random block graphs, 6 trees each): unlike the author's `block2.py` (which takes
  W_B = T cap B, k = 1, so the z's are T-neighbours), each W_B is a *random* spanning tree of a random pool
  P_B ⊇ E(B), and the bound is checked against the measured k_B per block. Max excess over k_B was 3 (bound 4),
  deg(P)/Delta <= 2.0.

## Theorem G'
Pool Lemma gives c <= 2k with k = k_B + 4, and k_B (POOLS.md + review: t+2m-2+(t-1)m(m-1) for |H| >= 2, t+1 for
|H| = 1, 1 for H empty) has no D. The factor therefore depends on t and m only; the pair count depends on D
through Delta. This answers the earlier review's question: D is not needed in the factor.
(The hypothesis "at most m vertices of degree > D per block" still mentions D, which is fine.)

## Lemma R
Checked line by line.
- Closed/open: a T-path from x_i to y_i has all inner vertices in I_i or none, and two children on the same pair
  cannot both be closed. T_0 and T_i are spanning trees of G_0 and G_i (open regions are two pendant trees at x_i
  and y_i; each component of T[I_i + x_i + y_i] contains x_i or y_i).
- (a) W_0 T-paths equal T_0-paths with closed e_j expanded: <= k_0. A pair inside I_j reaches g in G_0 only if
  its T_j-path uses e_j with j open and g on pi_j, i.e. j in J: <= k_1, and the z-chain <= 2 (the y-side tree is
  a preorder interval from x_j). Anchor chains: proxies of children not in J lie on their anchor's side: <= 2|J|.
- (b) as claimed; the extra k_0 + J(k_1+4) arises only on pi_i of a closed child.
- (c) |J| <= t-1: for j in J, g is outside region j, so the x-side and y-side pendant trees lie in A and B; removing
  them keeps A and B T-connected. A component of G_j - {x_j, y_j} (= S[I_j]) is adjacent to both x_j and y_j
  (2-connectivity, >= 3 vertices). Repetitions (several children on the same x, y) are fine: their interiors give
  distinct middles. Correct.
- Degree: correct.
- Test (`lemmaR.py`, 250 instances x 8 trees): random G_0, up to 12 children, many on one hub pair, random
  deletion of virtual edges, *random* W_0 and W_i in random pools (author's `round.py` uses W_0 = T_0, W_i = T_i,
  k = 1). All per-edge inequalities held with measured J, k_0, k_1, and A', B' were connected whenever J was
  nonempty. Max load 26, max J 11 (these test graphs are not K2,t-free, so J is not bounded here).

### Does "disjoint interiors" match Ding's rounds?
Yes for the interiors: `TwoSum.apart` says P_i and P_j share only x_i, y_i, and `z_inj` gives a distinct z per
child, while several z's may share the same {x, y}. That is Lemma R's "repetitions allowed".
**But the gluing is not along an edge.** In `TwoSum`, G0 has a degree-2 vertex z_i with neighbours x_i, y_i, and P_i a
degree-2 vertex z'_i; both are deleted in the sum. Lemma R needs a pool of G_0 = G0 with every z_i suppressed to
an edge e_i, and pools of G_i = P_i with z'_i suppressed. The induction gives pools of G0 and P_i, *with* the
z's. POOLS2 does not address this.
- Satellites: easy. Rename z' -> x' in the pool of P_i. Lift a spanning tree T_i of G_i (x'-z'-y' if e_i is in T_i,
  else z' pendant at x'). The congestion stays <= k, and x' gains <= Delta pairs (those are dropped by Lemma R anyway).
- Central graph: renaming z_i -> x_i can give unbounded degree (a hub carrying many children). Fix: rename
  z_i -> p_i (the proxy in I_i). Then anchor chains are unnecessary. The extra load is <= deg_{W_0}(z_i) <= Delta_0 on
  region i, and <= Delta_0 per open child j in J on pi_j (when p_j is on the y-side). So the bounds become
  G_0: k_0 + J(k_1 + 2 + Delta_0); region: k_1 + 2 + Delta_0 (+ the G_0 bound on pi_i if closed).
  `zfix.py` tests exactly this (G0 with z vertices, random pools with pairs at the z's, 200 instances x 8 trees):
  all bounds held.
- Consequence: Theorem R holds qualitatively, but the stated k <= k_p + m t (k_p+4) + 4 is not proved. Congestion now
  also depends on Delta_p (Delta_0 grows by about 3Delta_p per round), and the degree bound changes too. Still constant
  for fixed t, since m = m(t).
Other points of Theorem R are fine: the central graph and the satellites are minors of S, and the J bound applies to
each round's graph. Block Lemma' handles non-2-connected S.

## Lemma K4
The proof is right: a chord that crosses nothing is a 2-cut. For a crossing pair ab, cd with a~c, b~d, any chord
from (c,b) to outside [c,b] would make ab or cd cross a second chord. A 2-separation must split C into two arcs
(u, v are not C-adjacent). Crossing and C-adjacency restrict to a side, and a chord uv cannot cross anything (the
crossing chord would join the two sides). `typeone.py` checks this exhaustively for all type-I graphs with n <= 7
(615 graphs) and 1,500 random ones with n = 8..11: every 3-connected one is K4, and every 2-separation splits C
into the two arcs with both sides + uv type-I.
Remark: the sentence "the open case is K2,t-free graphs whose 3-connected torsos have <= 4 vertices" is a
weakening. Given Ding and the augmentation step, what remains is type-I graphs. Augmentations themselves (an
arbitrary base on Q) are not in that torso class.

## Augmentations [S]: what is missing
Verified: pieces <= |Q|/2 <= M. By `share`, non-centre corners are pairwise distinct, and each piece has >= 2 of
them. Missing, in order:
1. A multi-terminal version of the tree splitting. T restricted to a piece is a forest whose components each contain
   a corner (<= 4). It must be completed by <= 3 virtual corner pairs to a spanning tree of piece + K(corners).
2. Pools for piece + virtual corner edges. The hypothesis gives pools of pieces only. A short lemma suffices (my
   proof, not in the paper): if P is a pool of G with congestion k, it is a pool of G + e with congestion <= 2k.
   Replace e in T' by a G-edge h across; pairs crossing that cut number <= k. Iterate <= 3 times.
3. The shape vs the type-I graph. The removed edges ab, cd are corner pairs, so piece + K(corners) contains the type-I
   graph, and pools pass to connected spanning subgraphs. So (2) covers it.
4. Accounting. Since there are <= M pieces and |Q| <= M, no K2,t count is needed. Load <= k' + 3Mk' + M with all pairs on Q.
I believe it closes this way; as written it is a sketch, correctly marked [S]. Fans: vertex + path, degree <= 3
off the centre, so Theorem G' with m = 1, D = 3.

## Coverage correction and strip
`stripcheck.py`: `strip.py`'s zigzag strip is type-I for U = 2, 4, 8 under the order p_0..p_{n-1}, q_{n-1}..q_0.
I did not check the K2,5-freeness (it is cited from Ding Lemma 6.1) or the X_U minor. The experiment is consistency
evidence only, as stated.

## Bond lower bound and failed approaches
- Bond bound: take T = trees of A and B plus one bond edge f. Any spanning W ⊆ P has >= c_A + c_B - 1 edges across,
  each using f. Correct. "A - x has < t components": each component is adjacent to x (A is connected) and to B
  (otherwise x is a cut vertex), which gives K2,c. Correct. It is not an obstacle, only a limit of the method.
- 1: the X_m example is a plausible failure of *iterating this construction*, not an impossibility. The remark
  that nested children lack disjoint interiors is the right diagnosis.
- 2, 3: underspecified ("prism-with-hubs" is not defined here). Heuristic.
- §5 "linear neighbourhoods" for type-I graphs (<= 3 intervals): not checked.

## Author's scripts
- `block2.py`: P_B = E(B), W_B = T cap B only (k = 1). It tests the construction, but not the z-chain with an
  arbitrary W_B, which is where the preorder argument matters. Delta is taken as max degree of S (looser).
- `round.py`: W_0 = T_0, W_i = T_i (k = 1). It tests the per-edge inequalities with a coarser child bound. It does
  not test arbitrary pools, and it does not model Ding's z-vertex gluing.
- `strip.py`: tests the Theorem G construction on one family, with hill-climbing. Fine as evidence.
