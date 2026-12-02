# Pools for type-I graphs: congestion 2 with degree 4 (Theorem TI)

**Status:** working notes by one AI agent for issue #37, reviewed once by another AI agent (`POOLS3_REVIEW.md`). Continues `POOLS.md` and `POOLS2.md`. Marks: [P] proved on paper here, [T] tested. Scripts in `pools/typeone/`. 

**After review.** Theorem TI and the corollary U_2(S) ≤ 2N are **correct**; no counterexample. The reviewer enumerated every type-I graph with n ≤ 9 from the Lean definition (16,651 graphs): Lemma H on all 35,580 sets of quads, Lemmas U and B on all 694,153 bonds, and Theorem TI on every spanning tree for n ≤ 7 (about 557,000 graph–tree pairs in all). Fixes: Lemma L's proof must also rule out a second quad's chord crossing exactly one of ab, cd (by "once" it would be cd itself); Lemma B's hypothesis "B ∩ A = ∅" must read "A = V∖B" (Theorem TI does not use Lemma B); Lemma H's induction should be stated for an abstract cycle with quads having distinct sides, the cyclic order a, c, …, b, d and laminarity. In fact u(A) = r − 1 exactly for every bond. The "Quartet/twist idea" paragraph is superseded by Lemma Q. **Not reviewed:** the "Consequences" paragraph, which uses Theorem R (with the gap in `POOLS2_REVIEW.md`), the augmentation sketch and Ding's structure theorem.

Formulation used (POOLS.md §3, POOLS2 §3/§5): a *pool* P for S = set of pairs; for every spanning tree T of S
there is a spanning tree W ⊆ P with T-congestion ≤ k (each T-edge lies on the T-paths of ≤ k W-pairs).
Want: every type-I S has a pool with max degree ≤ Δ, congestion ≤ k, absolute constants (type-I graphs have
no K_{2,5} minor by Ding Lemma 6.1, so t plays no role inside type-I).
Note: degree-unbounded pools are trivial (P = E(S), W = T, k = 1) -- the content is the degree bound.

## Observations
- [P] O1. Each vertex x is an end of at most 2 *crossed* chords: a chord xy is crossed only by a chord with
  one end at x±1 (quad condition); if (x+1)z crossed xy and (x+1)z' crossed xy' with y<y' (order from x),
  then (x+1)z' has y and y' in its arc, crosses both, contradicting "once". Same for x−1, and a chord
  crosses at most one. So X := crossed chords has max degree ≤ 2, and P0 := C ∪ X has max degree ≤ 4.
- Candidate pool P0 = C ∪ X (no extra pairs at all). Test first.

## Tests so far
- t1_P0.py (random dissections n=8..14, 708 instances, T hill-climbed 40 swaps, exact MILP best W ⊆ P0): worst 2.
- t2_strip.py (ladder strips with crossed quads, fans (hubs) on both rails, ears; n up to ~40; 109 inst.): worst 2.
- t3_bonds.py: for 150 small type-I graphs, every bond (A,B) of S has P0[A] connected.

## Lemma B [P]. If S[B] is connected and nonempty, B ∩ A = ∅, then comp(P0[A]) = comp(S[A]) (P0 = C ∪ X).
Proof: an uncrossed chord uv with u,v ∈ A is a 2-separation; B is connected in S − {u,v}, so lies in one side;
the other open arc (nonempty: uv is a chord) lies in A, and with u, v is a C-path in P0[A]. ∎
Consequence: every bond of S is a bond of P0. So the bond lower bound (POOLS2 §6.4) gives only k ≥ 1.
Failed: "all T-cuts are P-bonds ⇒ low-congestion W" is FALSE for general P (random 4-regular P with an order
in which prefixes and suffixes are connected; T = path in that order; any W has average edge length ≤ k in the
order). So the type-I geometry must be used beyond Lemma B.

## Quartet/twist idea
Crossed quad Q: C-edges ac, bd, crossed chords ab, cd (4-cycle a-c-d-b-a in P0). Each C-edge is a side of ≤ 1 quad.
Twist = replace {ac,bd} by {ab,cd} (2-opt; keeps a Ham. cycle when alone). T induces a quartet split on {a,b,c,d}.
Twisting Q when T-quartet is ab|cd never increases the crossing of any T-cut (checked by cases: cuts splitting
ab|cd lose 2; single-vertex splits: equal; ac|bd impossible in the same tree).

## MAIN RESULT (found 2 Dec): Theorem TI [P, T]
For every type-I S (reference cycle C, X = crossed chords, P0 = C ∪ X, max deg ≤ 4, |P0| ≤ 2N) and every
spanning tree T of S, the Hamiltonian cycle F_T ⊆ P0 (C twisted at every crossed quad whose T-quartet is
ab|cd) crosses every fundamental cut of T exactly twice. Hence P0 is a pool with congestion ≤ 2
(W = F_T minus an edge), and directly Ψ(P0) ≤ 2, so c(P0) ≤ 2 by Theorem A: ≤ 2N pairs, factor 2, no cube.
No K_{2,t} hypothesis, no Ding.

Lemma U [P] (bond crossing). Bond (A,B) of S, C crosses it 2r times (r runs each). u(A) := #quads split
ab|cd (A-chord crossing a B-chord). Then u(A) ≥ r − 1.
 Proof: B-runs are joined by C-edges inside, so the graph (B-runs, inter-run B-chords) is connected: ≥ r−1
 inter-run B-chords. Such a chord xy has an A-vertex in both open arcs x..y (runs alternate); an S[A]-path
 between them must use an A-chord with ends on both sides of xy (C-edges can't jump over x, y ∈ B), which
 crosses xy. Crossing pairs are quads, the split is A-chord|B-chord = ab|cd. Each chord crosses ≤ 1 chord,
 so the map B-chord -> quad is injective. ∎
Lemma Q [P] (twist count). Twisting Q changes crossing of a T-cut f by (diag crossings − side crossings) =
 −2 if f splits ab|cd, 0 if f splits 1|3 or trivially; ac|bd and ad|bc splits are impossible when the
 T-quartet is ab|cd. Used quads of A_f are twisted (f separating {a,b} from {c,d} forces quartet ab|cd).
 So |F_T ∩ δA_f| = |C ∩ δA_f| − 2u(A_f) ≤ 2r − 2(r−1) = 2.
Lemma L [P] (laminarity). Distinct quads Q1=(a,c,b,d), Q2 have distinct sides (each C-edge is a side of ≤ 1
 quad, by O1), and both sides of Q2 lie in the same component of C − ac − bd.
 Proof: if a2c2 ⊆ path c..b and b2d2 ⊆ path d..a, then a2b2 crosses ab unless a2=b or b2=a, and crosses cd
 unless a2=c or b2=d (else a chord crosses two). a2=b forces b2=d, so a2b2=bd is a C-edge; b2=a forces
 a2=c, a2b2 = ca a C-edge. Contradiction. ∎
Lemma H [P] (single cycle). Twisting ANY set of quads of C gives a Hamiltonian cycle.
 Proof: induction. Choose twisted Q1 and an arc E_I (C-path c..b) with fewest edges; by Lemma L no other
 twisted quad has a side in E_I (else its inner arc is shorter). F contains a,b,(E_I reversed),c,d
 consecutively. Replace that path by an edge ad: get C' (cycle) with the other quads (same orientation),
 F' = twist of C'; by induction F' is one cycle, so F is. ∎
Checks: t5_cycles.py (1500 (S,T) pairs, n ≤ ~60, strips with hubs and ears): F_T always one cycle, max
crossing 2. t1/t2 (exact MILP best W ⊆ P0, hill-climbed T): worst congestion 2 (consistent; 2 is attained
by fans: hub-star T).

More checks [T]:
- t6_check.py (a): 2000 random twist SUBSETS (strips with ears, up to 26 quads): always one Ham. cycle (Lemma H).
- t6_check.py (b): 120 small type-I S (n=5..9), tree weighting + 30-step hill-climb on weights, exact Held–Karp:
  max (best tour using only P0 pairs, metric closure) / opt = 1.14 ≤ 2.
- t7_zigzag.py: repo zigzag strip (pools/strip.py), U = 4..32, L = 2,4,6 (n ≤ 448), random / hub-star / climbed T:
  F_T one cycle, max crossing 2.
- t4_twist.py: all bonds of 195 small type-I graphs: |C∩δA| − 2u(A) ≤ 2 (Lemma U, independent of the T-argument).

Consequences: for type-I S the pool question holds with Δ = 4, k = 2, absolute (no t, no D, no Ding).
P0 is even a 2-good pair set itself (Ψ ≤ 2): U_2(S) ≤ 2N. Feeding k_p = 2, Δ_p = 4 into Theorem R (with the
reviewer's z-fix) leaves only the augmentation step [S] between Ding and Conjecture P.
Degree-unbounded pools: trivial (P = E(S), k = 1); the bound on degree is the whole content.

Failed / unnecessary approaches:
- Linear neighbourhoods (POOLS2 §5): chaining consecutive neighbours of every hub gives a vertex degree up to
  2·(#hub neighbours), unbounded when a vertex is adjacent to many hubs; abandoned for P0, which needs no
  hub pairs at all (hub chords are uncrossed chords, replaceable by C-arcs: Lemma B).
- Bond-components argument alone (Lemma B + "every T-cut is a P-bond") is insufficient for general P
  (heuristic counterexample: bounded-degree expander with an order whose prefixes and suffixes are connected;
  not run). The proof instead uses Lemma U + quartet twisting.
- Did not test the Theorem G pool of POOLS2's conjecture: superseded.
