# Audit of the use of Ding's theorem in UNIVERSAL.md (3 ⇒ 2)

**Status.** Written by one AI agent from arXiv:1702.01355v1, and not reviewed. "Followed" means that the agent read the proof and found it correct, perhaps after the repair given. The Lean development uses only Lemma A (for what it needs, proved there) and the hypothesis `DingStructure`, which rests on section B and on Ding's Theorem 5.1. Section C is a paper proof, not in Lean. "UNIVERSAL" refers to the version before this audit. The scripts behind the computer checks are not in the repository.

Sum notation: G = G0 ⊕_z Q, joins x,y = the two neighbours of z; int = vertices other than x,y,z.

## A. Proper sums
Lemma A. If G is 2-connected and G = G0 ⊕ Q with int G0, int Q both nonempty, then G0, Q are 2-connected, have >= 4
vertices and are minors of G. Conversely a sum of 2-connected parts with >= 4 vertices is 2-connected with >= 4 vertices.
Proof. Every component of int Q is a component of G−{x,y} (int G0 is nonempty, G 2-connected), so it sees both x and y,
and every vertex v of Q other than x,y,z is not a cut vertex of Q since each piece of int Q − v
still reaches x or y (G−v connected), and x z y is a path. Delete x: int components and z see y. Delete z: int Q links x,y.
Minor: an xy-path through int G0 is contracted to x z y; the edge xy is in G if it is in Q; delete it if it is not in Q.
Conversely: deleting any vertex leaves both parts connected, and the xy-path through one interior replaces the z of the other. ∎
A part with empty interior is C3 (sum = other part with z contracted) or the path x z y (sum = other part minus z).

## B. Ding sec. 2 repaired
- 2.6: at each admissible split both parts have FEWER EDGES than G. If int G1 = ∅ then |E(G)| <= |E(G2)|−2+1, contradiction.
  So both interiors are nonempty, Lemma A applies at each split, and inductively all parts of the tree are 2-connected
  with >= 4 vertices. C3 occurs only as S = C3 with the one-vertex tree.
- 2.2, 2.3 (the direction used): followed. Order of the J_i is increasing in size; "x1 ∈ L" must read "x1 ∉ L".
- 2.4, 2.5: false as stated, true for proper sums (Lemma A); all partial sums over subtrees are proper.
- 2.7: sum of two type-I graphs is type-I (no chord at z; chord xy crosses nothing). Followed.
  It gives type-I graphs with >= 4 vertices on contracted components of C1 parts.
- 2.8: followed for common neighbours; otherwise checked by computer for bases with <= 7 vertices (<= 15 edges for 7) and all K4 subdivisions.
- 2.9: an end t of the path may have only one label; there take P={x},Q={y}; a path of >= 3 vertices x..y in G_t − z exists
  because xy is not an edge of G_t (int. 3-connected, or K2,3). Fine. C1 parts on the path supply two disjoint paths (2-connected).
- 2.1: path in T' has <= 2n−1 vertices, so radius <= n−1; root at the centre: S arises in <= n−1 rounds, each round sums the
  current graph (CENTRAL) with single parts (SATELLITES) at distinct labels, a stable set. Matches G^{k+1} = G^k ⊕ G.
- 5.1 enters only as: a 2-connected K2,n-free graph in C2 lies in A_f(n). The part itself is the augmentation, so it is 2-connected
  and a minor of S regardless of how it is built.

## C. The theorem from the LITERAL Theorem 1.5
G^j as in Ding, parts arbitrary. Step 0: forward direction applied to all 2-connected K2,t-free graphs gives m(t) with
S ∈ (P∪A_m)^m. By Ding 6.1–6.3 (6.2 does not use connectivity of parts) every graph in G^j has no K2,T minor, T=T(m,j).
(S is NOT used for this: the K2,T-leaves can be lost, see D.)

Claim Φ(j): for every M there is K such that: H ∈ G^j, D ⊆ V(H) any set, H\D 2-connected without X_M minor => k(H\D) <= K.
Then S = H, D = ∅ is the theorem.

Φ(1), H type-I. H\D arises from a type-I graph H+ (same cyclic order, consecutive remaining vertices joined) by deleting cycle
edges. Steps of a crossing pair of H+ join surviving vertices, were edges of H, so are present in H\D. A bond of H\D is a
bond of H+, crossed 2r times, r <= |F|+1 by (iii), and the used pairs are parallel. Between consecutive used pairs f,g the region R
meets the rest only through the 2 vertices of f and the 2 of g in it. If H\D[R] had no two disjoint f–g paths, a vertex
(Menger) separates them in R, and only one of A,B (both have a vertex at f and at g) can pass; the other is disconnected, as R
is the only connection. So two disjoint paths exist; K2,2 between consecutive regions is symmetric, so they need not be
parallel: X_{|F|+1} minor. Hence |F| <= M−2 and k <= 2M.

Φ(1), H augmentation. Order the base vertices, then the interior of each of the <= m pieces in its cyclic order. For a bond
(A,B) and a piece J (strip with its set F of end edges removed, or fan), A∩J\D has <= 4 components (each contains a corner, or
A ⊆ J and it is one), same for B. Let J+ be type-I as above plus end edges. Fans: no crossing, r <= 7. Strips: r <= |F|+7,
the used pairs lie along a path (chords run between P1 and P2, so every used pair separates the ends ab, cd; a pair on the 4
ends only is one exception), each region not having two disjoint paths cuts A or B into one more component, so there
are <= 6 such regions, and a run of >= (|F|−7)/7 − 1 good regions gives an X of that many columns in H\D. No end edge
is used, so this also settles H\F versus H. Bounded.

Φ(j) => Φ(j+1). G = H ⊕ (Q_i at z_i), H ∈ G^j, Q_i ∈ P∪A_m. Write G* = G\D, 2-connected, X_M-free, >= 3 vertices.
(1) If V(G*) ⊆ V(Q_i) for some i: G* is Q_i minus D and z_i, or (if x_i y_i is an edge of G* not in Q_i) Q_i\D with z_i contracted: Φ(1) and (*).
(2) Otherwise, for each i: (a) x_i or y_i ∈ D: int Q_i\D is attached at <= 1 vertex, so empty: delete z_i from H.
 (b) joins survive, int Q_i\D empty: if x_i y_i ∈ E(Q_i) keep z_i (it subdivides or doubles that edge), else delete z_i.
 (c) joins survive, int Q_i\D nonempty: proper.
 Let H' be H minus D and minus all deleted z_i, and G~ = H' ⊕ (Q_i\D, i proper). G* arises from G~ by contracting the kept z_i.
(*) If G~ has an X_{M+2} minor then G* has an X_M minor: a kept z has degree 2. If it is in a branch set with a neighbour,
 contracting it into that neighbour keeps the model; a branch set {z} has degree <= 2, so is in an end column (only these have degree 2); drop
 both end columns. And k(G*) <= k(G~): put z on the side of a neighbour.
 G~ is 2-connected and X_{M+2}-free; by Lemma A, H' and the proper Q_i\D are 2-connected minors of it, hence X_{M+2}-free.
 (Split the satellites one at a time; the side of H' always has nonempty interior by not (1).)
 Φ(j) bounds k(H') (H' = H\D'), Φ(1) bounds k(Q_i\D). H' ⊆ H has no K2,T minor, so step (ii) of UNIVERSAL gives
 k(G~) <= κ+(T−1)(κ+2). ∎

## D. Why the naive versions fail
- "Literal parts are minors of S": C3⊕C3 = K2; C3⊕C4 = C3; P3⊕G = G\z.
- "K2,t of H' is bounded via S": ladder with every rung subdivided has K2,N; summed with a C3 at every subdividing vertex
  it is the ladder, outerplanar. (It is not in P ∪ A_m for bounded m — that is what rescues the proof.)
- A join may have degree 2 after a sum and be the next label, with neighbours in two different parts. So a literal iterate need
  not be a tree structure; the induction in C avoids trees (D is an arbitrary vertex set for this reason).
- Deleting a degree-2 vertex z in the middle can cost half of X_M (z cuts its branch set); only contraction costs two columns.

## E. Other points in Ding
- 5.7: S0 is replaced by J, an 8-cycle with two chords. If S0 lacks the end edge ab, J has it, so G' can contain the new edge ab and
  perhaps a fan one longer than any in G (centre a, last rim vertex b); "no fan of length 8" is asserted. Suspected gap in
  constants only; NOT resolved. (The theorem would have to be patched, not our use of it.) That the reductions keep G internally 3-connected is also asserted only.
- 6.1 followed: G/ab is Hamiltonian via cd; crossing pairs' 4-cycles are edge-disjoint. 6.2 followed. 6.3 sketch read, believed.
- Sec. 3–4 and 5.2–5.6 read, not verified line by line; 3.3 and 1.2 are quoted from elsewhere.
