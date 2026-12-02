# A direct proof that k(S) is bounded without K_{2,t} and X_m (no use of Ding)

**Theorem.** There is f(t,m) with k(S) ≤ f(t,m) for every connected S without K_{2,t} and X_m minors.

**Status:** a complete paper proof by one AI agent, **not reviewed** by anyone, not formalized (issue #43). The checks below were run by that agent with the scripts in `direct/`. Cited: Menger; and
**(BRST)** Bienstock, Robertson, Seymour, Thomas, *Quickly excluding a forest*, JCTB 52 (1991) 274–283: if a graph has
no minor F, F a forest, its path-width is at most |V(F)| − 2. (Short proof: Diestel, *Graph minors I: a short proof of the path-width theorem*, CPC 1995.)
(Bibliographic data from memory, not looked up.)
Not used: Ding, treewidth, grid theorem, linked decompositions, Simon, Ramsey, uniqueness of Tutte's decomposition.

Assume t, m ≥ 3. "Path alternation" alt(s) of a sequence for (A,B) = number of consecutive pairs separated. A subsequence has no larger alt.
Reduction to blocks is known (machine-checked), so S is 2-connected; |S| ≤ 3 is trivial.
Plan: I: 2-connected → 3-connected. II: 3-connected without K_{2,t} has bounded path-width. III: bounded path-width ⇒ bounded k.

## 0. Events

Terminals a,b (left), a',b' (right), a≠b, a'≠b', in a graph Q.
**Z-event**: disjoint paths (a left one may equal a right one) from {a,b} to {a',b'} and a connected set Z off both and adjacent to both.
**X-event** (four different terminals): disjoint connected sets A1∋a, B1∋b, A2∋a', B2∋b' with all four adjacencies A1,B1 – A2,B2.
Glue graphs Q_1,…,Q_l in a row, Q_i and Q_{i+1} sharing exactly the two terminals, each Q_i having the two disjoint paths.
t Z-events give K_{2,t} (the concatenated paths are the hubs); m−1 X-events give X_m (contract along the paths in between). Both straight and swapped linkages are fine. So **at most t−1 Z-events and m−2 X-events** (count each Q_i once).

**Core Lemma (proved; tested through E and F).** Q1: a→a', Q2: b→b' disjoint paths, xy an edge, x∈Q1, y∈Q2. Left = Q1[<x] ∪ Q2[<y], Right = Q1[>x] ∪ Q2[>y]. If a path R avoiding x, y leads from Left to Right, there is an event (Z or X).
*Proof.* Take R with interior off Q1∪Q2 (last exit from Left before Right). Ends p∈Left, q∈Right. Both on Q1: reroute Q1 along R; Z = open segment (p,q)∋x touches the new Q1 and, by xy, Q2. Both on Q2: same. p∈Q1, q∈Q2: A1 = Q1[a,x) ∪ int R, A2 = Q1[x,a'], B1 = Q2[b,y], B2 = Q2(y,b']: A1A2, B1B2 along the paths, A1B2 by R, A2B1 by xy. Other case symmetric. ∎

## I. From 2-connected to 3-connected

Let κ ≥ k(Q) for all 3-connected Q (|Q| ≥ 4) without the two minors.
**I.1 (proved).** A 2-connected S, |S| ≥ 3, has a tree decomposition whose adhesions are pairs, whose torsos (bags plus the adhesion pairs as edges) are 3-connected or triangles and are minors of S, such that both sides of every adhesion {x,y} are nonempty, and every component of either side touches both x and y. *Proof.* If |S| ≥ 4 and S is not 3-connected, split at a 2-cut {x,y} into two 2-connected smaller minors S_1+xy, S_2+xy, and recurse; the edge xy lies in a bag of each. (2-connectedness gives the last claim. A pair may be the adhesion of several tree edges. Nothing is merged, nothing unique.)

**Order.** Root the tree. For a node n with parent adhesion (x left, y right) define σ_n, an order of the vertices beyond the adhesion: order V_n∖{x,y} (from C_n, the good cyclic order of the torso, if 3-connected), and insert σ_c of each child c with adhesion {u,v}, where u precedes v in x·V_n·y, as an interval: directly after x if {u,v}={x,y}; directly before v if u = x; else directly after u. At the root use any of its edges as (x,y). Final order: x σ_root y, closed up. (In a triangle x,z,y the children at xz come before z, those at zy after it.) α(n) = alt(x σ_n y).

**Bond (A,B).** T' = nodes whose bag meets A and B: nonempty (an A–B edge is in some bag), a subtree (intersection of two subtrees). Adhesions between T'-nodes are split (else the connected colour on both sides would have to pass the other colour). If an adhesion is not split, one of its sides is monochromatic, of the colour of u, v; as children outside T' are inserted next to u or v (and next to x, if {u,v}={x,y}), they cost nothing. (A,B) restricted to a torso is a bond of it. Hence, with the T'-children c of n,
 (1) α(n) ≤ alt(x V_n y) + Σ_c (α(c)+2), and alt(x V_n y) ≤ κ+4 for every torso (κ ≥ 2).
 (2) If n is a triangle with parent and exactly one child c in T', with different adhesion pairs, α(n) = α(c). (x∈A, y∈B. If z∈A, σ_n is A…A z σ_c; if z∈B, σ_c z B…B. Left/right colours persist.)
**Leaves.** If T' has s ≥ 3 leaves, S has a K_{2,s} minor: for each leaf with its T'-edge adhesion {a,b}, a∈A, b∈B, let Z be a component of S−{a,b} on the leaf's side. The Z are disjoint, touch a and b, and A∖∪Z is connected, since A∩Z hangs on the rest of A at a only; same for B. So at most max(2,t−1) leaves.
**Degree 2.** Let n_1,…,n_l be consecutive degree-2 nodes of T' on a path, none the top. The part of S between consecutive adhesions is the torso without these two edges, with virtual edges realized through hanging parts; it has two disjoint paths. If both adhesions are the same pair: Z-event. Triangle, different pairs: (2). 3-connected: an event by
**Lemma E (proved; tested exhaustively, N ≤ 7, 14,738 cases).** Q 3-connected, e≠f edges. Q−e−f has an event between the ends of e and those of f. *Proof.* e=ab, f=ab': take a neighbour z∉{b,b'} of a; Q−{a,z} is connected, so there is a path b→b' in it; Z = the component of z in Q − a − path. Disjoint: two disjoint paths P1, P2 from e to f (Menger; they use neither e nor f). Q is 3-edge-connected, so Q−e−f has a path from P1 to P2, interior off both; if it has inner vertices it is a Z-event. Otherwise it is an edge xy, not e or f, so Left and Right are nonempty, and Q−{x,y} is connected; a path from Left to Right with interior off P1∪P2 uses neither e nor f. Core Lemma. ∎
So at most t+m−3 nodes of each such path are not of kind (2). T' has ≤ t−1 leaves (2 if t = 3), ≤ 2t path segments, ≤ t branch nodes, one top. Hence at most H = 2t(t+m)+3t+1 nodes outside (2), with at most H+t T'-children altogether, and k(S) ≤ H(κ+4)+2(H+t)+1. ∎ (Tested: 20,039 bonds of random 2-sums with arbitrary torso orders: T', split adhesions, (1), (2), and the K_{2,s} model.)

## II. 3-connected graphs without K_{2,t} have bounded path-width

S 3-connected without K_{2,t}. For a path P and a set M attached to P, span(M) is the closed segment between the extreme attachments. Segments are compared edge-wise; a family in which no edge is in c of them splits into c−1 edge-disjoint subfamilies (interval graphs are perfect).

**Lemma K (proved; exit step tested on 2,001 configurations).** P a path in S, W a component of S−P. *Feet* = vertices of P with a neighbour in W. A gap = closed segment between consecutive feet (or between an end of P and the first/last foot). Let 𝓜 be the other components of S−P; each has ≥ 3 attachments, all on P (its neighbourhood separates it from W).
 (K1) At most (t−1)² members of 𝓜 have a foot in their open span.
 (K2) All others have their span in a gap, and at most c_1(t) gaps contain the span of a member of 𝓜.
*Proof.* (K1) t spans through one edge of P: hubs the two parts of P. t edge-disjoint spans with feet inside: hubs W and P rerouted through these M's; Z = the open spans. So clique < t and each class < t.
*Same argument for any bridges (chords or members of 𝓜) with a foot strictly between two attachments: edge-disjoint such spans number < t* (∗).
(K2) Given M with span I=[x,y] in the gap. Let Y = open I with all members of 𝓜 attached to it. W is not attached to open I, so, {x,y} not separating Y from W, some bridge (chord or member of 𝓜) has an attachment u∈open I and one w∉I. If the hull of I∪{w} has no foot inside, replace I by it (I stays in the gap, strictly grows) and repeat. So at the end there is a bridge B with u in the open gap, w∉I and a foot strictly between u and w. One such B per gap g (u_g, w_g).
 – B∈𝓜: at most (t−1)² different B by (K1), each serving < t gaps bounded by two feet: hubs W, B, and Z_g = [left foot of g, u_g], disjoint.
 – B a chord: if t gaps have u_g before and w_g after the same edge b of P: hubs W and P_{>b}, Z_g=[left foot, u_g]. Mirrored. So < 2t−1 chords over each edge, so ≤ 2(t−1) classes, each < t by (∗).
 c_1 = t(t−1)²+2(t−1)²+2. ∎

**Theorem II.** Path-width of S ≤ p(t).
Let F = spine path s_1…s_n, with a tree with three leaves hung on every s_i (a root with one leaf child and one child with two leaves). F is subcubic, so if F is a minor of S, S contains a subdivision τ of F. By BRST it is enough to find K_{2,t} if n is large. σ = subdivided spine; *legs* λ_i = components of τ−σ at s_i, a_i the vertex of λ_i next to s_i. Each λ_i is a tree with ≥ 3 leaves, so no path contains all of it.

**Case (a): a component W_0 of S−σ contains ≥ N legs.** Contract the legs, take a minimal subtree containing all of them (its leaves are legs). ≥ t leaves: hubs σ and the non-leaf part; Z = leaf legs. Otherwise it is the union of < t paths, so a path P of W_0 goes through ≥ N/t legs, each once, in a path ρ_i of the tree λ_i.
 – a_i∉ρ_i for t of them: Z_i = component of λ_i−ρ_i with a_i; hubs σ, P. So discard < t.
 – a_i∈ρ_i. Let μ_i be a component of λ_i−ρ_i and D_i the component of S−(P∪σ) with μ_i. One D touching t of the ρ_i: hubs σ, D, Z=ρ_i (∋a_i). So each D serves < t indices. < t different D touch σ (else hubs P, σ, Z=D). All other D_i are components of S−P different from W∋σ. The a_i are feet. Take every other remaining index: D_i touches ρ_i, and between ρ_i and ρ_{i'} for two taken indices lies the foot a_{i''} of one not taken, so D_i and D_{i'}, if their spans are in gaps, are in different gaps. For N large this contradicts Lemma K.

**Case (b): otherwise** ≥ n/N components of S−σ contain legs. t of their spans on σ over one edge give K_{2,t}; so many of them, N_1,N_2,…, have edge-disjoint spans, in this order on σ. None of the N_i is covered by a path through a spanning tree T_i ⊇ λ_i of it.
*Insulation.* Let U be the hull of u consecutive N's, b an edge of σ beyond its right end. Apply Lemma K to P=σ_{≤b}, W∋σ_{>b}: all but (t−1)² of these N's are in ≤ c_1 gaps, and between two N's in one gap there is no foot. So a run of ≥ u/(t²+c_1+1)−1 consecutive N's has no foot inside its hull, i.e. no bridge (chord or component of S−σ) from it beyond b. Mirror for the left side. The middle third of the resulting run is U'⊂U, again a hull of many consecutive N's, such that no bridge has an attachment in U' and one outside U, with N's on both sides between U' and U. Iterate: U_0⊃U_1⊃…⊃U_r, r as large as we like. Left and right rings A_k, B_k = the two parts of U_k∖U_{k+1}, each containing the span of some N_i. A bridge with an attachment in ring k has all attachments in rings k−1, k, k+1 (or, for the innermost, in U_r).
*Left–right bridges.* Let b_0 be an edge in U_r. If a bridge over b_0 has an attachment in A_k for many k, choose N's of every second such left ring: they are in different gaps of P=σ_{≤b_0}, W∋σ_{>b_0}, contradicting Lemma K. So there are many consecutive rings (a *zone*) without bridges between left and right.
*Covering.* For v in the right, v' in the left zone (two rings away from its ends), S−{v,v'} is connected, so a bridge has an attachment strictly between v' and v and one outside [v',v]. By insulation and the absence of left–right bridges it has attachments strictly on both sides of v, all in the right zone, or the same for v'. Hence all v in the right zone or all v' in the left one are covered by such bridges; say the right.
*Chain.* Greedy, going right: J_{j+1} = a bridge with l_{j+1} < r_j and r_{j+1} maximal (l, r: extreme attachments). Since r_j is covered, r_{j+1}>r_j; maximality gives l_{j+2} ≥ r_j. So (after dropping J_1) r_{j−1} ≤ l_{j+1} < r_j ≤ l_{j+2}; the J_j are different. Each J_j spans ≤ 3 rings, so the chain is long. Let J_j also denote a path from l_j to r_j through it (in T_i, if J_j=N_i; the edge, if a chord). Rails R1 (j odd), R2 (j even): J_j, then σ[r_j,l_{j+2}], then J_{j+2}, …. They are disjoint, and σ in the zone consists of rails and the rungs σ[l_{j+1},r_j], which join R1 and R2. A rung with inner vertices is a Z for hubs R1, R2: < t of them; restrict to a part of the zone without them. Then all vertices of σ there are in R1∪R2.
*End.* Choose many N_i there, ten rings apart. D_i = N_i if it is not a J_j, else a component of N_i−J_j (nonempty). It is a component of S−(R1∪R2). < t of them touch both rails. Otherwise, say, many touch only R1; they are components of S−R1 not containing R2, all rung ends on R1 are feet, and D_i, D_{i'} have rungs between them. So they are in different gaps: contradiction to Lemma K. ∎

## III. Bounded path-width

**Theorem III.** There is κ(p,t,m) with k(G) ≤ κ for every connected G without K_{2,t}, X_m minors and with a path decomposition with bags of size ≤ p. (No connectivity assumption beyond connected; this is of independent use.)

Bags B_1…B_N, S_i = B_i∩B_{i+1}, S_0=S_N=∅, G[i,j] = graph induced by B_{i+1}∪…∪B_j (by S_i if i=j), λ(i,j) = largest number of disjoint S_i–S_j paths in it; ≤ p. For a subgraph with a boundary set, a partition (A,B) is *good* if at most 2 components of G[A], G[B] (together) miss the boundary. A bond of G is good for S_0∪S_N=∅. Restrictions of good partitions to G[i',j'], or to any part that the rest meets only in its boundary, are good (a component missing the new boundary is a component of the old one and misses the old boundary).
**P(q):** there is κ_q such that every G[i,j] with λ(i,j) ≥ q has an order with alt ≤ κ_q for all good partitions. P(p+1) is vacuous; P(0) is the theorem. Assume P(q+1), λ(i,j)=q.

**III.1 Cuts.** i_0=i, i_{j+1} = the least index > i_j with λ(i_j,i_{j+1}) ≤ q (then =q). D_j=[i_{j−1},i_j−1] is trivial or has λ ≥ q+1, so β_j=G[i_{j−1},i_j] has an order with alt ≤ κ_{q+1}+3p; likewise the remainder. c_j = a q-separator of S_{i_{j−1}} from S_{i_j} in β_j. Left_j = G[i_0,i_{j−1}]−c_j with all components of β_j−c_j meeting S_{i_{j−1}}; Right_j the rest. W_j = c_j∪c_{j+1}∪(Right_j∩Left_{j+1}) ⊂ β_j∪β_{j+1}; so all subsets of W_j, and of the head and tail, have orders with alt ≤ κ' = 2κ_{q+1}+6p+1. Fix q disjoint paths from S_i to S_j (*rails*). Each meets each c_j once and passes c_1, c_2, … in order, its part between c_j and c_{j+1} in W_j. (Tested: 400 stretches, 1,168 pieces.)

**III.2 Symbols.** W_j has the symbol M_a if rail a has different vertices in c_j, c_{j+1}; and the symbol ab if W_j has a path between the rails a and b, interior off all rails, other than an edge with both ends in c_j∩c_{j+1}. Induct on the number s of symbols in a run of consecutive pieces: **R(s):** an order with alt ≤ κ_{q,s} for all good partitions. Divide the run greedily into minimal blocks X_1,…,X_r containing all s symbols (remainder: fewer symbols). Each block, and the remainder, has ≤ s−1 symbols before its last piece, so subsets of it have orders with alt ≤ κ''=κ_{q,s−1}+κ'+1. If r < 2t, concatenate. Let r ≥ 2t. (s=0: no moving rails; III.3 (ii) with single pieces instead of blocks.) Call a rail moving if its symbol M occurs, else trivial (one vertex). H = the graph of the pair symbols.
**A moving rail b has at most one H-neighbour.** If a and c are: hubs the rails a, c; Z_g = (rail b in X_{2g}) with the interiors of an ab- and a bc-path in X_{2g}. These are disjoint as b moves in X_{2g+1}, and t of them give K_{2,t}.
(An edge between two rails, not both trivial, gives a symbol in the run. An off-rail component of a piece attached to rails a, b gives ab.)
So the moving rails form H-components K: pairs without trivial neighbours, and singles with at most one trivial neighbour z.

**III.3 Order.** (i) The trivial vertices; after each, the components of pieces minus rails attached to it only (or, at the end, to nothing). (ii) The components attached to ≥ 2 trivial and no moving rail: < tq² (K_{2,t}). (iii) For every K and every rail a of K its *a-parts* in X_1,…,X_r and the remainder: rail a (a cut vertex counted once) and the off-rail components attached to a and no other moving rail, or to a pair ab (then in the part of one of them). All parts in the order of their block/piece.
Count alternations for a good partition. Boundedly many parts with ≤ κ'' each, and between monochromatic parts boundedly many changes, is enough.
(i) A component attached to z only has z's colour except for components of the other colour missing the boundary: ≤ 2 exceptional ones. (ii) bounded number.
*Single K={a}, z∈A (or no z).* Let K also denote rail a with its off-rail components; it meets the rest only in a's two end vertices and z. Along the cuts, the colours of a: a B-run between two A-cuts contains a B-component missing the boundary, so ≤ 6 colour runs. A-run: a block in it with a B-vertex contains an exceptional component: ≤ 2. B-run: blocks in which B∩K is disconnected: between two consecutive ones in which the two ends are not connected lies an exceptional component, and other components are exceptional: ≤ 5. Any other block with an A-vertex contains an A-component, exceptional (≤ 2) or adjacent to z; it is also adjacent to the connected set B∩K of the block, which contains both cut vertices. With hubs z and the rail (in these blocks B∩K instead), < t such blocks.
*Pair K={a,b}.* It meets the rest only in four corners. The cuts have types AA, BB, mixed. Two AA-cuts with another type between: B-component missing the corners. So ≤ 3 AA-runs and ≤ 3 BB-runs, ≤ 13 runs, ≤ 12 blocks between different runs. AA- and BB-runs: ≤ 2 blocks not monochromatic. Mixed runs: in all but ≤ 8 of their blocks, A∩K and B∩K are connected and contain their vertices of both cuts (as above). By Lemma F such a block has an event or is *clean*: same type at both cuts, the a-part of one colour, the b-part of the other. Events number ≤ t+m−3 along the whole of K. So the number of unclean parts and of changes between clean ones is bounded.
**Lemma F (proved; tested on 6,000 random blocks with ≤ 8 vertices).** Q with disjoint paths P_a: a→a', P_b: b→b', a≠a', b≠b', all other components attached to them. A∪B=V(Q), both connected, a∈A, b∈B, and {a',b'} split. Then there is an event, or a'∈A, P_a and the components attached to P_a only are in A, P_b and those attached to P_b only in B, and no component is attached to both.
*Proof.* A component attached to both: Z. *Swap* (a'∈B, b'∈A): Q1: a→b' in A, Q2: b→a' in B. P_a goes from Q1 to Q2, so it has a subpath with ends x∈Q1, y∈Q2 and interior off both; inner vertices: Z. Else the edge xy; P_b avoids it and goes from b∈Left to b'∈Right. Core Lemma. *Straight:* Q1: a→a' in A, Q2: b→b' in B. If something at P_a is in B, then so is a vertex u of P_a (a component attached to P_a only is left by B through P_a). If Q1∩P_b=∅: the component Z∋u of Q−Q1−P_b touches Q1 (go along P_a to a) and P_b (go in B to b): Z-event for (Q1,P_b). If Q1∩P_b≠∅: P_b contains a subpath from Q2 to Q1, interior off both; inner vertices: Z-event. Else the edge xy, x∈Q1, y∈Q2, x,y∈P_b; P_a avoids both and goes from a∈Left to a'∈Right. Core Lemma. Symmetric for P_b. ∎
This proves R(s) for all s ≤ q+q(q−1)/2, hence P(q), hence Theorem III. ∎

## Conclusion
Blocks, I, II, III give the theorem. Nothing is conjectured. Not tested end to end: II as a whole (constants far too large), the counting in III.3. Constants: tower-like, not computed.

## Checks
events.py (Core/E/F by brute force), steps.py (Lemma K exit step; part I), rails.py (III.1, restriction of good partitions). All pass.

## Failed or abandoned
- Depth-first (normal) trees: with 2-connectivity every vertex has < t children, and the part of T_v reaching above v has boundedly many leaves (both provable in two lines); but 3-connected ladders have normal trees with unboundedly many leaves and zigzag orders, so no good order comes out.
- Lean tree decompositions: the wheel has one that is a balanced binary tree, so branching does not give K_{2,t}; hence path-width.
- "No 3-connected graph has many legs on a path" is false (ladders, zigzag path); the legs must be trees that no path covers.
- Simon factorization, linked path decompositions, treewidth: work, but are not needed (III.1, III.2 replace them).
- Minimax over distributions of orders: bounds a random order only.
- Menger rails in II(b): they may wander between rings and cover an N_i; the greedy chain of bridges avoids this.
