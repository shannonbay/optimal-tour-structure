# Plan: formalizing step III of `DIRECT.md` in Lean

**Status:** a plan, written after milestone 1 (`lean/TourSuperclass/Events.lean`). Nothing beyond milestone 1 is
formalized. Line counts are estimates from what milestone 1 cost.

**Goal.** Theorem III of `DIRECT.md`, with the fixes of `DIRECT_REVIEW.md`:

```lean
theorem bounded_of_pathDec : ∀ t m p : ℕ, ∃ K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) (N : ℕ) (B : ℕ → Finset V), S.Connected → PathDec S N p B →
    ¬ HasModel S (K2 t) → ¬ HasModel S (XL m) → KLe S K
```

## What milestone 1 gives (`Events.lean`, about 800 lines, no `sorry`, standard axioms only)

- `Touch`, `Linked`, `ZEvent`, `XEvent`: events as disjoint connected `Finset`s (`Cn` of `Half.lean`). A pair of
  terminals is a map `Bool → V`.
- `hasModel_of_sets`: disjoint, nonempty, connected sets that touch along the edges of `H` give `HasModel S H`
  when `S` is connected. The sets need not cover `S`; `Augment.extend` does the rest. **Every later minor
  argument (K_{2,t} from hubs and Z's, X_m from columns) should go through this lemma.**
- `Row`: pieces `Q p` (`p < l`) with terminals `tm p`, linkages `P p`, and two conditions: consecutive pieces
  meet only in terminals (`meet`), and a vertex in two pieces is in all pieces between (`contig`). That no vertex
  is a terminal of both sides is derived (`Row.side`).
- `Row.k2`: `t` Z-events in different pieces give `K2 t`. `Row.xl`: X-events in pieces `e 1 < … < e n` give
  `XL (n + 1)`.
- `SRow.relabel`: rows with swapped linkages become straight rows; `ZEvent.relabel`, `XEvent.relabel` move events
  along.
- `IsPath` (a path as `ℕ → V` with `inj` and `adj`), `seg`, `exit_piece` (a walk from `A` to `B` has a piece that
  is an edge or a connected set off `A ∪ B`), and `core`: the Core Lemma of §0.

**Lessons.**
1. Connected sets (`Finset` + `Cn`) are cheap; paths are needed only where the order along them matters (Core
   Lemma, rails, cuts). Paths as `ℕ → V` with index arithmetic and `omega` worked better than lists.
2. Bool-indexed pairs plus `xor` relabelling turn "symmetric case" into one lemma (`HasZ.flip`, `HasX.flip`).
3. The chaining lemma needed a sharper hypothesis than §0 states (see "Problems"). Path decompositions give
   exactly `meet` and `contig`, so `Row` fits step III directly: blocks between consecutive cuts are pieces.
4. One check of 800 lines takes 4–5 minutes. Keep files under about 1,000 lines and split long proofs into
   lemmas with explicit hypotheses (section `variable`s of `Prop` type are not picked up inside proofs).

## Definitions to add

| Name | Content |
|---|---|
| `PathDec S N p B` | bags `B i` for `1 ≤ i ≤ N` (empty outside), `#(B i) ≤ p`, every vertex and every edge in a bag, `contig` |
| `sepAt B i` | `S_i = B i ∩ B (i+1)`, with `S_0 = S_N = ∅` |
| `span B i j` | vertices of `G[i,j]`: `B (i+1) ∪ … ∪ B j`, or `S_i` if `i = j` |
| `Linkage X Y U q π` | `q` disjoint `IsPath`s inside `U` from `X` to `Y` (`π : Fin q → ℕ → V`, lengths) |
| `Separates U X Y c` | every walk in `U` from `X` to `Y` meets `c` |
| `Good U ∂ A` | `A ⊆ U`, and among any three vertices of `U` whose component (in their side) misses `∂`, two share a component. No counting of components |
| `alt l A` | `Augment.lchg (· ∈ A) l` |
| `OrdLe U ∂ κ` | `∃ l, l.Nodup ∧ l.toFinset = U ∧ ∀ A, Good U ∂ A → alt l A ≤ κ` |
| `Rail` data | `q` paths, the cuts `c_j` (`Finset`, card `q`), the index where rail `a` meets `c_j` |
| `Piece j` | `W_j = c_j ∪ c_{j+1} ∪ (Right_j ∩ Left_{j+1})` |
| symbols | `Moves a j` (rail `a` has different vertices in `c_j`, `c_{j+1}`); `Pair a b j` (a path between rails `a`, `b` in `W_j`, interior off the rails, not an edge inside `c_j ∩ c_{j+1}`) |

`KLe` follows from `OrdLe univ ∅ κ`: a bond is good for `∂ = ∅` (two connected sides), and
`Augment.crossings_le` gives `crossings ≤ lchg + 1`.

## Lemmas, in order

| # | Lemma | Source | Lines |
|---|---|---|---|
| 1 | Separation: in a `PathDec`, every walk from `span 0 i` to `span i N` meets `S_i`; `span i j` meets the rest only in `S_i ∪ S_j` | bag axioms | 300 |
| 2 | Restriction: a good partition of `U` restricted to `U' ⊆ U`, where `U ∖ U'` meets `U'` only inside `∂'`, is good for `∂'` | III preamble | 200 |
| 3 | Alternation algebra: subsequences, concatenation of orders of consecutive parts, appending ≤ `p` vertices costs ≤ `2p` | partly in `Augment` | 250 |
| 4 | **Menger** (vertex version, set to set, finite): no `q+1` disjoint `X`–`Y` paths in `U` ⇒ a separator of size `q`; and a separator of size `q` with `q` disjoint paths makes each path meet it exactly once | not in Mathlib | 1,200–2,000 |
| 5 | `λ` does not drop on subintervals (take segments of the paths between their last hit of `S_{i'}` and first hit of `S_{j'}`) | review fix 1 | 200 |
| 6 | Greedy cuts `i_j`; `D_j` trivial or `λ ≥ q+1`; `β_j` and the remainder get orders with alt ≤ `κ_{q+1} + 3p` | III.1 | 400 |
| 7 | `c_j`, `Left_j`, `Right_j`; `W_j` meets the rest only in `c_j ∪ c_{j+1}` | III.1 | 300 |
| 8 | Extension of a good partition of `W_j` (boundary `c_j ∪ c_{j+1}`) to a good partition of `β_j ∪ β_{j+1}` (colour the Menger paths, then spread colours outward) | review fix 2 | 400 |
| 9 | Rails meet each `c_j` once, in the order `c_1, c_2, …`, and the part of a rail between `c_j` and `c_{j+1}` lies in `W_j`; the `W_j` form a `Row` | III.1 | 500 |
| 10 | Blocks: greedy minimal blocks containing all `s` symbols; each block has ≤ `s−1` symbols before its last piece; induction `R(s)` | III.2 | 400 |
| 11 | A moving rail has ≤ 1 `H`-neighbour (hubs rails `a`, `c`; `Z_g` in even blocks; `hasModel_of_sets`) | III.2 | 300 |
| 12 | Lemma F (`Linked` pair, `A ∪ B = Q`, both sides connected, split ⇒ event or clean); uses `core` and `exit_piece` | III.3 | 500 |
| 13 | The order of III.3: trivial vertices with their hanging components, the < `tq²` components at ≥ 2 trivial rails, then for each `K` its parts (all `a`-parts, then all `b`-parts) | III.3 | 300 |
| 14 | Counting for a single `K = {a}`: ≤ 7 colour runs (review fix 7), A-runs, B-runs, < `t` hub blocks | III.3 | 500 |
| 15 | Counting for a pair `K = {a,b}`: ≤ 3 AA-runs, ≤ 3 BB-runs, split blocks (review fix 8, about 14), clean blocks, events ≤ `t+m−3` via `Row.k2`/`Row.xl` | III.3 | 900 |
| 16 | `P(q+1) ⇒ P(q)`, `P(p+1)` vacuous, `P(0)` ⇒ `bounded_of_pathDec` | III | 300 |

Total: about **7,000–8,500 lines** beyond milestone 1, in 8–10 files.

## Milestones

2. Lemmas 1–3 (path decompositions, restriction, alternation). Low risk; fixes the shape of `Good` and `OrdLe`.
3. Lemma 4 (Menger). Check first whether a Lean 4 proof exists to port (Mathlib PRs, other projects). The
   induction-on-edges proof needs edge contraction; an augmenting-path proof avoids quotients but needs
   alternating walks. Either way this is a project of its own.
4. Lemmas 5–9 (cuts and rails as a `Row`).
5. Lemma 12 (Lemma F), which is independent of 4–9 and can go in parallel after milestone 1.
6. Lemmas 10, 11, 13–16.

## Risks

- **Menger** is the largest single item and is not in Mathlib. Everything in III.1 depends on it (both the
  separators `c_j` and the rails).
- **III.3 is not written at the level a formalization needs.** The review already corrected two constants (6 → 7
  colour runs; "≤ 8 mixed blocks" → about 14). The pair case ("a split block gives an exceptional component only
  together with the next split block…") should be rewritten as a numbered lemma list with explicit constants
  before any Lean, and tested by a script on random rows. Expect further small corrections.
- **The extension of good partitions (lemma 8)** is a two-sentence fix in the review; the "no new component misses
  the boundary" step needs care when a spread colour merges components.
- **Rails in order (lemma 9):** "each meets each `c_j` once and passes `c_1, c_2, …` in order" needs that `c_j`
  separates and that `c_{j+1}` lies on the right of `c_j`; with several minimum separators the choice of `c_j`
  matters (choose `c_j` closest to `S_{i_{j-1}}`, or prove the order for any choice).
- **Components hanging off rails** ("attached to `a` only", "to the pair `ab`") are defined relative to the rails
  and the pieces; their bookkeeping is where most of the line count of 13–15 will go.
- Theorem III uses no connectivity beyond "connected", but the `K_{2,t}` and `X_m` models need the connected
  ambient graph only through `hasModel_of_sets`, so this is not a risk.

## Problems found in §0 during milestone 1

- The chaining lemma assumes "`Q_i` and `Q_{i+1}` sharing exactly the two terminals". In part I's use (chains of
  degree-2 nodes) a vertex can lie in several consecutive adhesions, so non-consecutive pieces can share it, and
  the literal hypothesis does not hold. What the proof needs (and what holds in both part I and step III) is
  `Row.meet` and `Row.contig`: consecutive pieces meet only in terminals, and a vertex in two pieces is in all
  pieces between. Under these, the hubs (Z) and columns (X) are disjoint. Under the literal hypothesis alone, the
  argument does not show the hubs disjoint; whether the statement itself can fail then was not checked.
- A Z-event's linkage must be the linkage of the row in that piece (the hubs are the concatenated linkages).
  `DIRECT.md` leaves this implicit; Lemma E, Lemma F and the Core Lemma produce a rerouted linkage, so the row
  must use the rerouted one in that piece. This is allowed, since each piece's linkage is free.
- The Core Lemma's event lies in the graph that contains `Q1`, `Q2` and `R`; `core` asks `R` to lie in `Q`.
- Nothing false was found.
