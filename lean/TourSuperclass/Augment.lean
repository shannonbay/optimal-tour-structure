import TourSuperclass.TypeOne
import TourSuperclass.Order

/-!
Augmentations (Ding, arXiv:1702.01355): graphs on few vertices with disjoint fans and strips added. A connected
one without a long crossed ladder has a cyclic order that crosses every bond a bounded number of times
(`open/edge_addition/UNIVERSAL.md`, step (iv) of "3 ⇒ 2").

A strip may lack two edges of its reference cycle, so a ladder of the type-I graph need not be one of `G`. But
of three blocks of columns, one avoids both edges (`Augmentation.model`).
-/

open Finset

namespace TourSuperclass

open Winding Added

namespace Universal

set_option linter.unusedSectionVars false

/-! ### Fans, strips and augmentations -/

/-- A fan or a strip with corners `a`, `b`, `c`, `d`: a type-I graph whose chords all join the two paths left
of the reference cycle without its edges `ab` and `cd`. It is a fan with center `a` if `a = d`, and otherwise a
strip, which lacks the edges `removed`, some of `ab` and `cd`. -/
structure Piece where
  n : ℕ
  three : 3 ≤ n
  /-- The type-I graph. -/
  graph : SimpleGraph (Fin n)
  typeOne : TypeOne graph
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : CycAdj a b
  cd : CycAdj c d
  ne : s(a, b) ≠ s(c, d)
  /-- The two edges have the end `a = d` in common (a fan) or none (a strip). -/
  kind : a = d ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
  /-- One of the two paths. -/
  path : Set (Fin n)
  /-- The edges of the cycle between the two paths are `ab` and `cd`. -/
  path_cycle : ∀ x y, CycAdj x y → (¬ (x ∈ path ↔ y ∈ path) ↔ s(x, y) = s(a, b) ∨ s(x, y) = s(c, d))
  /-- All chords are between the two paths. -/
  chord : ∀ x y, Chord graph x y → ¬ (x ∈ path ↔ y ∈ path)
  /-- The edges that a strip lacks. -/
  removed : Set (Sym2 (Fin n))
  removed_sub : removed ⊆ {s(a, b), s(c, d)}
  removed_fan : a = d → removed = ∅
  /-- A strip has minimum degree at least two. -/
  degree : ∀ x, ∃ y z, y ≠ z ∧ (graph.deleteEdges removed).Adj x y ∧ (graph.deleteEdges removed).Adj x z

/-- The fan or strip itself. -/
def Piece.shape (P : Piece) : SimpleGraph (Fin P.n) := P.graph.deleteEdges P.removed

/-- A corner of a fan or strip. -/
def Piece.Corner (P : Piece) (x : Fin P.n) : Prop := x = P.a ∨ x = P.b ∨ x = P.c ∨ x = P.d

/-- The center of a fan. -/
def Piece.Center (P : Piece) (x : Fin P.n) : Prop := P.a = P.d ∧ x = P.a

/-- `G` consists of a graph on the vertices `Q`, at most `M` of them, and disjoint fans and strips whose
corners are identified with vertices of `Q`. A vertex of `Q` can be a corner of several, but then at most one
of them is a strip, and it is the center of all the others, which are fans. -/
structure Augmentation {V : Type*} (G : SimpleGraph V) (M : ℕ) where
  Q : Finset V
  card : #Q ≤ M
  /-- The graph to which the fans and strips are added. -/
  base : SimpleGraph V
  base_mem : ∀ u v, base.Adj u v → u ∈ Q ∧ v ∈ Q
  /-- The number of fans and strips. -/
  J : ℕ
  piece : Fin J → Piece
  /-- Where the fans and strips are. -/
  emb : ∀ j, Fin (piece j).n ↪ V
  corner : ∀ j x, emb j x ∈ Q ↔ (piece j).Corner x
  disjoint : ∀ j k x y, emb j x = emb k y → emb j x ∉ Q → j = k
  cover : ∀ v, v ∈ Q ∨ ∃ j x, emb j x = v
  adj : ∀ u v, G.Adj u v ↔ base.Adj u v ∨ ∃ j x y, (piece j).shape.Adj x y ∧ emb j x = u ∧ emb j y = v
  /-- One of two corners at the same vertex is the center of a fan, and the other is the center of a fan or a
  corner of a strip. -/
  share : ∀ j k, j ≠ k → ∀ x y, (piece j).Corner x → (piece k).Corner y → emb j x = emb k y →
    ((piece j).Center x ∧ ((piece k).Center y ∨ (piece k).a ≠ (piece k).d)) ∨
    ((piece k).Center y ∧ ((piece j).Center x ∨ (piece j).a ≠ (piece j).d))

/-! ### Changes along a list -/

section Lists

variable {V W : Type*}

open Classical in
/-- How often a list changes between `p` and not `p`. -/
noncomputable def lchg (p : V → Prop) : List V → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => (if (p x ↔ p y) then 0 else 1) + lchg p (y :: l)

lemma lchg_cons_cons (p : V → Prop) (x y : V) (l : List V) [Decidable (p x ↔ p y)] :
    lchg p (x :: y :: l) = (if (p x ↔ p y) then 0 else 1) + lchg p (y :: l) := by
  rw [lchg]
  congr

lemma lchg_le_length (p : V → Prop) : ∀ l : List V, lchg p l ≤ l.length
  | [] => by simp [lchg]
  | [_] => by simp [lchg]
  | x :: y :: l => by
    classical
    have := lchg_le_length p (y :: l)
    rw [lchg_cons_cons, List.length_cons]
    split_ifs <;> omega

lemma lchg_append (p : V → Prop) (l' : List V) : ∀ l : List V, lchg p (l ++ l') ≤ lchg p l + lchg p l' + 1
  | [] => by simp [lchg]
  | [x] => by
    classical
    cases l' with
    | nil => simp [lchg]
    | cons y l' =>
      rw [List.singleton_append, lchg_cons_cons]
      split_ifs <;> omega
  | x :: y :: l => by
    classical
    have := lchg_append p l' (y :: l)
    rw [List.cons_append, List.cons_append, lchg_cons_cons, lchg_cons_cons]
    rw [List.cons_append] at this
    omega

lemma lchg_cons_le (p : V → Prop) (x y : V) (l : List V) : lchg p (x :: l) ≤ lchg p (x :: y :: l) := by
  classical
  cases l with
  | nil => simp [lchg]
  | cons z l =>
    rw [lchg_cons_cons, lchg_cons_cons, lchg_cons_cons]
    split_ifs <;> first | omega | (exfalso; tauto)

lemma lchg_le_cons (p : V → Prop) (x : V) (l : List V) : lchg p l ≤ lchg p (x :: l) := by
  classical
  cases l with
  | nil => simp [lchg]
  | cons y l => rw [lchg_cons_cons]; omega

lemma lchg_filter (p : V → Prop) (q : V → Bool) (l : List V) : lchg p (l.filter q) ≤ lchg p l := by
  classical
  have key : ∀ (l : List V) (x : V), lchg p (x :: l.filter q) ≤ lchg p (x :: l) := by
    intro l
    induction l with
    | nil => intro x; exact le_rfl
    | cons y l ih =>
      intro x
      by_cases h : q y = true
      · rw [List.filter_cons_of_pos h, lchg_cons_cons, lchg_cons_cons]
        exact Nat.add_le_add_left (ih y) _
      · rw [List.filter_cons_of_neg h]
        exact (ih x).trans (lchg_cons_le p x y l)
  cases l with
  | nil => exact le_rfl
  | cons x l =>
    by_cases h : q x = true
    · rw [List.filter_cons_of_pos h]
      exact key l x
    · rw [List.filter_cons_of_neg h]
      exact (lchg_le_cons p x _).trans (key l x)

lemma lchg_map (p : V → Prop) (f : W → V) : ∀ l : List W, lchg p (l.map f) = lchg (fun x => p (f x)) l
  | [] => by simp [lchg]
  | [_] => by simp [lchg]
  | x :: y :: l => by
    classical
    have := lchg_map p f (y :: l)
    rw [List.map_cons] at this
    rw [List.map_cons, List.map_cons, lchg_cons_cons, lchg_cons_cons, this]

lemma lchg_flatMap (p : V → Prop) (f : W → List V) (R : ℕ) (l : List W) (h : ∀ j, lchg p (f j) ≤ R) :
    lchg p (l.flatMap f) ≤ l.length * (R + 1) := by
  induction l with
  | nil => simp [lchg]
  | cons j l ih =>
    rw [List.flatMap_cons, List.length_cons]
    have h1 := lchg_append p (l.flatMap f) (f j)
    have h2 := h j
    have e : (l.length + 1) * (R + 1) = l.length * (R + 1) + (R + 1) := by ring
    omega

lemma crossings_le (l : List V) (A : Finset V) : crossings l A ≤ lchg (· ∈ A) l + 1 := by
  classical
  have key : ∀ (l : List V) (x z : V),
      ((arcs x l z).countP fun p => decide ¬ (p.1 ∈ A ↔ p.2 ∈ A)) ≤ lchg (· ∈ A) (x :: l) + 1 := by
    intro l
    induction l with
    | nil =>
      intro x z
      exact (List.countP_le_length).trans (by simp [arcs, lchg])
    | cons y l ih =>
      intro x z
      have := ih y z
      simp only [arcs]
      rw [List.countP_cons, lchg_cons_cons]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  unfold crossings
  cases l with
  | nil => simp [carcs]
  | cons x l => exact key l x x

/-- The edges of a path. -/
def pathEdges [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | x :: y :: l => insert s(x, y) (pathEdges (y :: l))

lemma mem_of_pathEdges [DecidableEq V] : ∀ (l : List V) (e : Sym2 V), e ∈ pathEdges l → ∀ u ∈ e, u ∈ l
  | [], e, h, _, _ => by simp [pathEdges] at h
  | [_], e, h, _, _ => by simp [pathEdges] at h
  | x :: y :: l, e, h, u, hu => by
    rw [pathEdges, mem_insert] at h
    rcases h with rfl | h
    · rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_pathEdges (y :: l) e h u hu)

lemma lchg_le_cross [DecidableEq V] (A : Finset V) : ∀ l : List V, l.Nodup →
    lchg (· ∈ A) l ≤ cross (pathEdges l) A
  | [], _ => by simp [lchg]
  | [_], _ => by simp [lchg]
  | x :: y :: l, h => by
    classical
    have ih := lchg_le_cross A (y :: l) (List.nodup_cons.1 h).2
    have hn : s(x, y) ∉ pathEdges (y :: l) := fun hh =>
      (List.nodup_cons.1 h).1 (mem_of_pathEdges _ _ hh x (Sym2.mem_mk_left _ _))
    unfold cross at ih ⊢
    rw [lchg_cons_cons, pathEdges, filter_insert]
    by_cases hc : x ∈ A ↔ y ∈ A
    · rw [ite_eq_left hc, zero_add]
      exact ih.trans (card_le_card (by split_ifs <;> simp))
    · rw [ite_eq_right hc]
      have : (∃ u ∈ s(x, y), u ∈ A) ∧ ∃ u ∈ s(x, y), u ∉ A := by
        simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
        tauto
      rw [ite_eq_left this, card_insert_of_notMem fun hh => hn (mem_filter.1 hh).1]
      omega

lemma pathEdges_sub [DecidableEq V] : ∀ (l : List V) (x z : V), pathEdges (x :: l) ⊆ edgeSet (arcs x l z)
  | [], x, z => by simp [pathEdges]
  | y :: l, x, z => by
    intro e he
    rw [pathEdges, mem_insert] at he
    simp only [edgeSet, arcs, List.map_cons, List.toFinset_cons, mem_insert]
    exact he.imp id fun h => pathEdges_sub l y z h

lemma cross_mono {C D : Finset (Sym2 V)} (h : C ⊆ D) (A : Finset V) : cross C A ≤ cross D A := by
  classical
  unfold cross
  exact card_le_card (filter_subset_filter _ h)

lemma lchg_finRange {n : ℕ} (A : Finset (Fin n)) : lchg (· ∈ A) (List.finRange n) ≤ cross (refCycle n) A := by
  refine (lchg_le_cross A _ (List.nodup_finRange n)).trans (cross_mono ?_ A)
  unfold refCycle
  generalize List.finRange n = l
  cases l with
  | nil => simp [pathEdges]
  | cons x l => exact pathEdges_sub l x x

end Lists

/-! ### Extending a model -/

section Extend

variable {V K : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph K}

/-- A step inside the fibre of `k`. -/
def FStep (G : SimpleGraph V) (f : V → Option K) (k : K) (x y : V) : Prop :=
  G.Adj x y ∧ f x = some k ∧ f y = some k

lemma FStep.symm {f : V → Option K} {k : K} {x y : V} (h : Relation.ReflTransGen (FStep G f k) x y) :
    Relation.ReflTransGen (FStep G f k) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

/-- A model in a connected graph that does not cover all vertices extends to one that does. -/
lemma extend (hG : G.Connected) [Nonempty K] : ∀ (r : ℕ) (f : V → Option K), #{v | f v = none} = r →
    (∀ k u v, f u = some k → f v = some k → Relation.ReflTransGen (FStep G f k) u v) →
    (∀ k l, H.Adj k l → ∃ x y, f x = some k ∧ f y = some l ∧ G.Adj x y) →
    (∀ k, ∃ x, f x = some k) → HasModel G H := by
  classical
  intro r
  induction r with
  | zero =>
    intro f h0 hc ha hs
    have hf : ∀ v, ∃ k, f v = some k := by
      intro v
      rw [card_eq_zero] at h0
      have : v ∉ ({v | f v = none} : Finset V) := by rw [h0]; simp
      rw [mem_filter] at this
      exact Option.ne_none_iff_exists'.1 fun h => this ⟨mem_univ _, h⟩
    choose g hg using hf
    have he : ∀ v k, f v = some k ↔ g v = k := fun v k => by rw [hg, Option.some_inj]
    refine ⟨g, ⟨fun x y e => ?_, fun k l h => ?_, fun k => ?_⟩⟩
    · have := hc (g x) x y (hg x) ((he _ _).2 e.symm)
      clear e
      induction this with
      | refl => exact ⟨.nil, by simp⟩
      | @tail b c _ h ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨q.concat h.1, fun d hd => ?_⟩
        rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hq d hd
        · exact ⟨(he _ _).1 h.2.1, (he _ _).1 h.2.2⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := ha k l h
      exact ⟨x, y, (he _ _).1 h1, (he _ _).1 h2, h3⟩
    · obtain ⟨x, hx⟩ := hs k
      exact ⟨x, (he _ _).1 hx⟩
  | succ r ih =>
    intro f h0 hc ha hs
    obtain ⟨v, hv⟩ : ∃ v, f v = none := by
      obtain ⟨v, hv⟩ := card_pos.1 (h0.symm ▸ Nat.succ_pos r : 0 < #{v | f v = none})
      exact ⟨v, (mem_filter.1 hv).2⟩
    obtain ⟨u, hu⟩ := hs (Classical.arbitrary K)
    obtain ⟨t, w, k, htw, ht, hw⟩ : ∃ t w k, G.Adj t w ∧ f t = some k ∧ f w = none := by
      obtain ⟨p⟩ := hG.preconnected u v
      have : ∀ {u v : V} (p : G.Walk u v), (∃ k, f u = some k) → f v = none →
          ∃ t w k, G.Adj t w ∧ f t = some k ∧ f w = none := by
        intro u v p
        induction p with
        | nil =>
          rintro ⟨k, h⟩ h'
          rw [h] at h'
          exact absurd h' (by simp)
        | @cons x y z h p ihp =>
          rintro ⟨k, hk⟩ hz
          rcases hy : f y with _ | k'
          · exact ⟨x, y, k, h, hk, hy⟩
          · exact ihp ⟨k', hy⟩ hz
      exact this p ⟨_, hu⟩ hv
    have hne : ∀ x l, f x = some l → x ≠ w := by
      rintro x l h rfl
      rw [hw] at h
      exact absurd h (by simp)
    have up : ∀ x l, f x = some l → Function.update f w (some k) x = some l := fun x l h => by
      rw [Function.update_of_ne (hne x l h), h]
    have hw' : Function.update f w (some k) w = some k := Function.update_self _ _ _
    have dn : ∀ x l, Function.update f w (some k) x = some l → f x = some l ∨ (x = w ∧ l = k) := by
      intro x l h
      by_cases hx : x = w
      · subst hx
        rw [hw', Option.some_inj] at h
        exact Or.inr ⟨rfl, h.symm⟩
      · rw [Function.update_of_ne hx] at h
        exact Or.inl h
    have lift : ∀ l x y, f x = some l → f y = some l →
        Relation.ReflTransGen (FStep G (Function.update f w (some k)) l) x y := fun l x y h1 h2 =>
      Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, up _ _ h.2.1, up _ _ h.2.2⟩) _ _ (hc l x y h1 h2)
    have tow : ∀ x, f x = some k → Relation.ReflTransGen (FStep G (Function.update f w (some k)) k) x w :=
      fun x h => (lift k x t h ht).tail ⟨htw, up _ _ ht, hw'⟩
    refine ih (Function.update f w (some k)) ?_ ?_ ?_ ?_
    · have : ({v | Function.update f w (some k) v = none} : Finset V) = ({v | f v = none} : Finset V).erase w := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hx : x = w
        · subst hx
          simp
        · simp [hx]
      rw [this, card_erase_of_mem (by simpa using hw), h0]
      rfl
    · intro l x y hx hy
      rcases dn x l hx with h1 | ⟨rfl, rfl⟩ <;> rcases dn y l hy with h2 | ⟨h2, h3⟩
      · exact lift l x y h1 h2
      · subst h2 h3
        exact tow x h1
      · exact FStep.symm (tow y h2)
      · rw [h2]
    · intro a b h
      obtain ⟨x, y, h1, h2, h3⟩ := ha a b h
      exact ⟨x, y, up _ _ h1, up _ _ h2, h3⟩
    · intro a
      obtain ⟨x, hx⟩ := hs a
      exact ⟨x, up _ _ hx⟩

end Extend

/-! ### The pieces of an augmentation -/

section Pieces

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : ℕ}

lemma Piece.a_ne_b (P : Piece) : P.a ≠ P.b := by
  intro h
  have h1 := P.ab
  have h2 := P.three
  rw [← h] at h1
  unfold CycAdj at h1
  omega

lemma Piece.b_not_center (P : Piece) : ¬ P.Center P.b := fun h => P.a_ne_b h.2.symm

lemma Augmentation.card_pieces (S : Augmentation G M) : S.J ≤ M := by
  have hb : ∀ j, (S.piece j).Corner (S.piece j).b := fun j => Or.inr (Or.inl rfl)
  have := card_le_card_of_injOn (s := (univ : Finset (Fin S.J))) (t := S.Q)
    (fun j => S.emb j (S.piece j).b) (fun j _ => (S.corner j _).2 (hb j)) (by
      intro j _ k _ e
      by_contra hjk
      rcases S.share j k hjk _ _ (hb j) (hb k) e with h | h
      · exact (S.piece j).b_not_center h.1
      · exact (S.piece k).b_not_center h.1)
  rw [card_univ, Fintype.card_fin] at this
  exact this.trans S.card

/-- A crossed ladder in the type-I graph of a piece gives one with a third of the columns in `G`. -/
lemma Augmentation.model (S : Augmentation G M) (hG : G.Connected) {m : ℕ} (hm : 2 ≤ m) (j : Fin S.J)
    (h : HasModel (S.piece j).graph (XL (3 * m))) : HasModel G (XL m) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨r, hr, r1, r2⟩ : ∃ r < 3, r ≠ (φ (S.piece j).a).1.val / m ∧ r ≠ (φ (S.piece j).c).1.val / m := by
    generalize (φ (S.piece j).a).1.val / m = p
    generalize (φ (S.piece j).c).1.val / m = q
    by_cases h0 : 0 ≠ p ∧ 0 ≠ q
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : 1 ≠ p ∧ 1 ≠ q
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, by omega, by omega⟩
  have hrm : r * m + m ≤ 3 * m := by
    have : (r + 1) * m ≤ 3 * m := Nat.mul_le_mul_right _ (by omega)
    rwa [Nat.succ_mul] at this
  -- the columns of block `r`
  let up : Fin m × Bool → Fin (3 * m) × Bool := fun k => (⟨r * m + k.1.val, by omega⟩, k.2)
  have up_inj : ∀ k l, up k = up l → k = l := by
    intro k l e
    simp only [up, Prod.mk.injEq, Fin.mk.injEq, add_right_inj] at e
    exact Prod.ext (Fin.ext e.1) e.2
  have hdiv : ∀ k, (up k).1.val / m = r := by
    intro k
    show (r * m + k.1.val) / m = r
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.1.isLt, add_zero]
  have ha : ∀ x k, φ x = up k → x ≠ (S.piece j).a := by
    rintro x k e rfl
    exact r1 (by rw [e, hdiv])
  have hc : ∀ x k, φ x = up k → x ≠ (S.piece j).c := by
    rintro x k e rfl
    exact r2 (by rw [e, hdiv])
  have hadj : ∀ x y k l, φ x = up k → φ y = up l → (S.piece j).graph.Adj x y →
      G.Adj (S.emb j x) (S.emb j y) := by
    intro x y k l hx hy e
    refine (S.adj _ _).2 (Or.inr ⟨j, x, y, ?_, rfl, rfl⟩)
    unfold Piece.shape
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨e, fun hF => ?_⟩
    have hx1 := ha x k hx
    have hy1 := ha y l hy
    have hx2 := hc x k hx
    have hy2 := hc y l hy
    rcases (S.piece j).removed_sub hF with h | h
    · rw [Sym2.eq_iff] at h
      tauto
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
      tauto
  let f : V → Option (Fin m × Bool) := fun v =>
    if h : ∃ k x, S.emb j x = v ∧ φ x = up k then some h.choose else none
  have hf : ∀ v k, f v = some k ↔ ∃ x, S.emb j x = v ∧ φ x = up k := by
    intro v k
    by_cases h : ∃ k x, S.emb j x = v ∧ φ x = up k
    · have e : f v = some h.choose := dite_eq_left h
      obtain ⟨x, hx, hx'⟩ := h.choose_spec
      rw [e, Option.some_inj]
      constructor
      · rintro rfl
        exact ⟨x, hx, hx'⟩
      · rintro ⟨y, hy, hy'⟩
        obtain rfl := (S.emb j).injective (hx.trans hy.symm)
        exact up_inj _ _ (hx'.symm.trans hy')
    · have e : f v = none := dite_eq_right h
      rw [e]
      constructor
      · intro h'
        exact absurd h' (by simp)
      · rintro ⟨x, hx⟩
        exact absurd ⟨k, x, hx⟩ h
  have : Nonempty (Fin m × Bool) := ⟨(⟨0, by omega⟩, true)⟩
  refine extend hG _ f rfl (fun k u v hu hv => ?_) (fun k l e => ?_) (fun k => ?_)
  · obtain ⟨x, rfl, hx⟩ := (hf _ _).1 hu
    obtain ⟨y, rfl, hy⟩ := (hf _ _).1 hv
    obtain ⟨q, hq⟩ := hφ.conn x y (hx.trans hy.symm)
    rw [hx] at hq
    clear hx hy hu hv
    induction q with
    | nil => exact .refl
    | @cons x z y e q ih =>
      have h0 := hq ⟨(x, z), e⟩ (by simp)
      refine .head ⟨hadj x z k k h0.1 h0.2 e, (hf _ _).2 ⟨x, rfl, h0.1⟩, (hf _ _).2 ⟨z, rfl, h0.2⟩⟩ (ih ?_)
      intro d hd
      exact hq d (by rw [SimpleGraph.Walk.darts_cons]; exact List.mem_cons_of_mem _ hd)
  · have e' : (XL (3 * m)).Adj (up k) (up l) := by
      rcases e with e | e
      · left; show r * m + k.1.val + 1 = r * m + l.1.val; omega
      · right; show r * m + l.1.val + 1 = r * m + k.1.val; omega
    obtain ⟨x, y, hx, hy, hxy⟩ := hφ.adj _ _ e'
    exact ⟨S.emb j x, S.emb j y, (hf _ _).2 ⟨x, rfl, hx⟩, (hf _ _).2 ⟨y, rfl, hy⟩, hadj x y k l hx hy hxy⟩
  · obtain ⟨x, hx⟩ := hφ.surj (up k)
    exact ⟨S.emb j x, (hf _ _).2 ⟨x, rfl, hx⟩⟩

lemma Step.symm {W : Type*} {H : SimpleGraph W} {B : Finset W} {x y : W}
    (h : Relation.ReflTransGen (Step H B) x y) (hx : x ∈ B) :
    Relation.ReflTransGen (Step H B) y x ∧ y ∈ B := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | tail _ h ih => exact ⟨.head ⟨h.1.symm, ih.2⟩ ih.1, h.2⟩

/-- A connected set meets a piece in at most four components: each contains a corner, or there is only one. -/
lemma Augmentation.comps (S : Augmentation G M) (j : Fin S.J) {B : Finset V}
    (hB : ∀ x ∈ B, ∀ y ∈ B, Relation.ReflTransGen (Step G B) x y) :
    AtMostComponents (S.piece j).graph {x | S.emb j x ∈ B} 4 := by
  classical
  set D : Finset (Fin (S.piece j).n) := {x | S.emb j x ∈ B} with hD
  have mD : ∀ x, x ∈ D ↔ S.emb j x ∈ B := fun x => by simp [hD]
  let crn : Fin 4 → Fin (S.piece j).n :=
    ![(S.piece j).a, (S.piece j).b, (S.piece j).c, (S.piece j).d]
  have hcrn : ∀ x, (S.piece j).Corner x → ∃ k, crn k = x := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  -- follow a path until it meets a corner
  have key : ∀ x ∈ D, ∀ v, Relation.ReflTransGen (Step G B) (S.emb j x) v →
      (∃ y ∈ D, S.emb j y = v ∧ Relation.ReflTransGen (Step (S.piece j).graph D) x y) ∨
      ∃ k, crn k ∈ D ∧ Relation.ReflTransGen (Step (S.piece j).graph D) x (crn k) := by
    intro x hx v h
    induction h with
    | refl => exact Or.inl ⟨x, hx, rfl, .refl⟩
    | @tail u w _ h ih =>
      rcases ih with ⟨y, hy, rfl, p⟩ | h'
      · by_cases hc : (S.piece j).Corner y
        · obtain ⟨k, rfl⟩ := hcrn y hc
          exact Or.inr ⟨k, hy, p⟩
        · left
          have hQ : S.emb j y ∉ S.Q := fun h => hc ((S.corner j y).1 h)
          rcases (S.adj _ _).1 h.1 with e | ⟨i, s, t, e, h1, h2⟩
          · exact absurd (S.base_mem _ _ e).1 hQ
          · obtain rfl := S.disjoint j i y s h1.symm hQ
            obtain rfl := (S.emb j).injective h1
            subst h2
            unfold Piece.shape at e
            rw [SimpleGraph.deleteEdges_adj] at e
            exact ⟨t, (mD t).2 h.2, rfl, p.tail ⟨e.1, (mD t).2 h.2⟩⟩
      · exact Or.inr h'
  by_cases hk : ∃ k, crn k ∈ D
  · obtain ⟨k₀, hk₀⟩ := hk
    have : ∀ x : {x // x ∈ D}, ∃ k, crn k ∈ D ∧ Relation.ReflTransGen (Step (S.piece j).graph D) x.1 (crn k) := by
      rintro ⟨x, hx⟩
      rcases key x hx _ (hB _ ((mD x).1 hx) _ ((mD _).1 hk₀)) with ⟨y, _, e, p⟩ | h
      · obtain rfl := (S.emb j).injective e
        exact ⟨k₀, hk₀, p⟩
      · exact h
    choose c hc hc' using this
    refine ⟨c, fun x y e => (hc' x).trans ?_⟩
    rw [e]
    exact (Step.symm (hc' y) y.2).1
  · refine ⟨fun _ => 0, fun x y _ => ?_⟩
    rcases key x.1 x.2 _ (hB _ ((mD _).1 x.2) _ ((mD _).1 y.2)) with ⟨z, _, e, p⟩ | ⟨k, h, _⟩
    · obtain rfl := (S.emb j).injective e
      exact p
    · exact absurd ⟨k, h⟩ hk

/-- **Augmentations.** The bound: the order is `Q`, and then the inside of each piece along its cycle. -/
theorem augment_bound (S : Augmentation G M) (hG : G.Connected) {m : ℕ} (hm : 2 ≤ m)
    (hX : ¬ HasModel G (XL m)) : KLe G (M + M * (levels 8 (3 * m) + 5) + 2) := by
  classical
  let ins : Fin S.J → List V := fun j =>
    ((List.finRange (S.piece j).n).filter fun x => decide (S.emb j x ∉ S.Q)).map (S.emb j)
  have mins : ∀ j v, v ∈ ins j ↔ ∃ x, S.emb j x ∉ S.Q ∧ S.emb j x = v := fun j v => by
    simp [ins]
  refine ⟨S.Q.toList ++ (List.finRange S.J).flatMap ins, ?_, fun v => ?_, fun A hA => ?_⟩
  · refine List.Nodup.append (nodup_toList _) (List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩) ?_
    · exact ((List.nodup_finRange _).filter _).map (S.emb j).injective
    · refine (List.nodup_finRange S.J).imp fun {i j} hij v hi hj => ?_
      obtain ⟨x, hx, rfl⟩ := (mins _ _).1 hi
      obtain ⟨y, _, e⟩ := (mins _ _).1 hj
      exact hij (S.disjoint _ _ _ _ e.symm hx)
    · intro v hv hv'
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hv'
      obtain ⟨x, hx, rfl⟩ := (mins _ _).1 hj
      exact hx (mem_toList.1 hv)
  · rw [List.mem_append, mem_toList, List.mem_flatMap]
    by_cases hv : v ∈ S.Q
    · exact Or.inl hv
    · obtain ⟨j, x, rfl⟩ := (S.cover v).resolve_left hv
      exact Or.inr ⟨j, List.mem_finRange j, (mins _ _).2 ⟨x, hv, rfl⟩⟩
  · have h1 : ∀ j, lchg (· ∈ A) (ins j) ≤ levels 8 (3 * m) + 4 := by
      intro j
      have hq : AtMostComponents (S.piece j).graph ({x | S.emb j x ∈ A} : Finset _)ᶜ 4 := by
        have e : ({x | S.emb j x ∈ A} : Finset (Fin (S.piece j).n))ᶜ =
            ({x | S.emb j x ∈ Aᶜ} : Finset (Fin (S.piece j).n)) := by
          ext x; simp
        rw [e]
        exact S.comps j hA.right
      have h := typeOne_cross (S.piece j).three (S.piece j).typeOne (m := 3 * m) (by omega)
        (fun h => hX (S.model hG hm j h)) _ (S.comps j hA.left) hq
      have g := lchg_finRange ({x | S.emb j x ∈ A} : Finset (Fin (S.piece j).n))
      have e : lchg (· ∈ A) (ins j) ≤
          lchg (· ∈ ({x | S.emb j x ∈ A} : Finset (Fin (S.piece j).n))) (List.finRange (S.piece j).n) := by
        simp only [ins]
        rw [lchg_map]
        refine (lchg_filter _ _ _).trans (le_of_eq ?_)
        congr 1
        ext x
        simp
      exact e.trans (g.trans h)
    have h2 := lchg_flatMap (· ∈ A) ins _ (List.finRange S.J) h1
    rw [List.length_finRange] at h2
    have h3 := lchg_le_length (· ∈ A) S.Q.toList
    rw [length_toList] at h3
    have h4 := lchg_append (· ∈ A) ((List.finRange S.J).flatMap ins) S.Q.toList
    have h5 := crossings_le (S.Q.toList ++ (List.finRange S.J).flatMap ins) A
    have h6 : S.J * (levels 8 (3 * m) + 4 + 1) ≤ M * (levels 8 (3 * m) + 5) :=
      Nat.mul_le_mul_right _ S.card_pieces
    have h7 := S.card
    omega

/-- A connected augmentation of a graph on at most `M` vertices without a crossed ladder with `m` columns has a
cyclic order that crosses every bond a bounded number of times. -/
theorem augment_kLe : ∃ K : ℕ → ℕ → ℕ, ∀ (M m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), 2 ≤ m → G.Connected → Nonempty (Augmentation G M) → ¬ HasModel G (XL m) →
    KLe G (K M m) :=
  ⟨fun M m => M + M * (levels 8 (3 * m) + 5) + 2, fun _ _ _ _ _ _ hm hG ⟨S⟩ hX => augment_bound S hG hm hX⟩

end Pieces

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.augment_kLe
