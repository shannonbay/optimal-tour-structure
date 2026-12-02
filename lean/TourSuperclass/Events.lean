import TourSuperclass.Half
import TourSuperclass.Blocks
import TourSuperclass.Augment

/-!
Events between pairs of terminals (`open/edge_addition/DIRECT.md`, §0) and the chaining lemma: pieces glued in a
row with `t` Z-events give a `K_{2,t}` minor (`Row.k2`), and with `m − 1` X-events a crossed ladder `X_m`
(`Row.xl`).

The pieces are sets of vertices of one graph `S`; connected means `Cn`. A pair of terminals is a map
`Bool → V`, and a linkage joins `u s` to `w s` by two disjoint connected sets. A row whose linkages may be
swapped is straight after relabelling (`SRow.relabel`), and the events do not mind relabelling
(`ZEvent.relabel`, `XEvent.relabel`).
-/

open Finset

namespace TourSuperclass

namespace Universal

set_option linter.unusedSectionVars false

section Events

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V)

/-- Some edge joins `X` and `Y`. -/
def Touch (X Y : Finset V) : Prop := ∃ x ∈ X, ∃ y ∈ Y, S.Adj x y

/-- Two disjoint connected sets in `Q`: `P s` contains `u s` and `w s`. -/
structure Linked (Q : Finset V) (u w : Bool → V) (P : Bool → Finset V) : Prop where
  sub : ∀ s, P s ⊆ Q
  cn : ∀ s, Cn S (P s)
  disj : Disjoint (P true) (P false)
  left : ∀ s, u s ∈ P s
  right : ∀ s, w s ∈ P s

/-- A Z-event in `Q`: a linkage `P` and a connected set `Z` in `Q`, off `P`, that touches both its sets. -/
structure ZEvent (Q : Finset V) (u w : Bool → V) (P : Bool → Finset V) (Z : Finset V) : Prop where
  link : Linked S Q u w P
  sub : Z ⊆ Q
  cn : Cn S Z
  off : ∀ s, Disjoint Z (P s)
  touch : ∀ s, Touch S Z (P s)

/-- An X-event in `Q`: four disjoint connected sets `L s ∋ u s` and `R s ∋ w s`, each `L s` touching each
`R s'`. The four terminals are then different. -/
structure XEvent (Q : Finset V) (u w : Bool → V) (L R : Bool → Finset V) : Prop where
  subL : ∀ s, L s ⊆ Q
  subR : ∀ s, R s ⊆ Q
  cnL : ∀ s, Cn S (L s)
  cnR : ∀ s, Cn S (R s)
  memL : ∀ s, u s ∈ L s
  memR : ∀ s, w s ∈ R s
  disjL : Disjoint (L true) (L false)
  disjR : Disjoint (R true) (R false)
  disjLR : ∀ s s', Disjoint (L s) (R s')
  touch : ∀ s s', Touch S (L s) (R s')

/-- Pieces `Q p`, `p < l`, glued in a row. Piece `p` has the terminals `tm p` on its left and `tm (p + 1)` on
its right, joined by the linkage `P p`. Consecutive pieces meet only in terminals; a vertex in two pieces is in
every piece between them. -/
structure Row (l : ℕ) (Q : ℕ → Finset V) (tm : ℕ → Bool → V) (P : ℕ → Bool → Finset V) : Prop where
  link : ∀ p < l, Linked S (Q p) (tm p) (tm (p + 1)) (P p)
  meet : ∀ p x, p + 1 < l → x ∈ Q p → x ∈ Q (p + 1) → ∃ s, x = tm (p + 1) s
  contig : ∀ p k p' x, p ≤ k → k ≤ p' → p' < l → x ∈ Q p → x ∈ Q p' → x ∈ Q k

variable {S}

/-! ### Basic facts -/

lemma Touch.symm {X Y : Finset V} (h : Touch S X Y) : Touch S Y X := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, hy, x, hx, h.symm⟩

lemma Touch.mono {X Y X' Y' : Finset V} (h : Touch S X Y) (hX : X ⊆ X') (hY : Y ⊆ Y') : Touch S X' Y' := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hX hx, y, hY hy, h⟩

/-- Two connected sets with a common vertex have a connected union. -/
lemma Cn.union {A B : Finset V} (hA : Cn S A) (hB : Cn S B) {v : V} (hvA : v ∈ A) (hvB : v ∈ B) :
    Cn S (A ∪ B) := by
  refine Cn.extend hA subset_union_left fun x hx => ?_
  rcases mem_union.1 hx with h | h
  · exact ⟨x, h, .refl⟩
  · exact ⟨v, hvA, Step.mono subset_union_right (hB x h v hvB)⟩

lemma Linked.uniq {Q : Finset V} {u w : Bool → V} {P : Bool → Finset V} (h : Linked S Q u w P) {s s' : Bool}
    {x : V} (hs : x ∈ P s) (hs' : x ∈ P s') : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact (disjoint_left.1 h.disj hs' hs).elim
  · exact (disjoint_left.1 h.disj hs hs').elim
  · rfl

lemma XEvent.uniqL {Q : Finset V} {u w : Bool → V} {L R : Bool → Finset V} (h : XEvent S Q u w L R)
    {s s' : Bool} {x : V} (hs : x ∈ L s) (hs' : x ∈ L s') : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact (disjoint_left.1 h.disjL hs' hs).elim
  · exact (disjoint_left.1 h.disjL hs hs').elim
  · rfl

lemma XEvent.uniqR {Q : Finset V} {u w : Bool → V} {L R : Bool → Finset V} (h : XEvent S Q u w L R)
    {s s' : Bool} {x : V} (hs : x ∈ R s) (hs' : x ∈ R s') : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact (disjoint_left.1 h.disjR hs' hs).elim
  · exact (disjoint_left.1 h.disjR hs hs').elim
  · rfl

/-- Renaming the sides of both pairs by `xor f` keeps a linkage. -/
lemma Linked.relabel {Q : Finset V} {u w : Bool → V} {P : Bool → Finset V} (h : Linked S Q u w P) (f : Bool) :
    Linked S Q (fun s => u (xor f s)) (fun s => w (xor f s)) (fun s => P (xor f s)) := by
  refine ⟨fun _ => h.sub _, fun _ => h.cn _, ?_, fun _ => h.left _, fun _ => h.right _⟩
  cases f
  · exact h.disj
  · exact h.disj.symm

/-- Renaming the sides of both pairs by `xor f` keeps a Z-event. -/
lemma ZEvent.relabel {Q Z : Finset V} {u w : Bool → V} {P : Bool → Finset V} (h : ZEvent S Q u w P Z)
    (f : Bool) : ZEvent S Q (fun s => u (xor f s)) (fun s => w (xor f s)) (fun s => P (xor f s)) Z :=
  ⟨h.link.relabel f, h.sub, h.cn, fun _ => h.off _, fun _ => h.touch _⟩

/-- Renaming the sides of the left pair by `xor f` and of the right pair by `xor g` keeps an X-event. -/
lemma XEvent.relabel {Q : Finset V} {u w : Bool → V} {L R : Bool → Finset V} (h : XEvent S Q u w L R)
    (f g : Bool) : XEvent S Q (fun s => u (xor f s)) (fun s => w (xor g s)) (fun s => L (xor f s))
      (fun s => R (xor g s)) := by
  refine ⟨fun _ => h.subL _, fun _ => h.subR _, fun _ => h.cnL _, fun _ => h.cnR _, fun _ => h.memL _,
    fun _ => h.memR _, ?_, ?_, fun _ _ => h.disjLR _ _, fun _ _ => h.touch _ _⟩
  · cases f
    · exact h.disjL
    · exact h.disjL.symm
  · cases g
    · exact h.disjR
    · exact h.disjR.symm

/-! ### Models from sets -/

lemma fstep_of_steps {K : Type*} {f : V → Option K} {k : K} {A : Finset V} (hA : ∀ v ∈ A, f v = some k)
    {x y : V} (h : Relation.ReflTransGen (Step S A) x y) (hx : x ∈ A) :
    Relation.ReflTransGen (FStep S f k) x y := by
  induction h with
  | refl => exact .refl
  | @tail b c hb hbc ih => exact ih.tail ⟨hbc.1, hA b (Step.symm_gen hb hx).2, hA c hbc.2⟩

/-- Disjoint nonempty connected sets, one for each vertex of `H`, that touch along the edges of `H`, give a
minor `H` of a connected graph. They need not cover the graph. -/
theorem hasModel_of_sets {K : Type*} [Nonempty K] {H : SimpleGraph K} (hS : S.Connected) (F : K → Finset V)
    (disj : ∀ k k', k ≠ k' → Disjoint (F k) (F k')) (cn : ∀ k, Cn S (F k)) (ne : ∀ k, (F k).Nonempty)
    (adj : ∀ k k', H.Adj k k' → Touch S (F k) (F k')) : HasModel S H := by
  classical
  let f : V → Option K := fun v => if h : ∃ k, v ∈ F k then some h.choose else none
  have hf : ∀ v k, f v = some k ↔ v ∈ F k := by
    intro v k
    by_cases h : ∃ k, v ∈ F k
    · have e : f v = some h.choose := dite_eq_left h
      rw [e, Option.some_inj]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hv
        by_contra hne
        exact disjoint_left.1 (disj _ _ hne) h.choose_spec hv
    · have e : f v = none := dite_eq_right h
      rw [e]
      exact ⟨fun h' => absurd h' (by simp), fun hv => absurd ⟨k, hv⟩ h⟩
  refine extend hS _ f rfl (fun k u v hu hv => ?_) (fun k l e => ?_) (fun k => ?_)
  · rw [hf] at hu hv
    exact fstep_of_steps (fun w hw => (hf w k).2 hw) (cn k u hu v hv) hu
  · obtain ⟨x, hx, y, hy, h⟩ := adj k l e
    exact ⟨x, y, (hf x k).2 hx, (hf y l).2 hy, h⟩
  · obtain ⟨x, hx⟩ := ne k
    exact ⟨x, (hf x k).2 hx⟩

/-! ### Rows -/

variable {l : ℕ} {Q : ℕ → Finset V} {tm : ℕ → Bool → V} {P : ℕ → Bool → Finset V}

/-- A vertex in pieces `p < p'` is a right terminal of piece `p`. -/
lemma Row.next (hR : Row S l Q tm P) {p p' : ℕ} {x : V} (hpp : p < p') (hp' : p' < l) (hx : x ∈ Q p)
    (hx' : x ∈ Q p') : ∃ s, x = tm (p + 1) s :=
  hR.meet p x (by omega) hx (hR.contig p (p + 1) p' x (by omega) hpp hp' hx hx')

/-- A vertex in pieces `p < p'` is a left terminal of piece `p'`. -/
lemma Row.prev (hR : Row S l Q tm P) {p p' : ℕ} {x : V} (hpp : p < p') (hp' : p' < l) (hx : x ∈ Q p)
    (hx' : x ∈ Q p') : ∃ s, x = tm p' s := by
  obtain ⟨q, rfl⟩ : ∃ q, p' = q + 1 := ⟨p' - 1, by omega⟩
  exact hR.meet q x hp' (hR.contig p q (q + 1) x (by omega) (by omega) hp' hx hx') hx'

/-- A terminal keeps its side further along the row. -/
lemma Row.side_lt (hR : Row S l Q tm P) (d : ℕ) : ∀ {k : ℕ} {s s' : Bool}, k + d + 1 ≤ l →
    tm k s = tm (k + d + 1) s' → s = s' := by
  induction d with
  | zero =>
    intro k s s' hk h
    have hl := hR.link k (by omega)
    exact hl.uniq (hl.left s) (by rw [h]; exact hl.right s')
  | succ d ih =>
    intro k s s' hk h
    have hl := hR.link k (by omega)
    rw [show k + (d + 1) + 1 = k + d + 1 + 1 by omega] at h
    have hx : tm k s ∈ Q (k + d + 1) := by
      rw [h]; exact (hR.link (k + d + 1) (by omega)).sub s' ((hR.link (k + d + 1) (by omega)).right s')
    have h0 : tm k s ∈ Q k := hl.sub s (hl.left s)
    have h1 : tm k s ∈ Q (k + 1) := hR.contig k (k + 1) (k + d + 1) _ (by omega) (by omega) (by omega) h0 hx
    obtain ⟨b, hb⟩ := hR.meet k _ (by omega) h0 h1
    have hsb : s = b := hl.uniq (hl.left s) (by rw [hb]; exact hl.right b)
    subst hsb
    exact ih (k := k + 1) (by omega) (by rw [← hb, h, show k + 1 + d + 1 = k + d + 1 + 1 by omega])

/-- No vertex is a terminal of both sides. -/
lemma Row.side (hR : Row S l Q tm P) {k k' : ℕ} {s s' : Bool} (hk : k ≤ k') (hk' : k' < l)
    (h : tm k s = tm k' s') : s = s' := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · have hl := hR.link k hk'
    exact hl.uniq (hl.left s) (by rw [h]; exact hl.left s')
  · obtain ⟨d, rfl⟩ : ∃ d, k' = k + d + 1 := ⟨k' - k - 1, by omega⟩
    exact hR.side_lt d (by omega) h

/-- The linkages of two pieces meet only on the same side. -/
lemma Row.strand (hR : Row S l Q tm P) {p p' : ℕ} {s s' : Bool} {x : V} (hpp : p < p') (hp' : p' < l)
    (hx : x ∈ P p s) (hx' : x ∈ P p' s') : s = s' := by
  have hl := hR.link p (by omega)
  have hl' := hR.link p' hp'
  obtain ⟨a, ha⟩ := hR.next hpp hp' (hl.sub s hx) (hl'.sub s' hx')
  obtain ⟨b, hb⟩ := hR.prev hpp hp' (hl.sub s hx) (hl'.sub s' hx')
  have h1 : s = a := hl.uniq hx (ha ▸ hl.right a)
  have h2 : s' = b := hl'.uniq hx' (hb ▸ hl'.left b)
  have h3 : a = b := hR.side (by omega) hp' (ha.symm.trans hb)
  rw [h1, h2, h3]

/-- The linkage of the first `k` pieces on one side is connected. -/
lemma Row.hub_cn (hR : Row S l Q tm P) (s : Bool) :
    ∀ k, k ≤ l → 0 < k → Cn S ((range k).biUnion fun p => P p s)
  | 0, _, h => absurd h (lt_irrefl 0)
  | 1, h, _ => by simpa using (hR.link 0 (by omega)).cn s
  | k + 2, h, _ => by
    rw [range_add_one, biUnion_insert, union_comm]
    exact Cn.union (hR.hub_cn s (k + 1) (by omega) (by omega)) ((hR.link (k + 1) (by omega)).cn s)
      (mem_biUnion.2 ⟨k, by simp, (hR.link k (by omega)).right s⟩) ((hR.link (k + 1) (by omega)).left s)

/-- **Chaining, Z-events.** `t` Z-events in different pieces of a row give a `K_{2,t}` minor: the hubs are
the two sides of the linkage. -/
theorem Row.k2 (hS : S.Connected) (hR : Row S l Q tm P) (hl : 0 < l) {t : ℕ} (e : Fin t → ℕ)
    (he : Function.Injective e) (hel : ∀ c, e c < l) (Z : Fin t → Finset V)
    (hZ : ∀ c, ZEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (P (e c)) (Z c)) : HasModel S (K2 t) := by
  classical
  have offP : ∀ c p s x, p < l → x ∈ Z c → x ∈ P p s → False := by
    intro c p s x hp hx hxp
    have hlc := (hZ c).link
    rcases lt_trichotomy p (e c) with h | h | h
    · obtain ⟨a, rfl⟩ := hR.prev h (hel c) ((hR.link p hp).sub s hxp) ((hZ c).sub hx)
      exact disjoint_left.1 ((hZ c).off a) hx (hlc.left a)
    · subst h
      exact disjoint_left.1 ((hZ c).off s) hx hxp
    · obtain ⟨a, rfl⟩ := hR.next h hp ((hZ c).sub hx) ((hR.link p hp).sub s hxp)
      exact disjoint_left.1 ((hZ c).off a) hx (hlc.right a)
  have offZ : ∀ c c' x, e c < e c' → x ∈ Z c → x ∈ Z c' → False := by
    intro c c' x h hx hx'
    obtain ⟨a, rfl⟩ := hR.next h (hel c') ((hZ c).sub hx) ((hZ c').sub hx')
    exact offP c (e c) a _ (hel c) hx ((hZ c).link.right a)
  have hubP : ∀ p s, p < l → P p s ⊆ (range l).biUnion fun p => P p s :=
    fun p s hp => subset_biUnion_of_mem (fun p => P p s) (mem_range.2 hp)
  refine hasModel_of_sets hS (Sum.elim Z fun s => (range l).biUnion fun p => P p s) ?_ ?_ ?_ ?_
  · rintro (c | s) (c' | s') hne <;> rw [disjoint_left] <;> intro x hx hx' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, mem_biUnion, mem_range] at hx hx'
    · have hcc : c ≠ c' := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne (he.ne hcc) with h | h
      · exact offZ c c' x h hx hx'
      · exact offZ c' c x h hx' hx
    · obtain ⟨p, hp, hxp⟩ := hx'
      exact offP c p s' x hp hx hxp
    · obtain ⟨p, hp, hxp⟩ := hx
      exact offP c' p s x hp hx' hxp
    · have hss : s ≠ s' := fun h => hne (by rw [h])
      obtain ⟨p, hp, hxp⟩ := hx
      obtain ⟨p', hp', hxp'⟩ := hx'
      rcases lt_trichotomy p p' with h | rfl | h
      · exact hss (hR.strand h hp' hxp hxp')
      · exact hss ((hR.link p hp).uniq hxp hxp')
      · exact hss (hR.strand h hp hxp' hxp).symm
  · rintro (c | s)
    · exact (hZ c).cn
    · exact hR.hub_cn s l le_rfl hl
  · rintro (c | s)
    · obtain ⟨x, hx, _⟩ := (hZ c).touch true
      exact ⟨x, hx⟩
    · exact ⟨tm 0 s, hubP 0 s hl ((hR.link 0 hl).left s)⟩
  · rintro (c | s) (c' | s') h <;> simp [K2] at h
    · exact ((hZ c).touch s').mono subset_rfl (hubP _ s' (hel c))
    · exact (((hZ c').touch s).mono subset_rfl (hubP _ s (hel c'))).symm

/-! ### Chaining X-events -/

/-- `x` is in the part of column `j`, side `s`, of the crossed ladder that lies in piece `p`: the left sets of
event `j + 1`, the right sets of event `j`, and the linkage between them. Events are numbered `1, …, n` and
event `c` is in piece `e c`. -/
def InCol (n : ℕ) (e : ℕ → ℕ) (L R P : ℕ → Bool → Finset V) (j : ℕ) (s : Bool) (p : ℕ) (x : V) : Prop :=
  (j + 1 ≤ n ∧ p = e (j + 1) ∧ x ∈ L (j + 1) s) ∨ (1 ≤ j ∧ j ≤ n ∧ p = e j ∧ x ∈ R j s) ∨
    (1 ≤ j ∧ j + 1 ≤ n ∧ e j < p ∧ p < e (j + 1) ∧ x ∈ P p s)

variable {n : ℕ} {e : ℕ → ℕ} {L R : ℕ → Bool → Finset V}

lemma inCol_mem (hR : Row S l Q tm P) (he : StrictMono e) (hel : e n < l)
    (hX : ∀ c, 1 ≤ c → c ≤ n → XEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (L c) (R c))
    {j : ℕ} {s : Bool} {p : ℕ} {x : V} (h : InCol n e L R P j s p x) : x ∈ Q p ∧ p ≤ e n := by
  rcases h with ⟨h1, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨(hX (j + 1) (by omega) h1).subL s h3, he.monotone h1⟩
  · exact ⟨(hX j h1 h2).subR s h3, he.monotone h2⟩
  · have : e (j + 1) ≤ e n := he.monotone h2
    exact ⟨(hR.link p (by omega)).sub s h5, by omega⟩

lemma inCol_step (hR : Row S l Q tm P) (he : StrictMono e) (hel : e n < l)
    (hX : ∀ c, 1 ≤ c → c ≤ n → XEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (L c) (R c))
    {j : ℕ} {s : Bool} {p : ℕ} {x : V} (h : InCol n e L R P j s p x) (hx : x ∈ Q (p + 1))
    (hp : p + 1 ≤ e n) : InCol n e L R P j s (p + 1) x := by
  obtain ⟨a, rfl⟩ := hR.meet p x (by omega) (inCol_mem hR he hel hX h).1 hx
  have go : 1 ≤ j → j + 1 ≤ n → e j ≤ p → p < e (j + 1) → s = a →
      InCol n e L R P j s (p + 1) (tm (p + 1) a) := by
    intro h1 h2 h3 h4 hsa
    subst hsa
    have hjn : e (j + 1) ≤ e n := he.monotone h2
    rcases Nat.lt_or_ge (p + 1) (e (j + 1)) with h5 | h5
    · exact Or.inr (Or.inr ⟨h1, h2, by omega, h5, (hR.link (p + 1) (by omega)).left s⟩)
    · have h6 : p + 1 = e (j + 1) := by omega
      refine Or.inl ⟨h2, h6, ?_⟩
      rw [h6]
      exact (hX (j + 1) (by omega) h2).memL s
  rcases h with ⟨h1, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have hx := hX (j + 1) (by omega) h1
    exact absurd (hx.memR a) (disjoint_left.1 (hx.disjLR s a) h3)
  · have hj : j < n := by
      by_contra hj
      have : e n ≤ e j := he.monotone (by omega)
      omega
    exact go h1 (by omega) le_rfl (he (by omega)) ((hX j h1 h2).uniqR h3 ((hX j h1 h2).memR a))
  · exact go h1 h2 h3.le h4 ((hR.link p (by have := he.monotone h2; omega)).uniq h5
      ((hR.link p (by have := he.monotone h2; omega)).right a))

lemma inCol_far (hR : Row S l Q tm P) (he : StrictMono e) (hel : e n < l)
    (hX : ∀ c, 1 ≤ c → c ≤ n → XEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (L c) (R c))
    {j : ℕ} {s : Bool} {p : ℕ} {x : V} (h : InCol n e L R P j s p x) :
    ∀ d, x ∈ Q (p + d) → p + d ≤ e n → InCol n e L R P j s (p + d) x := by
  intro d
  induction d with
  | zero => exact fun _ _ => h
  | succ d ih =>
    intro hx hp
    have hx' : x ∈ Q (p + d) :=
      hR.contig p (p + d) (p + d + 1) x (by omega) (by omega) (by omega) (inCol_mem hR he hel hX h).1 hx
    exact inCol_step hR he hel hX (ih hx' (by omega)) hx hp

lemma inCol_uniq (hR : Row S l Q tm P) (he : StrictMono e) (hel : e n < l)
    (hX : ∀ c, 1 ≤ c → c ≤ n → XEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (L c) (R c))
    {j j' : ℕ} {s s' : Bool} {p : ℕ} {x : V} (h : InCol n e L R P j s p x) (h' : InCol n e L R P j' s' p x) :
    j = j' ∧ s = s' := by
  have lt := fun a b => (he.lt_iff_lt (a := a) (b := b))
  rcases h with ⟨h1, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ <;>
    rcases h' with ⟨h1', hp', h3'⟩ | ⟨h1', h2', hp', h3'⟩ | ⟨h1', h2', h3', h4', h5'⟩
  · have := he.injective hp'
    have hj : j = j' := by omega
    subst hj
    exact ⟨rfl, (hX (j + 1) (by omega) h1).uniqL h3 h3'⟩
  · have := he.injective hp'
    have hj : j' = j + 1 := by omega
    subst hj
    exact absurd h3' (disjoint_left.1 ((hX (j + 1) (by omega) h1).disjLR s s') h3)
  · have := (lt _ _).1 h3'
    have := (lt _ _).1 h4'
    omega
  · have := he.injective hp'
    have hj : j = j' + 1 := by omega
    subst hj
    exact absurd h3 (disjoint_left.1 ((hX (j' + 1) (by omega) h1').disjLR s' s) h3')
  · have hj : j = j' := he.injective hp'
    subst hj
    exact ⟨rfl, (hX j h1 h2).uniqR h3 h3'⟩
  · have := (lt _ _).1 h3'
    have := (lt _ _).1 h4'
    omega
  · subst hp'
    have := (lt _ _).1 h3
    have := (lt _ _).1 h4
    omega
  · subst hp'
    have := (lt _ _).1 h3
    have := (lt _ _).1 h4
    omega
  · have := (lt _ _).1 (h3.trans h4')
    have := (lt _ _).1 (h3'.trans h4)
    have hj : j = j' := by omega
    subst hj
    have : e (j + 1) ≤ e n := he.monotone h2
    exact ⟨rfl, (hR.link p (by omega)).uniq h5 h5'⟩

/-- **Chaining, X-events.** X-events `1, …, n` in pieces `e 1 < … < e n` of a row give a crossed ladder with
`n + 1` columns. Column `j` is made of the left sets of event `j + 1`, the right sets of event `j`, and the
linkage between them. -/
theorem Row.xl (hS : S.Connected) (hR : Row S l Q tm P) (hn : 1 ≤ n) (he : StrictMono e) (hel : e n < l)
    (hX : ∀ c, 1 ≤ c → c ≤ n → XEvent S (Q (e c)) (tm (e c)) (tm (e c + 1)) (L c) (R c)) :
    HasModel S (XL (n + 1)) := by
  classical
  have : Nonempty (Fin (n + 1) × Bool) := ⟨(0, true)⟩
  let col : ℕ → Bool → Finset V := fun j s => univ.filter fun x => ∃ p, InCol n e L R P j s p x
  have mem_col : ∀ j s x, x ∈ col j s ↔ ∃ p, InCol n e L R P j s p x := fun j s x => by simp [col]
  have colL : ∀ j s, j + 1 ≤ n → L (j + 1) s ⊆ col j s :=
    fun j s h x hx => (mem_col _ _ _).2 ⟨_, Or.inl ⟨h, rfl, hx⟩⟩
  have colR : ∀ j s, 1 ≤ j → j ≤ n → R j s ⊆ col j s :=
    fun j s h1 h2 x hx => (mem_col _ _ _).2 ⟨_, Or.inr (Or.inl ⟨h1, h2, rfl, hx⟩)⟩
  have colP : ∀ j s p, 1 ≤ j → j + 1 ≤ n → e j < p → p < e (j + 1) → P p s ⊆ col j s :=
    fun j s p h1 h2 h3 h4 x hx => (mem_col _ _ _).2 ⟨p, Or.inr (Or.inr ⟨h1, h2, h3, h4, hx⟩)⟩
  refine hasModel_of_sets hS (fun k => col k.1.val k.2) ?_ ?_ ?_ ?_
  · rintro ⟨j, s⟩ ⟨j', s'⟩ hne
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp⟩ := (mem_col _ _ _).1 hx
    obtain ⟨p', hp'⟩ := (mem_col _ _ _).1 hx'
    have key : ∀ {j j' : ℕ} {s s' : Bool} {p p' : ℕ}, InCol n e L R P j s p x → InCol n e L R P j' s' p' x →
        p ≤ p' → j = j' ∧ s = s' := by
      intro j j' s s' p p' h h' hle
      have m' := inCol_mem hR he hel hX h'
      have := inCol_far hR he hel hX h (p' - p) (by rw [Nat.add_sub_cancel' hle]; exact m'.1)
        (by rw [Nat.add_sub_cancel' hle]; exact m'.2)
      rw [Nat.add_sub_cancel' hle] at this
      exact inCol_uniq hR he hel hX this h'
    rcases le_total p p' with hle | hle
    · obtain ⟨h1, h2⟩ := key hp hp' hle
      exact hne (Prod.ext (Fin.ext h1) h2)
    · obtain ⟨h1, h2⟩ := key hp' hp hle
      exact hne (Prod.ext (Fin.ext h1.symm) h2.symm)
  · rintro ⟨⟨j, hj⟩, s⟩
    show Cn S (col j s)
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · refine Cn.extend ((hX 1 le_rfl hn).cnL s) (colL 0 s hn) fun x hx => ?_
      obtain ⟨p, hp⟩ := (mem_col _ _ _).1 hx
      rcases hp with ⟨_, _, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨x, h3, .refl⟩
      · omega
      · omega
    have h2 : j ≤ n := by omega
    -- the right terminals of the linkage reach the right sets of event `j`
    have reach : ∀ d, j + 1 ≤ n → e j + 1 + d ≤ e (j + 1) →
        Relation.ReflTransGen (Step S (col j s)) (tm (e j + 1 + d) s) (tm (e j + 1) s) := by
      intro d
      induction d with
      | zero => exact fun _ _ => .refl
      | succ d ih =>
        intro hjn hd
        have hq : e (j + 1) ≤ e n := he.monotone hjn
        have hlq := hR.link (e j + 1 + d) (by omega)
        refine Relation.ReflTransGen.trans ?_ (ih hjn (by omega))
        exact Step.mono (colP j s _ h1 hjn (by omega) (by omega))
          (hlq.cn s _ (hlq.right s) _ (hlq.left s))
    refine Cn.extend ((hX j h1 h2).cnR s) (colR j s h1 h2) fun x hx => ?_
    obtain ⟨p, hp⟩ := (mem_col _ _ _).1 hx
    have hej := (hX j h1 h2).memR s
    rcases hp with ⟨h1', rfl, h3⟩ | ⟨_, _, rfl, h3⟩ | ⟨_, h2', h3, h4, h5⟩
    · have hlt : e j < e (j + 1) := he (by omega)
      have r := reach (e (j + 1) - e j - 1) h1' (by omega)
      rw [show e j + 1 + (e (j + 1) - e j - 1) = e (j + 1) by omega] at r
      have hx := hX (j + 1) (by omega) h1'
      exact ⟨_, hej, (Step.mono (colL j s h1') (hx.cnL s x h3 _ (hx.memL s))).trans r⟩
    · exact ⟨x, h3, .refl⟩
    · have r := reach (p - e j - 1) h2' (by omega)
      rw [show e j + 1 + (p - e j - 1) = p by omega] at r
      have : e (j + 1) ≤ e n := he.monotone h2'
      have hlp := hR.link p (by omega)
      exact ⟨_, hej, (Step.mono (colP j s p h1 h2' h3 h4) (hlp.cn s x h5 _ (hlp.left s))).trans r⟩
  · rintro ⟨⟨j, hj⟩, s⟩
    show (col j s).Nonempty
    rcases Nat.lt_or_ge j n with h | h
    · exact ⟨_, colL j s h ((hX (j + 1) (by omega) h).memL s)⟩
    · exact ⟨_, colR j s (by omega) (by omega) ((hX j (by omega) (by omega)).memR s)⟩
  · rintro ⟨⟨j, hj⟩, s⟩ ⟨⟨j', hj'⟩, s'⟩ h
    simp only [XL] at h
    show Touch S (col j s) (col j' s')
    rcases h with h | h
    · subst h
      exact ((hX (j + 1) (by omega) (by omega)).touch s s').mono (colL j s (by omega))
        (colR _ s' (by omega) (by omega))
    · subst h
      exact (((hX (j' + 1) (by omega) (by omega)).touch s' s).mono (colL j' s' (by omega))
        (colR _ s (by omega) (by omega))).symm

/-! ### Swapped linkages -/

variable (S) in
/-- A row in which the linkage of piece `p` is swapped if `σ p`: `P p s` joins `tm p s` to
`tm (p + 1) (xor (σ p) s)`. -/
structure SRow (l : ℕ) (Q : ℕ → Finset V) (tm : ℕ → Bool → V) (σ : ℕ → Bool) (P : ℕ → Bool → Finset V) :
    Prop where
  link : ∀ p < l, Linked S (Q p) (tm p) (fun s => tm (p + 1) (xor (σ p) s)) (P p)
  meet : ∀ p x, p + 1 < l → x ∈ Q p → x ∈ Q (p + 1) → ∃ s, x = tm (p + 1) s
  contig : ∀ p k p' x, p ≤ k → k ≤ p' → p' < l → x ∈ Q p → x ∈ Q p' → x ∈ Q k

/-- Whether the names at cut `p` are swapped by the relabelling. -/
def flips (σ : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | p + 1 => xor (flips σ p) (σ p)

/-- Relabelling the terminals makes all linkages straight. -/
theorem SRow.relabel {σ : ℕ → Bool} (h : SRow S l Q tm σ P) :
    Row S l Q (fun p s => tm p (xor (flips σ p) s)) (fun p s => P p (xor (flips σ p) s)) where
  link p hp := by
    have hl := h.link p hp
    refine ⟨fun _ => hl.sub _, fun _ => hl.cn _, ?_, fun _ => hl.left _, fun s => ?_⟩
    · cases flips σ p
      · exact hl.disj
      · exact hl.disj.symm
    · have e : ∀ a b c : Bool, xor (xor a b) c = xor b (xor a c) := by decide
      show tm (p + 1) (xor (xor (flips σ p) (σ p)) s) ∈ P p (xor (flips σ p) s)
      rw [e]
      exact hl.right _
  meet p x hp h1 h2 := by
    obtain ⟨s, rfl⟩ := h.meet p x hp h1 h2
    have e : ∀ a c : Bool, xor a (xor a c) = c := by decide
    exact ⟨xor (flips σ (p + 1)) s, by rw [e]⟩
  contig := h.contig

end Events

/-! ### The Core Lemma -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}

variable (S) in
/-- Some Z-event in `Q` between `u` and `w`. -/
def HasZ (Q : Finset V) (u w : Bool → V) : Prop := ∃ P Z, ZEvent S Q u w P Z

variable (S) in
/-- Some X-event in `Q` between `u` and `w`. -/
def HasX (Q : Finset V) (u w : Bool → V) : Prop := ∃ L R, XEvent S Q u w L R

lemma HasZ.flip {Q : Finset V} {u w : Bool → V} (h : HasZ S Q (fun s => u (!s)) (fun s => w (!s))) :
    HasZ S Q u w := by
  obtain ⟨P, Z, h⟩ := h
  have e : ∀ s, (!(xor true s)) = s := by decide
  have := h.relabel true
  simp only [e] at this
  exact ⟨_, _, this⟩

lemma HasX.flip {Q : Finset V} {u w : Bool → V} (h : HasX S Q (fun s => u (!s)) (fun s => w (!s))) :
    HasX S Q u w := by
  obtain ⟨L, R, h⟩ := h
  have e : ∀ s, (!(xor true s)) = s := by decide
  have := h.relabel true true
  simp only [e] at this
  exact ⟨_, _, this⟩

variable (S) in
/-- `π 0, …, π n` is a path. -/
structure IsPath (π : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ i j, i ≤ n → j ≤ n → π i = π j → i = j
  adj : ∀ i, i < n → S.Adj (π i) (π (i + 1))

/-- The vertices `π i, …, π j`. -/
def seg (π : ℕ → V) (i j : ℕ) : Finset V := (Icc i j).image π

lemma mem_seg {π : ℕ → V} {i j : ℕ} {x : V} : x ∈ seg π i j ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ π k = x := by
  simp [seg, and_assoc]

lemma mem_seg_of {π : ℕ → V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) : π k ∈ seg π i j :=
  mem_seg.2 ⟨k, h1, h2, rfl⟩

lemma seg_mono {π : ℕ → V} {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') : seg π i j ⊆ seg π i' j' := by
  intro x hx
  obtain ⟨k, h1, h2, rfl⟩ := mem_seg.1 hx
  exact mem_seg_of (by omega) (by omega)

lemma cn_singleton (r : V) : Cn S {r} := by
  intro x hx y hy
  rw [mem_singleton] at hx hy
  subst hx hy
  exact .refl

lemma Cn.root {A : Finset V} {r : V} (hr : r ∈ A) (h : ∀ x ∈ A, Relation.ReflTransGen (Step S A) x r) :
    Cn S A :=
  Cn.extend (cn_singleton r) (singleton_subset_iff.2 hr) fun x hx => ⟨r, mem_singleton_self r, h x hx⟩

/-- Two connected sets joined by an edge have a connected union. -/
lemma Cn.join {A B : Finset V} (hA : Cn S A) (hB : Cn S B) (h : Touch S A B) : Cn S (A ∪ B) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  refine Cn.extend hA subset_union_left fun x hx => ?_
  rcases mem_union.1 hx with h | h
  · exact ⟨x, h, .refl⟩
  · exact ⟨a, ha, (Step.mono subset_union_right (hB x h b hb)).tail ⟨hab.symm, mem_union_left _ ha⟩⟩

lemma IsPath.seg_cn {π : ℕ → V} {n : ℕ} (h : IsPath S π n) (i j : ℕ) (hj : j ≤ n) : Cn S (seg π i j) := by
  rcases Nat.lt_or_ge j i with hij | hij
  · intro x hx
    obtain ⟨k, h1, h2, _⟩ := mem_seg.1 hx
    exact (by omega : False).elim
  refine Cn.root (mem_seg_of le_rfl hij) fun x hx => ?_
  obtain ⟨k, h1, h2, rfl⟩ := mem_seg.1 hx
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  clear h1 hx
  induction d with
  | zero => exact .refl
  | succ d ih =>
    exact Relation.ReflTransGen.head ⟨(h.adj (i + d) (by omega)).symm, mem_seg_of (by omega) (by omega)⟩
      (ih (by omega))

lemma IsPath.seg_disj {π : ℕ → V} {n : ℕ} (h : IsPath S π n) {i j i' j' : ℕ} (hj : j < i') (hj' : j' ≤ n) :
    Disjoint (seg π i j) (seg π i' j') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨k, _, h2, rfl⟩ := mem_seg.1 hx
  obtain ⟨k', h1', h2', e⟩ := mem_seg.1 hx'
  have := h.inj k' k (by omega) (by omega) e
  omega

/-- A walk from `A` to `B` has a piece from `A` to `B` that is an edge or runs through a connected set in
`O`. -/
lemma exit_piece {D A B O : Finset V} (hD : ∀ z ∈ D, z ∈ A ∨ z ∈ B ∨ z ∈ O) (hAB : Disjoint A B)
    (hOB : Disjoint O B) {u v : V} (h : Relation.ReflTransGen (Step S D) u v) (hu : u ∈ A) (hv : v ∈ B) :
    ∃ p ∈ A, ∃ q ∈ B, S.Adj p q ∨ ∃ I ⊆ O, Cn S I ∧ Touch S {p} I ∧ Touch S I {q} := by
  have key : ∀ w, Relation.ReflTransGen (Step S D) u w →
      (∃ p ∈ A, ∃ q ∈ B, S.Adj p q ∨ ∃ I ⊆ O, Cn S I ∧ Touch S {p} I ∧ Touch S I {q}) ∨ w ∈ A ∨
        ∃ p ∈ A, ∃ I ⊆ O, Cn S I ∧ w ∈ I ∧ Touch S {p} I := by
    intro w hw
    induction hw with
    | refl => exact Or.inr (Or.inl hu)
    | @tail b c _ hbc ih =>
      rcases ih with g | hb | ⟨p, hp, I, hI, hIc, hbI, hpI⟩
      · exact Or.inl g
      · by_cases hc : c ∈ B
        · exact Or.inl ⟨b, hb, c, hc, Or.inl hbc.1⟩
        rcases hD c hbc.2 with hc' | hc' | hc'
        · exact Or.inr (Or.inl hc')
        · exact absurd hc' hc
        · exact Or.inr (Or.inr ⟨b, hb, {c}, singleton_subset_iff.2 hc', cn_singleton c, mem_singleton_self c,
            ⟨b, mem_singleton_self b, c, mem_singleton_self c, hbc.1⟩⟩)
      · by_cases hc : c ∈ B
        · exact Or.inl ⟨p, hp, c, hc, Or.inr ⟨I, hI, hIc, hpI, ⟨b, hbI, c, mem_singleton_self c, hbc.1⟩⟩⟩
        rcases hD c hbc.2 with hc' | hc' | hc'
        · exact Or.inr (Or.inl hc')
        · exact absurd hc' hc
        · refine Or.inr (Or.inr ⟨p, hp, insert c I, insert_subset hc' hI, ?_, mem_insert_self c I,
            hpI.mono subset_rfl (subset_insert c I)⟩)
          rw [insert_eq]
          exact (cn_singleton c).join hIc ⟨c, mem_singleton_self c, b, hbI, hbc.1.symm⟩
  rcases key v h with g | hv' | ⟨p, hp, I, hI, hIc, hvI, hpI⟩
  · exact g
  · exact absurd hv (disjoint_left.1 hAB hv')
  · exact absurd hv (disjoint_left.1 hOB (hI hvI))

/-- The Core Lemma when the detour returns to the same path: a Z-event, with `Z` the skipped segment. -/
lemma core_same {π : Bool → ℕ → V} {n i₀ : Bool → ℕ} (hπ : ∀ s, IsPath S (π s) (n s))
    (hd : Disjoint (seg (π true) 0 (n true)) (seg (π false) 0 (n false)))
    (hxy : S.Adj (π true (i₀ true)) (π false (i₀ false))) (hi : i₀ false ≤ n false) {Q J : Finset V}
    (hQ : ∀ s, seg (π s) 0 (n s) ⊆ Q) (hJQ : J ⊆ Q) (hJ : ∀ s, Disjoint J (seg (π s) 0 (n s)))
    {k k' : ℕ} (hk : k < i₀ true) (hk' : i₀ true < k') (hk'n : k' ≤ n true)
    (hlink : ∀ X Y : Finset V, Cn S X → Cn S Y → π true k ∈ X → π true k' ∈ Y →
      Cn S (X ∪ J) ∧ Touch S (X ∪ J) Y) :
    HasZ S Q (fun s => π s 0) (fun s => π s (n s)) := by
  have hX := (hπ true).seg_cn 0 k (by omega)
  have hY := (hπ true).seg_cn k' (n true) le_rfl
  obtain ⟨h1, h2⟩ := hlink _ _ hX hY (mem_seg_of (Nat.zero_le k) le_rfl) (mem_seg_of le_rfl hk'n)
  have sQ : ∀ s i j, j ≤ n s → seg (π s) i j ⊆ Q := fun s i j hj => (seg_mono (Nat.zero_le i) hj).trans (hQ s)
  have dT : ∀ i j, j ≤ n true → Disjoint (seg (π true) i j) (seg (π false) 0 (n false)) :=
    fun i j hj => hd.mono_left (seg_mono (Nat.zero_le i) hj)
  refine ⟨fun r => bif r then seg (π true) 0 k ∪ J ∪ seg (π true) k' (n true) else seg (π false) 0 (n false),
    seg (π true) (k + 1) (k' - 1), ⟨fun r => ?_, fun r => ?_, ?_, fun r => ?_, fun r => ?_⟩, ?_, ?_,
    fun r => ?_, fun r => ?_⟩
  · cases r
    · exact hQ false
    · exact union_subset (union_subset (sQ true 0 k (by omega)) hJQ) (sQ true _ _ le_rfl)
  · cases r
    · exact (hπ false).seg_cn 0 _ le_rfl
    · exact h1.join hY h2
  · show Disjoint (seg (π true) 0 k ∪ J ∪ seg (π true) k' (n true)) (seg (π false) 0 (n false))
    exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dT 0 k (by omega), hJ false⟩, dT _ _ le_rfl⟩
  · cases r
    · exact mem_seg_of le_rfl (Nat.zero_le _)
    · exact mem_union_left _ (mem_union_left _ (mem_seg_of le_rfl (Nat.zero_le k)))
  · cases r
    · exact mem_seg_of (Nat.zero_le _) le_rfl
    · exact mem_union_right _ (mem_seg_of hk'n le_rfl)
  · exact sQ true _ _ (by omega)
  · exact (hπ true).seg_cn _ _ (by omega)
  · cases r
    · exact dT _ _ (by omega)
    · show Disjoint _ (seg (π true) 0 k ∪ J ∪ seg (π true) k' (n true))
      refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩
      · exact ((hπ true).seg_disj (i := 0) (j := k) (i' := k + 1) (j' := k' - 1) (by omega) (by omega)).symm
      · exact ((hJ true).mono_right (seg_mono (Nat.zero_le _) (by omega))).symm
      · exact (hπ true).seg_disj (by omega) le_rfl
  · cases r
    · exact ⟨_, mem_seg_of (i := k + 1) (j := k' - 1) (k := i₀ true) (by omega) (by omega), _,
        mem_seg_of (Nat.zero_le _) hi, hxy⟩
    · exact ⟨_, mem_seg_of (i := k + 1) (j := k' - 1) (k := k + 1) le_rfl (by omega), π true k,
        mem_union_left _ (mem_union_left _ (mem_seg_of (Nat.zero_le k) le_rfl)), ((hπ true).adj k (by omega)).symm⟩

/-- The Core Lemma when the detour goes over to the other path: an X-event. -/
lemma core_cross {π : Bool → ℕ → V} {n i₀ : Bool → ℕ} (hπ : ∀ s, IsPath S (π s) (n s))
    (hd : Disjoint (seg (π true) 0 (n true)) (seg (π false) 0 (n false)))
    (hxy : S.Adj (π true (i₀ true)) (π false (i₀ false))) (hi : i₀ true ≤ n true) {Q J : Finset V}
    (hQ : ∀ s, seg (π s) 0 (n s) ⊆ Q) (hJQ : J ⊆ Q) (hJ : ∀ s, Disjoint J (seg (π s) 0 (n s)))
    {k k' : ℕ} (hk : k < i₀ true) (hk' : i₀ false < k') (hk'n : k' ≤ n false)
    (hlink : ∀ X Y : Finset V, Cn S X → Cn S Y → π true k ∈ X → π false k' ∈ Y →
      Cn S (X ∪ J) ∧ Touch S (X ∪ J) Y) :
    HasX S Q (fun s => π s 0) (fun s => π s (n s)) := by
  obtain ⟨a, ha⟩ : ∃ a, i₀ true = a + 1 := ⟨i₀ true - 1, by omega⟩
  have hX := (hπ true).seg_cn 0 a (by omega)
  have hY := (hπ false).seg_cn (i₀ false + 1) (n false) le_rfl
  obtain ⟨h1, h2⟩ := hlink _ _ hX hY (mem_seg_of (Nat.zero_le k) (by omega)) (mem_seg_of (by omega) hk'n)
  have sQ : ∀ s i j, j ≤ n s → seg (π s) i j ⊆ Q := fun s i j hj => (seg_mono (Nat.zero_le i) hj).trans (hQ s)
  have dTF : ∀ i j i' j', j ≤ n true → j' ≤ n false → Disjoint (seg (π true) i j) (seg (π false) i' j') :=
    fun i j i' j' hj hj' => (hd.mono_left (seg_mono (Nat.zero_le i) hj)).mono_right (seg_mono (Nat.zero_le i') hj')
  have dJ : ∀ s i j, j ≤ n s → Disjoint J (seg (π s) i j) :=
    fun s i j hj => (hJ s).mono_right (seg_mono (Nat.zero_le i) hj)
  refine ⟨fun r => bif r then seg (π true) 0 a ∪ J else seg (π false) 0 (i₀ false),
    fun r => bif r then seg (π true) (i₀ true) (n true) else seg (π false) (i₀ false + 1) (n false),
    fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, ?_, ?_, fun r r' => ?_,
    fun r r' => ?_⟩
  · cases r
    · exact sQ false _ _ (by omega)
    · exact union_subset (sQ true _ _ (by omega)) hJQ
  · cases r
    · exact sQ false _ _ le_rfl
    · exact sQ true _ _ le_rfl
  · cases r
    · exact (hπ false).seg_cn _ _ (by omega)
    · exact h1
  · cases r
    · exact (hπ false).seg_cn _ _ le_rfl
    · exact (hπ true).seg_cn _ _ le_rfl
  · cases r
    · exact mem_seg_of le_rfl (Nat.zero_le _)
    · exact mem_union_left _ (mem_seg_of le_rfl (Nat.zero_le _))
  · cases r
    · exact mem_seg_of (by omega) le_rfl
    · exact mem_seg_of hi le_rfl
  · show Disjoint (seg (π true) 0 a ∪ J) (seg (π false) 0 (i₀ false))
    exact disjoint_union_left.2 ⟨dTF _ _ _ _ (by omega) (by omega), dJ false _ _ (by omega)⟩
  · exact dTF _ _ _ _ le_rfl le_rfl
  · cases r <;> cases r'
    · exact (hπ false).seg_disj (by omega) le_rfl
    · exact (dTF _ _ _ _ le_rfl (by omega)).symm
    · show Disjoint (seg (π true) 0 a ∪ J) (seg (π false) (i₀ false + 1) (n false))
      exact disjoint_union_left.2 ⟨dTF _ _ _ _ (by omega) le_rfl, dJ false _ _ le_rfl⟩
    · show Disjoint (seg (π true) 0 a ∪ J) (seg (π true) (i₀ true) (n true))
      exact disjoint_union_left.2 ⟨(hπ true).seg_disj (by omega) le_rfl, dJ true _ _ le_rfl⟩
  · cases r <;> cases r'
    · exact ⟨_, mem_seg_of (π := π false) (Nat.zero_le _) le_rfl, _, mem_seg_of (π := π false) le_rfl (by omega),
        (hπ false).adj _ (by omega)⟩
    · exact ⟨_, mem_seg_of (π := π false) (Nat.zero_le _) le_rfl, _, mem_seg_of (π := π true) le_rfl hi,
        hxy.symm⟩
    · exact h2
    · refine ⟨π true a, mem_union_left _ (mem_seg_of (Nat.zero_le _) le_rfl), π true (i₀ true),
        mem_seg_of le_rfl hi, ?_⟩
      rw [ha]
      exact (hπ true).adj a (by omega)

/-- **Core Lemma** (`DIRECT.md` §0). Disjoint paths `π s` from `π s 0` to `π s (n s)` in `Q`, an edge between
their vertices `x`, `y` at the places `i₀ s`, and a walk in `Q` avoiding `x` and `y` from a vertex before them
to a vertex after them: there is a Z-event or an X-event in `Q`. -/
theorem core {π : Bool → ℕ → V} {n i₀ : Bool → ℕ} (hπ : ∀ s, IsPath S (π s) (n s))
    (hd : Disjoint (seg (π true) 0 (n true)) (seg (π false) 0 (n false))) (hi : ∀ s, i₀ s ≤ n s)
    (hxy : S.Adj (π true (i₀ true)) (π false (i₀ false))) {Q D : Finset V}
    (hQ : ∀ s, seg (π s) 0 (n s) ⊆ Q) (hDQ : D ⊆ Q) (hD : ∀ s, π s (i₀ s) ∉ D) {s₁ s₂ : Bool} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i₀ s₁) (hk₂ : i₀ s₂ < k₂) (hk₂' : k₂ ≤ n s₂)
    (hR : Relation.ReflTransGen (Step S D) (π s₁ k₁) (π s₂ k₂)) :
    HasZ S Q (fun s => π s 0) (fun s => π s (n s)) ∨ HasX S Q (fun s => π s 0) (fun s => π s (n s)) := by
  classical
  have pinj : ∀ s s' k k', k ≤ n s → k' ≤ n s' → π s k = π s' k' → s = s' ∧ k = k' := by
    intro s s' k k' hk hk' e
    cases s <;> cases s'
    · exact ⟨rfl, (hπ false).inj _ _ hk hk' e⟩
    · exact (disjoint_left.1 hd (e ▸ mem_seg_of (Nat.zero_le _) hk') (mem_seg_of (Nat.zero_le _) hk)).elim
    · exact (disjoint_left.1 hd (mem_seg_of (Nat.zero_le _) hk) (e ▸ mem_seg_of (Nat.zero_le _) hk')).elim
    · exact ⟨rfl, (hπ true).inj _ _ hk hk' e⟩
  let A : Finset V := univ.filter fun z => ∃ s k, k < i₀ s ∧ π s k = z
  let B : Finset V := univ.filter fun z => ∃ s k, i₀ s < k ∧ k ≤ n s ∧ π s k = z
  let O : Finset V := D.filter fun z => ∀ s k, k ≤ n s → π s k ≠ z
  have hcls : ∀ z ∈ D, z ∈ A ∨ z ∈ B ∨ z ∈ O := by
    intro z hz
    by_cases h : ∃ s k, k ≤ n s ∧ π s k = z
    · obtain ⟨s, k, hk, rfl⟩ := h
      rcases lt_trichotomy k (i₀ s) with h | rfl | h
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, s, k, h, rfl⟩)
      · exact absurd hz (hD s)
      · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, s, k, h, hk, rfl⟩))
    · exact Or.inr (Or.inr (mem_filter.2 ⟨hz, fun s k hk e => h ⟨s, k, hk, e⟩⟩))
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨s, k, hk, rfl⟩ := (mem_filter.1 hzA).2
    obtain ⟨s', k', h1, h2, e⟩ := (mem_filter.1 hzB).2
    obtain ⟨rfl, rfl⟩ := pinj s' s k' k h2 ((hk.le).trans (hi s)) e
    omega
  have hOB : Disjoint O B := by
    rw [disjoint_left]
    intro z hzO hzB
    obtain ⟨s, k, _, hk, e⟩ := (mem_filter.1 hzB).2
    exact (mem_filter.1 hzO).2 s k hk e
  obtain ⟨p, hp, q, hq, hpq⟩ := exit_piece hcls hAB hOB hR (mem_filter.2 ⟨mem_univ _, s₁, k₁, hk₁, rfl⟩)
    (mem_filter.2 ⟨mem_univ _, s₂, k₂, hk₂, hk₂', rfl⟩)
  obtain ⟨J, hJO, hlink⟩ : ∃ J ⊆ O, ∀ X Y : Finset V, Cn S X → Cn S Y → p ∈ X → q ∈ Y →
      Cn S (X ∪ J) ∧ Touch S (X ∪ J) Y := by
    rcases hpq with hadj | ⟨I, hIO, hIc, hpI, hIq⟩
    · refine ⟨∅, empty_subset _, fun X Y hX hY hpX hqY => ?_⟩
      rw [union_empty]
      exact ⟨hX, p, hpX, q, hqY, hadj⟩
    · exact ⟨I, hIO, fun X Y hX hY hpX hqY => ⟨hX.join hIc (hpI.mono (singleton_subset_iff.2 hpX) subset_rfl),
        hIq.mono subset_union_right (singleton_subset_iff.2 hqY)⟩⟩
  have hJQ : J ⊆ Q := hJO.trans ((filter_subset _ _).trans hDQ)
  have hJ : ∀ s, Disjoint J (seg (π s) 0 (n s)) := by
    intro s
    rw [disjoint_left]
    intro z hzJ hz
    obtain ⟨k, _, hk, e⟩ := mem_seg.1 hz
    exact (mem_filter.1 (hJO hzJ)).2 s k hk e
  obtain ⟨s, k, hk, rfl⟩ := (mem_filter.1 hp).2
  obtain ⟨s', k', hk', hk'n, rfl⟩ := (mem_filter.1 hq).2
  have hQ' : ∀ s, seg (π (!s)) 0 (n (!s)) ⊆ Q := fun s => hQ _
  cases s <;> cases s'
  · exact Or.inl (HasZ.flip (u := fun s => π s 0) (w := fun s => π s (n s))
      (core_same (π := fun s => π (!s)) (n := fun s => n (!s)) (i₀ := fun s => i₀ (!s)) (fun s => hπ _)
        hd.symm hxy.symm (hi true) hQ' hJQ (fun s => hJ _) hk hk' hk'n hlink))
  · exact Or.inr (HasX.flip (u := fun s => π s 0) (w := fun s => π s (n s))
      (core_cross (π := fun s => π (!s)) (n := fun s => n (!s)) (i₀ := fun s => i₀ (!s)) (fun s => hπ _)
        hd.symm hxy.symm (hi false) hQ' hJQ (fun s => hJ _) hk hk' hk'n hlink))
  · exact Or.inr (core_cross hπ hd hxy (hi true) hQ hJQ hJ hk hk' hk'n hlink)
  · exact Or.inl (core_same hπ hd hxy (hi false) hQ hJQ hJ hk hk' hk'n hlink)

end Core

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.Row.k2
#print axioms TourSuperclass.Universal.Row.xl
#print axioms TourSuperclass.Universal.SRow.relabel
#print axioms TourSuperclass.Universal.core
