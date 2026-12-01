import TourSuperclass.ForestTour

/-!
`open/edge_addition/EDGE_ADDITION.md`: in a metric, adding one edge to a graph on `N` points can
shorten its optimal tour by a factor arbitrarily close to `(N + 1) / 3`, and by at most `N / 2`.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

namespace OneEdge

/-! ### The construction, on natural numbers -/

/-- The position of the `i`-th centre among the `t` centres: alternately from the first half and
from the second half. -/
def idx (t i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else (t + 1) / 2 + i / 2

/-- The `i`-th centre. -/
def z (t i : ℕ) : ℕ := 3 * idx t i + 2

/-- The two vertices whose chords go to the `i`-th centre. -/
def A (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => z t i - 1

def B (N t : ℕ) : ℕ → ℕ
  | 0 => N - 1
  | i + 1 => z t i + 1

/-- One direction of the edges: the path, the chords to the centres, and the closing chord. -/
def E (N t a b : ℕ) : Prop :=
  b = a + 1 ∨ (∃ i < t, b = z t i ∧ (a = A t i ∨ a = B N t i)) ∨ (a = A t t ∧ b = B N t t)

def adj (N t a b : ℕ) : Prop := E N t a b ∨ E N t b a

lemma adj_symm {N t a b : ℕ} : adj N t a b ↔ adj N t b a := or_comm

lemma idx_lt {t i : ℕ} (h : i < t) : idx t i < t := by
  unfold idx; split_ifs <;> omega

lemma idx_inj {t i k : ℕ} (hi : i < t) (hk : k < t) (h : idx t i = idx t k) : i = k := by
  unfold idx at h; split_ifs at h <;> omega

lemma z_inj {t i k : ℕ} (hi : i < t) (hk : k < t) (h : z t i = z t k) : i = k :=
  idx_inj hi hk (by unfold z at h; omega)

/-- Neighbours of the left end at stage `i + 1`. -/
lemma adj_A {N t i b : ℕ} (hN : 3 * t + 2 ≤ N) (hi : i < t) (h : adj N t (z t i - 1) b) :
    b = z t i ∨ b = z t i - 2 ∨ (i + 1 < t ∧ b = z t (i + 1)) ∨ (i + 1 = t ∧ b = z t i + 1) := by
  have hi' := idx_lt hi
  rcases h with h | h
  · rcases h with h | ⟨k, hk, rfl, h | h⟩ | ⟨h1, h2⟩
    · left; unfold z at h ⊢; omega
    · cases k with
      | zero => simp only [A, z] at h; omega
      | succ k =>
        have : z t i = z t k := by simp only [A, z] at h ⊢; omega
        have := z_inj hi (by omega) this
        subst this
        exact Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩))
    · cases k with
      | zero => simp only [B, z] at h; omega
      | succ k => simp only [B, z] at h; omega
    · cases t with
      | zero => omega
      | succ t =>
        have : z (t + 1) i = z (t + 1) t := by simp only [A, z] at h1 ⊢; omega
        have := z_inj hi (by omega) this
        subst this
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
  · rcases h with h | ⟨k, hk, h, _⟩ | ⟨h1, h2⟩
    · right; left; unfold z at h ⊢; omega
    · unfold z at h; omega
    · cases t with
      | zero => omega
      | succ t => simp only [B, z] at h2; omega

/-- Neighbours of the right end at stage `i + 1`. -/
lemma adj_B {N t i b : ℕ} (hN : 3 * t + 2 ≤ N) (hi : i < t) (h : adj N t (z t i + 1) b) :
    b = z t i ∨ b = z t i + 2 ∨ (i + 1 < t ∧ b = z t (i + 1)) ∨ (i + 1 = t ∧ b = z t i - 1) := by
  have hi' := idx_lt hi
  rcases h with h | h
  · rcases h with h | ⟨k, hk, rfl, h | h⟩ | ⟨h1, h2⟩
    · right; left; omega
    · cases k with
      | zero => simp only [A, z] at h; omega
      | succ k => simp only [A, z] at h; omega
    · cases k with
      | zero => simp only [B, z] at h; omega
      | succ k =>
        have : z t i = z t k := by simp only [B] at h; omega
        have := z_inj hi (by omega) this
        subst this
        exact Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩))
    · cases t with
      | zero => omega
      | succ t => simp only [A, z] at h1; omega
  · rcases h with h | ⟨k, hk, h, _⟩ | ⟨h1, h2⟩
    · left; omega
    · unfold z at h; omega
    · cases t with
      | zero => omega
      | succ t =>
        have : z (t + 1) i = z (t + 1) t := by simp only [B] at h2; omega
        have := z_inj hi (by omega) this
        subst this
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))

lemma adj_zero {N t b : ℕ} (hN : 3 * t + 2 ≤ N) (ht : 1 ≤ t) (h : adj N t 0 b) :
    b = 1 ∨ b = z t 0 := by
  rcases h with h | h
  · rcases h with h | ⟨k, hk, rfl, h | h⟩ | ⟨h1, h2⟩
    · left; omega
    · cases k with
      | zero => exact Or.inr rfl
      | succ k => simp only [A, z] at h; omega
    · cases k with
      | zero => simp only [B] at h; omega
      | succ k => simp only [B, z] at h; omega
    · cases t with
      | zero => omega
      | succ t => simp only [A, z] at h1; omega
  · rcases h with h | ⟨k, hk, h, _⟩ | ⟨h1, h2⟩
    · omega
    · unfold z at h; omega
    · cases t with
      | zero => omega
      | succ t => simp only [B, z] at h2; omega

lemma adj_last {N t b : ℕ} (hN : 3 * t + 2 ≤ N) (ht : 1 ≤ t) (hb : b < N)
    (h : adj N t (N - 1) b) : b = N - 2 ∨ b = z t 0 := by
  rcases h with h | h
  · rcases h with h | ⟨k, hk, rfl, h | h⟩ | ⟨h1, h2⟩
    · omega
    · cases k with
      | zero => simp only [A] at h; omega
      | succ k => have := idx_lt (show k < t by omega); simp only [A, z] at h; omega
    · cases k with
      | zero => exact Or.inr rfl
      | succ k => have := idx_lt (show k < t by omega); simp only [B, z] at h; omega
    · cases t with
      | zero => omega
      | succ t => have := idx_lt (show t < t + 1 by omega); simp only [A, z] at h1; omega
  · rcases h with h | ⟨k, hk, h, _⟩ | ⟨h1, h2⟩
    · left; omega
    · have := idx_lt hk; unfold z at h; omega
    · cases t with
      | zero => omega
      | succ t => have := idx_lt (show t < t + 1 by omega); simp only [B, z] at h2; omega

/-! ### A tour exists -/

lemma infix_split {α : Type*} {l U W : List α} {q : α} (h : l <:+: U ++ q :: W) (hq : q ∉ l) :
    l <:+: U ∨ l <:+: W := by
  obtain ⟨s, r, e⟩ := h
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.1 e with ⟨a, e1, e2⟩ | ⟨c, e1, e2⟩
  · rcases List.append_eq_append_iff.1 e2 with ⟨b, e3, e4⟩ | ⟨b, e3, e4⟩
    · left
      exact ⟨s, b, by rw [e1, e3]; simp⟩
    · cases b with
      | nil => left; exact ⟨s, [], by rw [e1, e3]; simp⟩
      | cons x b =>
        simp only [List.cons_append, List.cons.injEq] at e4
        exact absurd (by rw [e3, e4.1]; simp) hq
  · cases c with
    | nil =>
      cases l with
      | nil => left; exact ⟨[], U, by simp⟩
      | cons x l =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e2
        exact absurd (by rw [e2.1]; simp) hq
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at e2
      right
      exact ⟨c, r, by rw [e2.2]; simp⟩

/-- The two old edges at the centre `z` are still consecutive in the path. -/
def Tri (z : ℕ) (R : List ℕ) : Prop := [z - 1, z, z + 1] <:+: R ∨ [z + 1, z, z - 1] <:+: R

lemma Tri.reverse {z : ℕ} {R : List ℕ} (h : Tri z R) : Tri z R.reverse := by
  rcases h with h | h
  · right; simpa using List.reverse_infix.2 h
  · left; simpa using List.reverse_infix.2 h

lemma Tri.split {w q : ℕ} {U W : List ℕ} (h : Tri w (U ++ q :: W)) (h1 : q ≠ w) (h2 : q ≠ w - 1)
    (h3 : q ≠ w + 1) : Tri w U ∨ Tri w W := by
  rcases h with h | h
  · exact (infix_split h (by simp [h1, h2, h3])).imp Or.inl Or.inl
  · exact (infix_split h (by simp [h1, h2, h3])).imp Or.inr Or.inr

/-- A Hamiltonian path between the two ends of stage `i`. -/
structure Stage (N t i : ℕ) (R : List ℕ) : Prop where
  perm : R.Perm (List.range N)
  chain : R.IsChain (adj N t)
  ends : (R.head? = some (A t i) ∧ R.getLast? = some (B N t i)) ∨
    (R.head? = some (B N t i) ∧ R.getLast? = some (A t i))
  tri : ∀ k, i ≤ k → k < t → Tri (z t k) R

lemma stage_zero {N t : ℕ} (hN : 3 * t + 2 ≤ N) : Stage N t 0 (List.range N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨.refl _, ?_, Or.inl ⟨?_, ?_⟩, fun k _ hk => Or.inl ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_range]
    exact Or.inl (Or.inl rfl)
  · simp [List.range_succ_eq_map, A]
  · simp [List.range_succ, B]
  · have hk' := idx_lt hk
    obtain ⟨a, ha⟩ : ∃ a, z t k = a + 1 := ⟨3 * idx t k + 1, by unfold z; omega⟩
    obtain ⟨c, hc⟩ : ∃ c, n + 1 = a + (3 + c) := ⟨n + 1 - a - 3, by unfold z at ha; omega⟩
    refine ⟨List.range a, (List.range c).map (a + 3 + ·), ?_⟩
    rw [hc, List.range_add, List.range_add, ha]
    simp [List.range_succ, Function.comp_def, Nat.add_assoc]

lemma Stage.step {N t i : ℕ} {R : List ℕ} (hi : i < t) (h : Stage N t i R) :
    ∃ R', Stage N t (i + 1) R' := by
  -- the path around the centre
  obtain ⟨X, f, g, Y, e, hfg⟩ : ∃ X f g Y, R = (X ++ [f]) ++ z t i :: (g :: Y) ∧
      ((f = z t i - 1 ∧ g = z t i + 1) ∨ (f = z t i + 1 ∧ g = z t i - 1)) := by
    rcases h.tri i le_rfl hi with ⟨X, Y, e⟩ | ⟨X, Y, e⟩
    · exact ⟨X, _, _, Y, by rw [← e]; simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨X, _, _, Y, by rw [← e]; simp, Or.inr ⟨rfl, rfl⟩⟩
  have hc := h.chain
  rw [e, List.isChain_append, List.isChain_cons] at hc
  obtain ⟨hc1, ⟨_, hc2⟩, _⟩ := hc
  have hsymm : ∀ l : List ℕ, l.IsChain (adj N t) → l.reverse.IsChain (adj N t) := by
    intro l hl
    rw [List.isChain_reverse]
    exact hl.imp fun a b hab => adj_symm.1 hab
  -- the ends of the old path see the centre
  have hA : adj N t (A t i) (z t i) := Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, Or.inl rfl⟩))
  have hB : adj N t (B N t i) (z t i) := Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, Or.inr rfl⟩))
  have hhead : ∀ x ∈ R.head?, adj N t x (z t i) := fun x hx => by
    rcases h.ends with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hx <;> simp at hx <;> subst hx
    · exact hA
    · exact hB
  have hlast : ∀ x ∈ R.getLast?, adj N t x (z t i) := fun x hx => by
    rcases h.ends with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at hx <;> simp at hx <;> subst hx
    · exact hB
    · exact hA
  refine ⟨(X ++ [f]).reverse ++ z t i :: (g :: Y).reverse, ?_, ?_, ?_, fun k hik hk => ?_⟩
  · refine List.Perm.trans ?_ h.perm
    rw [e]
    exact (List.reverse_perm _).append ((List.reverse_perm _).cons _)
  · rw [List.isChain_append, List.isChain_cons]
    refine ⟨hsymm _ hc1, ⟨fun y hy => ?_, hsymm _ hc2⟩, fun x hx y hy => ?_⟩
    · rw [List.head?_reverse] at hy
      refine adj_symm.1 (hlast y ?_)
      rw [e, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons]
      exact hy
    · rw [List.getLast?_reverse] at hx
      simp at hy
      subst hy
      refine hhead x ?_
      rw [e, List.head?_append]
      simp only [Option.mem_def] at hx ⊢
      rw [hx]; rfl
  · have h1 : ((X ++ [f]).reverse ++ z t i :: (g :: Y).reverse).head? = some f := by simp
    have h2 : ((X ++ [f]).reverse ++ z t i :: (g :: Y).reverse).getLast? = some g := by
      rw [List.reverse_cons]
      have : (X ++ [f]).reverse ++ z t i :: (Y.reverse ++ [g]) =
        ((X ++ [f]).reverse ++ z t i :: Y.reverse) ++ [g] := by simp
      rw [this]; exact gl _
    rw [h1, h2]
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · have hne : z t i ≠ z t k := fun h' => by have := z_inj hi hk h'; omega
    have h3 := h.tri k (by omega) hk
    rw [e] at h3
    rcases h3.split hne (by unfold z; omega) (by unfold z; omega) with h4 | h4
    · rcases h4.reverse with h5 | h5
      · exact Or.inl (h5.trans ⟨[], _, by simp; rfl⟩)
      · exact Or.inr (h5.trans ⟨[], _, by simp; rfl⟩)
    · rcases h4.reverse with h5 | h5
      · exact Or.inl (h5.trans ⟨(X ++ [f]).reverse ++ [z t i], [], by simp⟩)
      · exact Or.inr (h5.trans ⟨(X ++ [f]).reverse ++ [z t i], [], by simp⟩)

lemma exists_cycle {N t : ℕ} (hN : 3 * t + 2 ≤ N) :
    ∃ R : List ℕ, R.Perm (List.range N) ∧ ∀ p ∈ carcs R, adj N t p.1 p.2 := by
  classical
  have : ∀ i, i ≤ t → ∃ R, Stage N t i R := by
    intro i
    induction i with
    | zero => intro _; exact ⟨_, stage_zero hN⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, hR⟩ := ih (by omega)
      exact hR.step (by omega)
  obtain ⟨R, hR⟩ := this t le_rfl
  refine ⟨R, hR.perm, ?_⟩
  have hAB : adj N t (A t t) (B N t t) := Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
  cases R with
  | nil => have := hR.perm.length_eq; simp at this; omega
  | cons x l =>
    refine cyc_iff.2 ?_
    rw [List.isChain_append]
    refine ⟨hR.chain, by simp, fun a ha b hb => ?_⟩
    have hx : (x :: l).head? = some x := rfl
    simp at hb
    subst hb
    rcases hR.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at ha <;> rw [hx] at h1 <;> simp at ha h1 <;>
      subst ha <;> rw [h1]
    · exact adj_symm.1 hAB
    · exact hAB

/-! ### Every tour uses the chords -/

variable {N : ℕ}

/-- Two neighbours are forced if there are no others. -/
lemma both {T : Finset (Sym2 (Fin N))} (hT : IsTour T) {x p q : Fin N}
    (h : ∀ y, s(x, y) ∈ T → y = p ∨ y = q) : s(x, p) ∈ T ∧ s(x, q) ∈ T := by
  have h1 := hT.deg_eq x
  rw [deg_eq_card] at h1
  have h2 : ({y | s(x, y) ∈ T} : Finset (Fin N)) ⊆ {p, q} := fun y hy => by
    simpa using h y (mem_filter.1 hy).2
  have h3 := eq_of_subset_of_card_le h2 (by rw [h1]; exact card_le_two)
  constructor
  · have : p ∈ ({y | s(x, y) ∈ T} : Finset (Fin N)) := by rw [h3]; simp
    exact (mem_filter.1 this).2
  · have : q ∈ ({y | s(x, y) ∈ T} : Finset (Fin N)) := by rw [h3]; simp
    exact (mem_filter.1 this).2

/-- A vertex with two known tour edges has no other. -/
lemma only {T : Finset (Sym2 (Fin N))} (hT : IsTour T) {x p q y : Fin N} (hpq : p ≠ q)
    (hp : s(x, p) ∈ T) (hq : s(x, q) ∈ T) (hy : s(x, y) ∈ T) : y = p ∨ y = q := by
  have h1 := hT.deg_eq x
  rw [deg_eq_card] at h1
  have h2 : ({p, q} : Finset (Fin N)) ⊆ ({y | s(x, y) ∈ T} : Finset (Fin N)) := fun y hy => by
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_filter.2 ⟨mem_univ _, hp⟩
    · rw [mem_singleton.1 hy]; exact mem_filter.2 ⟨mem_univ _, hq⟩
  have h3 := eq_of_subset_of_card_le h2 (by rw [h1, card_pair hpq])
  have : y ∈ ({p, q} : Finset (Fin N)) := by rw [h3]; exact mem_filter.2 ⟨mem_univ _, hy⟩
  simpa using this

/-- Membership of an edge given by numbers. -/
def Has (T : Finset (Sym2 (Fin N))) (a b : ℕ) : Prop :=
  ∃ (ha : a < N) (hb : b < N), s((⟨a, ha⟩ : Fin N), ⟨b, hb⟩) ∈ T

lemma Has.symm {T : Finset (Sym2 (Fin N))} {a b : ℕ} (h : Has T a b) : Has T b a := by
  obtain ⟨ha, hb, h⟩ := h
  exact ⟨hb, ha, by rwa [Sym2.eq_swap]⟩

lemma both' {T : Finset (Sym2 (Fin N))} (hT : IsTour T) {x p q : ℕ} (hx : x < N) (hp : p < N)
    (hq : q < N) (h : ∀ y, Has T x y → y = p ∨ y = q) : Has T x p ∧ Has T x q := by
  have := both hT (x := ⟨x, hx⟩) (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) fun y hy => by
    rcases h y.1 ⟨hx, y.2, hy⟩ with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  exact ⟨⟨hx, hp, this.1⟩, hx, hq, this.2⟩

lemma only' {T : Finset (Sym2 (Fin N))} (hT : IsTour T) {x p q y : ℕ} (hpq : p ≠ q)
    (hp : Has T x p) (hq : Has T x q) (hy : Has T x y) : y = p ∨ y = q := by
  obtain ⟨hx, hp', hp⟩ := hp
  obtain ⟨_, hq', hq⟩ := hq
  obtain ⟨_, hy', hy⟩ := hy
  rcases only hT (fun e => hpq (by simpa using e)) hp hq hy with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

lemma forced {t : ℕ} (hN : 3 * t + 2 ≤ N) (ht : 1 ≤ t) {T : Finset (Sym2 (Fin N))}
    (hT : IsTour T) (hTa : ∀ a b, Has T a b → adj N t a b) :
    ∀ i < t, Has T (A t i) (z t i) ∧ Has T (B N t i) (z t i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := idx_lt (show 0 < t by omega)
    have hz : z t 0 < N := by unfold z; omega
    refine ⟨(both' hT (x := 0) (p := 1) (q := z t 0) (by omega) (by omega) hz fun y hy =>
      adj_zero hN ht (hTa _ _ hy)).2, (both' hT (x := N - 1) (p := N - 2) (q := z t 0) (by omega)
      (by omega) hz fun y hy => ?_).2⟩
    obtain ⟨_, hy', _⟩ := id hy
    exact adj_last hN ht hy' (hTa _ _ hy)
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hi' := idx_lt (show i < t by omega)
    have hi2 := idx_lt hi
    have hne : A t i ≠ B N t i := by
      cases i with
      | zero => simp only [A, B]; omega
      | succ i => simp only [A, B, z]; omega
    -- the old edges at the centre are unused
    have hno : ∀ y, Has T y (z t i) → y = A t i ∨ y = B N t i := fun y hy =>
      only' hT hne h1.symm h2.symm hy.symm
    have nA : ¬ Has T (z t i - 1) (z t i) := fun h => by
      rcases hno _ h with h | h <;> cases i with
      | zero => simp only [A, B, z] at h; omega
      | succ k =>
        have hk := idx_lt (show k < t by omega)
        simp only [A, B, z] at h
        have : idx t (k + 1) = idx t k ∨ False := by omega
        rcases this with h' | h'
        · have := idx_inj (by omega) (by omega) h'; omega
        · exact h'
    have nB : ¬ Has T (z t i + 1) (z t i) := fun h => by
      rcases hno _ h with h | h <;> cases i with
      | zero => simp only [A, B, z] at h; omega
      | succ k =>
        have hk := idx_lt (show k < t by omega)
        simp only [A, B, z] at h
        have : idx t (k + 1) = idx t k ∨ False := by omega
        rcases this with h' | h'
        · have := idx_inj (by omega) (by omega) h'; omega
        · exact h'
    constructor
    · refine (both' hT (x := z t i - 1) (p := z t i - 2) (q := z t (i + 1)) (by unfold z; omega)
        (by unfold z; omega) (by unfold z; omega) fun y hy => ?_).2
      rcases adj_A hN (by omega) (hTa _ _ hy) with h | h | h | h
      · exact absurd (h ▸ hy) nA
      · exact Or.inl h
      · exact Or.inr h.2
      · omega
    · refine (both' hT (x := z t i + 1) (p := z t i + 2) (q := z t (i + 1)) (by unfold z; omega)
        (by unfold z; omega) (by unfold z; omega) fun y hy => ?_).2
      rcases adj_B hN (by omega) (hTa _ _ hy) with h | h | h | h
      · exact absurd (h ▸ hy) nB
      · exact Or.inl h
      · exact Or.inr h.2
      · omega

/-- The two path edges that cross the cut. -/
lemma forced_path {t : ℕ} (hN : 3 * t + 2 ≤ N) (ht : 1 ≤ t) {T : Finset (Sym2 (Fin N))}
    (hT : IsTour T) (hTa : ∀ a b, Has T a b → adj N t a b) :
    Has T 0 1 ∧ Has T (3 * ((t + 1) / 2)) (3 * ((t + 1) / 2) + 1) := by
  have h0 := idx_lt (show 0 < t by omega)
  refine ⟨(both' hT (x := 0) (p := 1) (q := z t 0) (by omega) (by omega) (by unfold z; omega)
    fun y hy => adj_zero hN ht (hTa _ _ hy)).1, ?_⟩
  -- the centre before the end of the first half
  obtain ⟨i, hi, hzi⟩ : ∃ i < t, z t i + 1 = 3 * ((t + 1) / 2) := by
    refine ⟨2 * ((t + 1) / 2 - 1), by omega, ?_⟩
    unfold z idx
    rw [ite_eq_left (by omega)]
    omega
  obtain ⟨h1, h2⟩ := forced hN ht hT hTa i hi
  have hne : A t i ≠ B N t i := by
    cases i with
    | zero => simp only [A, B]; omega
    | succ i => simp only [A, B, z]; omega
  have nB : ¬ Has T (z t i + 1) (z t i) := fun h => by
    rcases only' hT hne h1.symm h2.symm h.symm with h | h <;> cases i with
    | zero => simp only [A, B, z] at h; omega
    | succ k =>
      have hk := idx_lt (show k < t by omega)
      simp only [A, B, z] at h
      have : idx t (k + 1) = idx t k ∨ False := by omega
      rcases this with h' | h'
      · have := idx_inj (by omega) (by omega) h'; omega
      · exact h'
  rw [← hzi]
  by_cases hit : i + 1 < t
  · have := idx_lt hit
    refine (both' hT (x := z t i + 1) (p := z t i + 1 + 1) (q := z t (i + 1)) (by omega) (by omega)
      (by unfold z; omega) fun y hy => ?_).1
    rcases adj_B hN hi (hTa _ _ hy) with h | h | h | h
    · exact absurd (h ▸ hy) nB
    · exact Or.inl h
    · exact Or.inr h.2
    · omega
  · refine (both' hT (x := z t i + 1) (p := z t i + 1 + 1) (q := z t i - 1) (by omega) (by omega)
      (by omega) fun y hy => ?_).1
    rcases adj_B hN hi (hTa _ _ hy) with h | h | h | h
    · exact absurd (h ▸ hy) nB
    · exact Or.inl h
    · omega
    · exact Or.inr h.2

/-- The cut: an arc of the path. -/
def inS (t a : ℕ) : Prop := 1 ≤ a ∧ a ≤ 3 * ((t + 1) / 2)

/-- The centres. -/
def cen (t a : ℕ) : Prop := ∃ i < t, a = z t i

/-- An edge of a tour at a centre crosses the cut, and its other end is not a centre. -/
lemma cen_cross {t : ℕ} (hN : 3 * t + 2 ≤ N) (ht : 1 ≤ t) {T : Finset (Sym2 (Fin N))}
    (hT : IsTour T) (hTa : ∀ a b, Has T a b → adj N t a b) {a b : ℕ} (ha : cen t a)
    (hab : Has T a b) : ¬ cen t b ∧ ¬ (inS t a ↔ inS t b) := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨h1, h2⟩ := forced hN ht hT hTa i hi
  have hne : A t i ≠ B N t i := by
    cases i with
    | zero => simp only [A, B]; omega
    | succ i => simp only [A, B, z]; omega
  have hb : b = A t i ∨ b = B N t i := only' hT hne h1.symm h2.symm hab
  cases i with
  | zero =>
    simp only [A, B] at hb
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, h⟩
      have := idx_lt hk
      unfold z at h; omega
    · unfold inS z idx
      simp only [Nat.zero_mod, ite_true]
      omega
  | succ k =>
    have hk := idx_lt (show k < t by omega)
    simp only [A, B] at hb
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl, h⟩
      unfold z at h hb; omega
    · unfold inS
      unfold z idx at hb ⊢
      split_ifs at hb ⊢ <;> omega

end OneEdge

open OneEdge

/-- **Lower bound.** For every `N ≥ 5` some metric space on `N` points has a graph `H` that contains a
tour, and an edge `e`, such that `H ∪ {e}` contains a tour `T`, while every tour in `H` costs at least
`(N + 1) / 3 - η` times `T`. -/
theorem one_edge_lower {N : ℕ} (hN : 5 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ (_ : MetricSpace (Fin N)) (H : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)),
      (∀ x ∈ H, ¬ x.IsDiag) ∧ ¬ e.IsDiag ∧ e ∉ H ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧
      ∃ T, IsTour T ∧ T ⊆ insert e H ∧ 0 < length T ∧
        ∀ T', IsTour T' → T' ⊆ H → (((N + 1) / 3 : ℕ) - η) * length T ≤ length T' := by
  classical
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t, (N + 1) / 3 = t + 1 ∧ 1 ≤ t ∧ 3 * t + 2 ≤ N :=
    ⟨(N + 1) / 3 - 1, by omega, by omega, by omega⟩
  set r : ℕ := t + 1 with hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set ε : ℝ := min 1 (2 * η / (r * N)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : r * (N * ε) ≤ 2 * η := by
    have : ε ≤ 2 * η / (r * N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let S : Finset (Fin N) := {a | inS t a.1}
  have hS : ∀ a : Fin N, a ∈ S ↔ inS t a.1 := fun a => by simp [S]
  let M := sideMetric S ε hε0 hε1
  have hd : ∀ a b : Fin N, dist a b = sideDist S ε a b := fun _ _ => rfl
  let H := edgesOf (fun a b : Fin N => a ≠ b ∧ adj N t a.1 b.1)
    (fun a b => by rw [ne_comm, adj_symm])
  have hmem : ∀ a b : Fin N, s(a, b) ∈ H ↔ a ≠ b ∧ adj N t a.1 b.1 := fun a b => mem_edgesOf a b
  have hloop : ∀ x ∈ H, ¬ x.IsDiag := by
    intro x
    induction x using Sym2.ind with
    | _ a b => intro hx h; exact ((hmem a b).1 hx).1 (Sym2.mk_isDiag_iff.1 h)
  let p0 : Fin N := ⟨0, by omega⟩
  let pN : Fin N := ⟨N - 1, by omega⟩
  -- a tour in `H`
  have hex : ∃ T, IsTour T ∧ T ⊆ H := by
    obtain ⟨R, hR, hRc⟩ := exists_cycle ht2
    have hRm : ∀ a ∈ R, a < N := fun a ha => List.mem_range.1 (hR.mem_iff.1 ha)
    let f : ℕ → Fin N := fun a => ⟨a % N, Nat.mod_lt _ (by omega)⟩
    have hf : ∀ a < N, (f a).1 = a := fun a ha => Nat.mod_eq_of_lt ha
    have hn : R.Nodup := hR.nodup_iff.2 List.nodup_range
    have hfn : (R.map f).Nodup := List.Nodup.map_on (fun a ha b hb h => by
      rw [← hf a (hRm a ha), ← hf b (hRm b hb), h]) hn
    have hfm : ∀ x : Fin N, x ∈ R.map f := fun x =>
      List.mem_map.2 ⟨x.1, hR.mem_iff.2 (List.mem_range.2 x.2), Fin.ext (hf x.1 x.2)⟩
    have hl : R.length = N := by rw [hR.length_eq]; simp
    refine ⟨edgeSet (carcs (R.map f)), tour_of_list hfn hfm (by simp; omega), fun x hx => ?_⟩
    simp only [edgeSet, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hmap : carcs (R.map f) = (carcs R).map (Prod.map f f) := by
      cases R with
      | nil => rfl
      | cons a l => exact arcs_map f a l a
    have hne : q.1 ≠ q.2 := by
      obtain ⟨rest, hrot⟩ := arc_rot (u := q.1) (u' := q.2) (by simp; omega) hq
      have := hrot.perm.nodup_iff.1 hfn
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      exact this.1.1
    rw [hmap] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    have hab' : a ∈ R ∧ b ∈ R := by
      cases R with
      | nil => simp [carcs] at hab
      | cons c l =>
        constructor
        · rw [← map_fst_arcs c l c]; exact List.mem_map.2 ⟨_, hab, rfl⟩
        · have : b ∈ l ++ [c] := by rw [← map_snd_arcs c l c]; exact List.mem_map.2 ⟨_, hab, rfl⟩
          rcases List.mem_append.1 this with h | h
          · exact List.mem_cons_of_mem _ h
          · simp at h; simp [h]
    refine (hmem _ _).2 ⟨hne, ?_⟩
    show adj N t (f a).1 (f b).1
    rw [hf a (hRm a hab'.1), hf b (hRm b hab'.2)]
    exact hRc _ hab
  -- the path with the new edge
  have hT := tour_of_fin (show 3 ≤ N by omega) (Equiv.refl (Fin N))
  set T := univ.image fun i : Fin N =>
    s((Equiv.refl (Fin N)) i, (Equiv.refl (Fin N)) ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
    with hTdef
  have hTsub : T ⊆ insert s(pN, p0) H := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    simp only [Equiv.refl_apply]
    by_cases hi : i.val + 1 < N
    · refine mem_insert_of_mem ((hmem _ _).2 ⟨fun h => ?_, Or.inl (Or.inl ?_)⟩)
      · have := congrArg Fin.val h
        simp only [Nat.mod_eq_of_lt hi] at this
        omega
      · simp only [Nat.mod_eq_of_lt hi]
    · refine mem_insert.2 (Or.inl ?_)
      have h1 : i = pN := Fin.ext (by have := i.2; simp only [pN]; omega)
      have h2 : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = p0 := Fin.ext (by
        have : i.val + 1 = N := by have := i.2; omega
        simp [this, p0])
      rw [h2, h1]
  set c := 3 * ((t + 1) / 2) with hc
  have hcN : c + 1 < N := by omega
  have hTlen : length T ≤ 2 + N * ε := by
    have e : T = univ.biUnion fun i : Fin N =>
        {s(i, (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))} := by
      rw [hTdef, biUnion_singleton]; rfl
    rw [e]
    refine (length_biUnion_le _ _).trans ?_
    have hstep : ∀ i : Fin N, length ({s(i, (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))}) ≤
        ε + if i ∈ ({p0, ⟨c, by omega⟩} : Finset (Fin N)) then 1 else 0 := by
      intro i
      simp only [length, sum_singleton, len_mk, hd, sideDist]
      by_cases hi : i ∈ ({p0, ⟨c, by omega⟩} : Finset (Fin N))
      · rw [ite_eq_left hi]; split_ifs <;> linarith
      · rw [ite_eq_right hi]
        simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or, p0] at hi
        have : (i ∈ S ↔ (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈ S) := by
          rw [hS, hS]
          unfold inS
          have hiN := i.2
          by_cases hlt : i.val + 1 < N
          · simp only [Nat.mod_eq_of_lt hlt]; omega
          · have : i.val + 1 = N := by omega
            simp only [this, Nat.mod_self]; omega
        simp only [this, ite_true]
        split_ifs <;> linarith
    refine (sum_le_sum fun i _ => hstep i).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have : (#({p0, ⟨c, by omega⟩} : Finset (Fin N)) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    linarith
  have hTpos : 0 < length T := by
    have hne : T.Nonempty := card_pos.1 (by rw [hT.card, Fintype.card_fin]; omega)
    refine sum_pos (fun x hx => ?_) hne
    have hdiag := hT.loopless x hx
    clear hx
    induction x using Sym2.ind with
    | _ a b => rw [len_mk]; exact dist_pos.2 fun h => hdiag (Sym2.mk_isDiag_iff.2 h)
  have heH : s(pN, p0) ∉ H := by
    intro h
    have h1 := adj_zero ht2 ht1 (adj_symm.1 ((hmem _ _).1 h).2)
    have := idx_lt (show 0 < t by omega)
    simp only [pN, z] at h1
    omega
  refine ⟨M, H, s(pN, p0), hloop, fun h => ?_, heH, hex, T, hT, hTsub, hTpos, fun T' hT' hT'H => ?_⟩
  · have := congrArg Fin.val (Sym2.mk_isDiag_iff.1 h)
    simp only [pN, p0] at this
    omega
  -- every tour in `H` crosses at least `2 r` times
  have hTa : ∀ a b, Has T' a b → adj N t a b := fun a b ⟨ha, hb, hab⟩ => ((hmem _ _).1 (hT'H hab)).2
  obtain ⟨q1, q2⟩ := forced_path ht2 ht1 hT' hTa
  have hlong : (2 * r : ℝ) ≤ length T' := by
    let w : Sym2 (Fin N) → ℝ := fun x =>
      (if x = s(⟨0, by omega⟩, ⟨1, by omega⟩) then 1 else 0) +
      if x = s(⟨c, by omega⟩, ⟨c + 1, hcN⟩) then 1 else 0
    let C : Finset (Fin N) := {a | cen t a.1}
    have hCm : ∀ a : Fin N, a ∈ C ↔ cen t a.1 := fun a => by simp [C]
    have hCc : #C = t := by
      rw [← card_range t]
      symm
      refine card_bij (fun i hi => ⟨z t i, by
        have := idx_lt (mem_range.1 hi); unfold z; omega⟩) (fun i hi => ?_) (fun i hi k hk h => ?_)
        (fun a ha => ?_)
      · exact (hCm _).2 ⟨i, mem_range.1 hi, rfl⟩
      · exact z_inj (mem_range.1 hi) (mem_range.1 hk) (by simpa using h)
      · obtain ⟨i, hi, h⟩ := (hCm a).1 ha
        exact ⟨i, mem_range.2 hi, Fin.ext h.symm⟩
    have hnc : ∀ a, a ≤ 1 ∨ a = c ∨ a = c + 1 → ¬ cen t a := by
      rintro a ha ⟨i, _, h⟩
      unfold z at h
      omega
    -- each edge pays for its ends at centres, or for being one of the two path edges
    have hedge : ∀ x ∈ T', (∑ a ∈ C, if a ∈ x then (1 : ℝ) else 0) + w x ≤ len x := by
      intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := fun h => hT'.loopless _ hx (Sym2.mk_isDiag_iff.2 h)
        have hab : Has T' a.1 b.1 := ⟨a.2, b.2, hx⟩
        have hsum : (∑ y ∈ C, if y ∈ s(a, b) then (1 : ℝ) else 0) =
            (if a ∈ C then 1 else 0) + if b ∈ C then 1 else 0 := by
          have : ∀ y, (if y ∈ s(a, b) then (1 : ℝ) else 0) =
              (if y = a then 1 else 0) + if y = b then 1 else 0 := fun y => by
            simp only [Sym2.mem_iff]
            by_cases h1 : y = a
            · subst h1; simp [hne]
            · simp [h1]
          simp only [this]
          rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        rw [hsum, len_mk, hd, sideDist, ite_eq_right hne]
        simp only [hCm, hS]
        have hw : (cen t a.1 ∨ cen t b.1) → w s(a, b) = 0 := by
          intro h
          have key : ∀ (p q : Fin N), (¬ cen t p.1) → (¬ cen t q.1) → s(a, b) ≠ s(p, q) := by
            intro p q hp hq e
            rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          simp only [w]
          rw [ite_eq_right (key _ _ (hnc 0 (by omega)) (hnc 1 (by omega))),
            ite_eq_right (key _ _ (hnc c (by omega)) (hnc (c + 1) (by omega)))]
          norm_num
        by_cases ha : cen t a.1
        · obtain ⟨h1, h2⟩ := cen_cross ht2 ht1 hT' hTa ha hab
          rw [hw (Or.inl ha), ite_eq_left ha, ite_eq_right h1, ite_eq_right h2]; norm_num
        by_cases hb : cen t b.1
        · obtain ⟨_, h2⟩ := cen_cross ht2 ht1 hT' hTa hb hab.symm
          rw [hw (Or.inr hb), ite_eq_right ha, ite_eq_left hb, ite_eq_right fun h => h2 h.symm]
          norm_num
        rw [ite_eq_right ha, ite_eq_right hb]
        simp only [w]
        by_cases h1 : s(a, b) = s((⟨0, by omega⟩ : Fin N), ⟨1, by omega⟩)
        · have hx2 : s(a, b) ≠ s((⟨c, by omega⟩ : Fin N), ⟨c + 1, hcN⟩) := by
            rw [h1]
            intro h
            rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Fin.ext_iff] at h <;> omega
          have hcr : ¬ (inS t a.1 ↔ inS t b.1) := by
            rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold inS <;> simp only <;> omega
          rw [ite_eq_left h1, ite_eq_right hx2, ite_eq_right hcr]; norm_num
        · rw [ite_eq_right h1]
          by_cases h2 : s(a, b) = s((⟨c, by omega⟩ : Fin N), ⟨c + 1, hcN⟩)
          · have hcr : ¬ (inS t a.1 ↔ inS t b.1) := by
              rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold inS <;> simp only <;> omega
            rw [ite_eq_left h2, ite_eq_right hcr]; norm_num
          · rw [ite_eq_right h2]
            split_ifs <;> linarith
    have h1 := sum_le_sum hedge
    rw [sum_add_distrib, sum_comm] at h1
    have h2 : ∑ a ∈ C, ∑ x ∈ T', (if a ∈ x then (1 : ℝ) else 0) = 2 * t := by
      rw [sum_congr rfl (g := fun _ => (2 : ℝ)) fun a _ => ?_, sum_const, hCc, nsmul_eq_mul]
      · ring
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have := hT'.deg_eq a
        unfold deg at this
        exact_mod_cast this
    have h3 : ∑ x ∈ T', w x = 2 := by
      obtain ⟨_, _, m1⟩ := q1
      obtain ⟨_, _, m2⟩ := q2
      simp only [w]
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left m1, ite_eq_left m2]
      norm_num
    rw [h2, h3] at h1
    have : length T' = ∑ x ∈ T', len x := rfl
    rw [this, hr]
    push_cast
    linarith
  rw [ht]
  by_cases hrη : (r : ℝ) - η ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg hrη hTpos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hTlen (not_le.1 hrη).le
    have h2 : 0 ≤ η * (N * ε) := by positivity
    nlinarith

/-- **Upper bound.** Adding edges to a graph that contains a tour shortens its best tour by a factor of
at most `N / 2`. -/
theorem one_edge_upper {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    {H : Finset (Sym2 V)} (hH : ∃ T, IsTour T ∧ T ⊆ H) {e : Sym2 V} {T : Finset (Sym2 V)}
    (hT : IsTour T) (_ : T ⊆ insert e H) :
    ∃ T', IsTour T' ∧ T' ⊆ H ∧ length T' ≤ (Fintype.card V / 2 : ℕ) * length T := by
  obtain ⟨T', hT', hT'H⟩ := hH
  exact ⟨T', hT', hT'H, tour_le_half hT' hT⟩

end TourSuperclass

#print axioms TourSuperclass.one_edge_lower
#print axioms TourSuperclass.one_edge_upper
