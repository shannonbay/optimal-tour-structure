import TourSuperclass.Bonds

/-!
Type-I graphs without a long crossed ladder: their reference cycle crosses every cut with few components a
bounded number of times (`open/edge_addition/UNIVERSAL.md`, step (iii) of "3 ⇒ 2").

The proof uses no planarity. A cut with a pair of crossing chords, one on each side, is an interval that only
four edges leave (`Core.cut`). Between such intervals the components do not alternate (`no_alt`), and a
sequence of `L` labels without `x y x y` changes at most `2 L` times (`changes_le`). Nested intervals are
the columns of a crossed ladder (`Nest.model`).
-/

open Finset

namespace TourSuperclass

open Winding Added

namespace Universal

set_option linter.unusedSectionVars false

/-! ### Type-I graphs -/

/-- Neighbours on the reference cycle `0, 1, …, n - 1, 0`. -/
def CycAdj {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

/-- An edge that is not on the reference cycle. -/
def Chord {n : ℕ} (S : SimpleGraph (Fin n)) (i j : Fin n) : Prop := S.Adj i j ∧ ¬ CycAdj i j

/-- `x` is strictly between `a` and `b`. -/
def Between {n : ℕ} (a b x : Fin n) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- `ab` and `cd` cross: the vertices are distinct, and exactly one of `c`, `d` is between `a` and `b`. -/
def Crosses {n : ℕ} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ (Between a b c ↔ ¬ Between a b d)

/-- A type-I graph with its reference cycle `0, 1, …, n - 1, 0` (Ding, arXiv:1702.01355). -/
structure TypeOne {n : ℕ} (S : SimpleGraph (Fin n)) : Prop where
  /-- The reference cycle is in the graph. -/
  cycle : ∀ i j, CycAdj i j → S.Adj i j
  /-- A chord crosses at most one other. -/
  once : ∀ a b c d c' d', Chord S a b → Chord S c d → Chord S c' d' → Crosses a b c d → Crosses a b c' d' →
    s(c, d) = s(c', d')
  /-- Ends of crossing chords are neighbours on the cycle. -/
  quad : ∀ a b c d, Chord S a b → Chord S c d → Crosses a b c d →
    (CycAdj a c ∧ CycAdj b d) ∨ (CycAdj a d ∧ CycAdj b c)

/-- The edges of the reference cycle. -/
def refCycle (n : ℕ) : Finset (Sym2 (Fin n)) := edgeSet (carcs (List.finRange n))

/-- `A` has at most `p` components: members of `A` with the same of `p` labels are connected inside `A`. -/
def AtMostComponents {V : Type*} (S : SimpleGraph V) (A : Finset V) (p : ℕ) : Prop :=
  ∃ c : {x // x ∈ A} → Fin p, ∀ x y, c x = c y → Relation.ReflTransGen (Step S A) x.1 y.1

/-! ### Sequences of labels -/

open Classical in
/-- A sequence of `L` labels changes at most `2 L` times if it has no subsequence `x y x y`. -/
lemma changes_le {L : ℕ} (X : Finset ℕ) (ℓ : ℕ → Fin L) (D : ℕ → ℕ → Prop)
    (hD : ∀ i i', D i i' → ℓ i ≠ ℓ i')
    (h : ∀ k ∈ X, ∀ i ∈ X, ∀ i' ∈ X, ∀ l ∈ X, k < i → i < i' → i' < l → D i i' → ℓ k = ℓ i' → ℓ i = ℓ l →
      False) :
    #{i ∈ X | ∃ i' ∈ X, i < i' ∧ (∀ t ∈ X, i < t → i' ≤ t) ∧ D i i'} ≤ 2 * L := by
  set P := {i ∈ X | ∃ i' ∈ X, i < i' ∧ (∀ t ∈ X, i < t → i' ≤ t) ∧ D i i'} with hP
  have hm : ∀ i ∈ P, i ∈ X ∧ ∃ i' ∈ X, i < i' ∧ (∀ t ∈ X, i < t → i' ≤ t) ∧ D i i' := fun i hi => by
    simpa [hP] using hi
  choose! nxt n0 using fun i hi => (hm i hi).2
  have hX : ∀ i ∈ P, i ∈ X := fun i hi => (hm i hi).1
  have h1 : #{i ∈ P | ∀ l ∈ X, i < l → ℓ l ≠ ℓ i} ≤ L := by
    have := card_le_card_of_injOn (s := {i ∈ P | ∀ l ∈ X, i < l → ℓ l ≠ ℓ i}) (t := univ) ℓ
      (fun _ _ => by simp) (by
        intro i hi j hj hij
        simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
        rcases lt_trichotomy i j with hl | hl | hl
        · exact absurd hij.symm (hi.2 j (hX j hj.1) hl)
        · exact hl
        · exact absurd hij (hj.2 i (hX i hi.1) hl))
    simpa using this
  have h2 : #{i ∈ P | ∀ k ∈ X, k < nxt i → ℓ k ≠ ℓ (nxt i)} ≤ L := by
    have := card_le_card_of_injOn (s := {i ∈ P | ∀ k ∈ X, k < nxt i → ℓ k ≠ ℓ (nxt i)}) (t := univ)
      (fun i => ℓ (nxt i)) (fun _ _ => by simp) (by
        intro i hi j hj hij
        simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
        have ni := n0 i hi.1
        have nj := n0 j hj.1
        rcases lt_trichotomy i j with hl | hl | hl
        · have := ni.2.2.1 j (hX j hj.1) hl
          exact absurd hij (hj.2 _ ni.1 (by omega))
        · exact hl
        · have := nj.2.2.1 i (hX i hi.1) hl
          exact absurd hij.symm (hi.2 _ nj.1 (by omega)))
    simpa using this
  have hsub : P ⊆ {i ∈ P | ∀ l ∈ X, i < l → ℓ l ≠ ℓ i} ∪ {i ∈ P | ∀ k ∈ X, k < nxt i → ℓ k ≠ ℓ (nxt i)} := by
    intro i hi
    by_contra hno
    simp only [mem_union, mem_filter, not_or, not_and, hi, true_implies] at hno
    push Not at hno
    obtain ⟨⟨l, l1, l2, l3⟩, k, k1, k2, k3⟩ := hno
    obtain ⟨a1, a2, a3, a4⟩ := n0 i hi
    have hl := a3 l l1 l2
    have hk : k ≤ i := by
      by_contra hk
      have := a3 k k1 (by omega)
      omega
    have e := hD _ _ a4
    rcases hk.lt_or_eq with hk | rfl
    · rcases hl.lt_or_eq with hl | rfl
      · exact h k k1 i (hX i hi) _ a1 l l1 hk a2 hl a4 k3 l3.symm
      · exact e l3.symm
    · exact e k3
  refine ((card_le_card hsub).trans (card_union_le _ _)).trans ?_
  rw [two_mul]
  exact add_le_add h1 h2

/-! ### The cut of a crossing pair -/

/-- The next vertex on the cycle. -/
def nx (n b : ℕ) : ℕ := if b + 1 = n then 0 else b + 1

lemma nx_spec (n b : ℕ) : (b + 1 = n ∧ nx n b = 0) ∨ (b + 1 ≠ n ∧ nx n b = b + 1) := by
  unfold nx
  by_cases h : b + 1 = n <;> simp [h]

/-- What is used of a type-I graph, in terms of natural numbers. -/
structure Core (n : ℕ) (E : ℕ → ℕ → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  lt : ∀ u v, E u v → u < n
  once : ∀ u v w z w' z', E u v → E w z → E w' z' → u < w → w < v → (z < u ∨ v < z) → u < w' → w' < v →
    (z' < u ∨ v < z') → w = w' ∧ z = z'
  quad : ∀ u v w z, E u v → E w z → u < w → w < v → (z < u ∨ v < z) →
    (w = u + 1 ∧ z = nx n v) ∨ (v = w + 1 ∧ u = nx n z)

/-- Crossing edges `a b` and `a + 1, b + 1`, one in each side of the cut `A`. -/
structure Used (n : ℕ) (E : ℕ → ℕ → Prop) (A : ℕ → Prop) (a b : ℕ) : Prop where
  gap : a + 2 ≤ b
  lt : b < n
  e₁ : E a b
  e₂ : E (a + 1) (nx n b)
  c₁ : A a ↔ A b
  c₂ : A (a + 1) ↔ A (nx n b)
  ne : ¬ (A a ↔ A (a + 1))

section Core

variable {n : ℕ} {E : ℕ → ℕ → Prop} {A : ℕ → Prop}

lemma Used.ne_nx {a b : ℕ} (u : Used n E A a b) : a ≠ nx n b := fun h => u.ne (by rw [u.c₂, ← h])

/-- Only four edges leave the interval from `a + 1` to `b`. -/
lemma Core.cut (H : Core n E) {a b : ℕ} (u : Used n E A a b) {x y : ℕ} (h : E x y) (h1 : a < x) (h2 : x ≤ b)
    (h3 : y ≤ a ∨ b < y) :
    (x = a + 1 ∧ y = a) ∨ (x = b ∧ y = nx n b) ∨ (x = b ∧ y = a) ∨ (x = a + 1 ∧ y = nx n b) := by
  have hs := nx_spec n b
  have hne := u.ne_nx
  have hg := u.gap
  have hb := u.lt
  have hy := H.lt _ _ (H.symm _ _ h)
  have e₁ := u.e₁
  have e₂ := u.e₂
  by_cases hya : y = a
  · subst hya
    by_cases p : x = y + 1
    · exact Or.inl ⟨p, rfl⟩
    by_cases q : x = b
    · exact Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))
    exfalso
    rcases hs with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · rw [hs'] at e₂ hne
      have := H.once 0 (y + 1) y b y x (H.symm _ _ e₂) e₁ (H.symm _ _ h) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
    · rw [hs'] at e₂
      have := H.once (y + 1) (b + 1) b y x y e₂ (H.symm _ _ e₁) h (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
  by_cases hxb : x = b
  · subst hxb
    by_cases q : y = nx n x
    · exact Or.inr (Or.inl ⟨rfl, q⟩)
    exfalso
    rcases hs with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · rw [hs'] at e₂ hne q
      have := H.once 0 (a + 1) a x y x (H.symm _ _ e₂) e₁ (H.symm _ _ h) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
    · rw [hs'] at e₂ q
      have := H.once (a + 1) (x + 1) x a x y e₂ (H.symm _ _ e₁) h (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
  · have := H.once a b (a + 1) (nx n b) x y e₁ e₂ h (by omega) (by omega) (by omega) h1 (by omega) (by omega)
    omega

/-- The intervals of two used pairs are disjoint or nested. -/
lemma Core.laminar (H : Core n E) (hn : 5 ≤ n) {a b a' b' : ℕ} (u : Used n E A a b) (v : Used n E A a' b') :
    (a = a' ∧ b = b') ∨ b' < a ∨ b < a' ∨ (a < a' ∧ b' < b) ∨ (a' < a ∧ b < b') := by
  have hs := nx_spec n b
  have hs' := nx_spec n b'
  have hne := u.ne_nx
  have hne' := v.ne_nx
  have hg := u.gap
  have hb := u.lt
  have hg' := v.gap
  have hb' := v.lt
  have c1 := fun p q r => H.cut u v.e₁ (p : a < a') (q : a' ≤ b) (r : b' ≤ a ∨ b < b')
  have c2 := fun p q r => H.cut u (H.symm _ _ v.e₁) (p : a < b') (q : b' ≤ b) (r : a' ≤ a ∨ b < a')
  have c3 := fun p q r => H.cut u v.e₂ (p : a < a' + 1) (q : a' + 1 ≤ b) (r : nx n b' ≤ a ∨ b < nx n b')
  have c4 := fun p q r => H.cut u (H.symm _ _ v.e₂) (p : a < nx n b') (q : nx n b' ≤ b)
    (r : a' + 1 ≤ a ∨ b < a' + 1)
  generalize nx n b = s at *
  generalize nx n b' = s' at *
  clear u v
  by_contra hcon
  simp only [not_or, not_and] at hcon
  by_cases p1 : a < a' <;> by_cases p2 : b' ≤ b <;> omega

/-! ### Steps inside the two sides -/

/-- A step of an edge inside one side of the cut that ends in `W`. -/
def Mono (E : ℕ → ℕ → Prop) (A : ℕ → Prop) (W : Set ℕ) (u v : ℕ) : Prop := E u v ∧ (A u ↔ A v) ∧ v ∈ W

/-- Connected inside `W` and inside one side of the cut. -/
def Con (E : ℕ → ℕ → Prop) (A : ℕ → Prop) (W : Set ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (Mono E A W)

lemma Con.side {W : Set ℕ} {u v : ℕ} (h : Con E A W u v) : A u ↔ A v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih => exact ih.trans h.2.1

lemma Con.mem {W : Set ℕ} {u v : ℕ} (h : Con E A W u v) (hu : u ∈ W) : v ∈ W := by
  induction h with
  | refl => exact hu
  | tail _ h _ => exact h.2.2

/-- Project the steps to a smaller set. -/
lemma Con.map {W W' : Set ℕ} (ρ : ℕ → ℕ)
    (hρ : ∀ u v, u ∈ W → v ∈ W → E u v → (A u ↔ A v) → ρ u = ρ v ∨ (Mono E A W' (ρ u) (ρ v))) {u v : ℕ}
    (h : Con E A W u v) (hu : u ∈ W) : Con E A W' (ρ u) (ρ v) := by
  induction h with
  | refl => exact .refl
  | @tail b c h1 h2 ih =>
    rcases hρ b c (Con.mem h1 hu) h2.2.2 h2.1 h2.2.1 with e | e
    · rw [← e]; exact ih
    · exact ih.tail e

/-- A connection leaves a set by some edge. -/
lemma Con.exit {W : Set ℕ} {u v : ℕ} (h : Con E A W u v) (hu : u ∈ W) (P : ℕ → Prop) (h1 : P u) (h2 : ¬ P v) :
    ∃ x y, x ∈ W ∧ y ∈ W ∧ E x y ∧ (A u ↔ A x) ∧ (A u ↔ A y) ∧ P x ∧ ¬ P y := by
  induction h with
  | refl => exact absurd h1 h2
  | @tail b c h3 h4 ih =>
    by_cases hb : P b
    · exact ⟨b, c, Con.mem h3 hu, h4.2.2, h4.1, Con.side h3, (Con.side h3).trans h4.2.1, hb, h2⟩
    · exact ih hb

open Classical in
/-- Vertices of the interval of a used pair are connected inside it. -/
lemma Core.inside (H : Core n E) {W : Set ℕ} {a b : ℕ} (u : Used n E A a b) {x y : ℕ} (h : Con E A W x y)
    (hW : x ∈ W) (hx : a < x ∧ x ≤ b) (hy : a < y ∧ y ≤ b) : Con E A (Set.Icc (a + 1) b) x y := by
  have hg := u.gap
  have key := Con.map (E := E) (A := A) (W := W) (W' := Set.Icc (a + 1) b)
    (fun v => if a < v ∧ v ≤ b then v else if (A v ↔ A a) then b else a + 1) (by
      intro p q _ _ e c
      by_cases hp : a < p ∧ p ≤ b <;> by_cases hq : a < q ∧ q ≤ b
      · right
        rw [ite_eq_left hp, ite_eq_left hq]
        exact ⟨e, c, ⟨by omega, hq.2⟩⟩
      · left
        rw [ite_eq_left hp, ite_eq_right hq]
        have k := H.cut u e hp.1 hp.2 (by omega)
        have h1 := u.c₁
        have h2 := u.c₂
        have h3 := u.ne
        rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd c.symm h3
        · exact absurd (by tauto) h3
        · rw [ite_eq_left Iff.rfl]
        · rw [ite_eq_right (by tauto)]
      · left
        rw [ite_eq_right hp, ite_eq_left hq]
        have k := H.cut u (H.symm _ _ e) hq.1 hq.2 (by omega)
        have h1 := u.c₁
        have h2 := u.c₂
        have h3 := u.ne
        rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd c h3
        · exact absurd (by tauto) h3
        · rw [ite_eq_left Iff.rfl]
        · rw [ite_eq_right (by tauto)]
      · left
        rw [ite_eq_right hp, ite_eq_right hq]
        simp only [c]) h hW
  simpa only [ite_eq_left hx, ite_eq_left hy] using key

/-- Interleaved connections of the two sides contain a used pair. -/
lemma Core.interleave (H : Core n E) {W : Set ℕ} {k i j l : ℕ} (hi : i ∈ W) (hk : k ∈ W)
    (h1 : Con E A W i l) (h2 : Con E A W k j) (hc : ¬ (A i ↔ A j)) (hki : k < i) (hij : i < j) (hjl : j < l) :
    ∃ a b, Used n E A a b ∧ a ∈ W ∧ b ∈ W ∧ a + 1 ∈ W ∧ nx n b ∈ W := by
  obtain ⟨u, v, u1, v1, e, cu, cv, pu, pv⟩ := h1.exit hi (fun x => k < x ∧ x < j) ⟨hki, hij⟩ (by omega)
  have hkj := h2.side
  have hc' : ¬ (A i ↔ A k) := fun h => hc (h.trans hkj)
  have mk : ∀ u v w z, u ∈ W → v ∈ W → w ∈ W → z ∈ W → E u v → E w z → (A i ↔ A u) → (A i ↔ A v) →
      (A k ↔ A w) → (A k ↔ A z) → u < w → w < v → (z < u ∨ v < z) →
      ∃ a b, Used n E A a b ∧ a ∈ W ∧ b ∈ W ∧ a + 1 ∈ W ∧ nx n b ∈ W := by
    intro u v w z u1 v1 w1 z1 e e' cu cv cw cz h1 h2 h3
    have hv := H.lt _ _ (H.symm _ _ e)
    have hz := H.lt _ _ (H.symm _ _ e')
    rcases H.quad u v w z e e' h1 h2 h3 with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rw [p1] at h2 cw e' w1
      rw [p2] at cz e' z1
      exact ⟨u, v, ⟨by omega, hv, e, e', cu.symm.trans cv, cw.symm.trans cz,
        fun h => hc' (cu.trans (h.trans cw.symm))⟩, u1, v1, w1, z1⟩
    · rcases h3 with h3 | h3
      · have q1 : u = z + 1 := by have := nx_spec n z; omega
        have q2 : v = nx n w := by have := nx_spec n w; omega
        rw [q1] at h1 cu e u1
        rw [q2] at cv e v1
        exact ⟨z, w, ⟨by omega, by omega, H.symm _ _ e', e, cz.symm.trans cw, cu.symm.trans cv,
          fun h => hc' (cu.trans (h.symm.trans cz.symm))⟩, z1, w1, u1, v1⟩
      · rw [p1] at h3 cv e v1
        rw [p2] at h1 cu e u1
        exact ⟨w, z, ⟨by omega, hz, e', H.symm _ _ e, cw.symm.trans cz, cv.symm.trans cu,
          fun h => hc' (cv.trans (h.symm.trans cw.symm))⟩, w1, z1, v1, u1⟩
  have n1 : v ≠ k := fun h => hc' (h ▸ cv)
  have n2 : v ≠ j := fun h => hc (h ▸ cv)
  have dif : ∀ s t, (A i ↔ A s) → (A k ↔ A t) → s ≠ t := fun s t hs ht h => hc' (hs.trans (h ▸ ht.symm))
  rcases lt_or_ge v k with hv | hv
  · obtain ⟨w, z, w1, z1, e', cw, cz, pw, pz⟩ := h2.exit hk (fun x => v < x ∧ x < u) (by omega) (by omega)
    have := dif _ _ cu cz
    have := dif _ _ cv cz
    exact mk v u w z v1 u1 w1 z1 (H.symm _ _ e) e' cv cu cw cz pw.1 pw.2 (by omega)
  · obtain ⟨w, z, w1, z1, e', cw, cz, pw, pz⟩ := h2.exit hk (fun x => ¬ (u < x ∧ x < v)) (by omega) (by omega)
    have := dif _ _ cu cw
    have := dif _ _ cv cw
    rw [not_not] at pz
    exact mk u v z w u1 v1 z1 w1 e (H.symm _ _ e') cu cv cz cw pz.1 pz.2 (by omega)

/-! ### One region -/

open Classical in
/-- Steps from `x` to `y` along the cycle that change sides. -/
noncomputable def chg (A : ℕ → Prop) (x y : ℕ) : Finset ℕ := {i ∈ Ico x y | ¬ (A i ↔ A (i + 1))}

lemma Core.cut_mono (H : Core n E) {a b : ℕ} (u : Used n E A a b) {x y : ℕ} (h : E x y) (c : A x ↔ A y)
    (h1 : a < x) (h2 : x ≤ b) (h3 : y ≤ a ∨ b < y) :
    (y = a ∧ (A x ↔ A a)) ∨ (y = nx n b ∧ ¬ (A x ↔ A a)) := by
  rcases H.cut u h h1 h2 h3 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · rw [p, q] at c
    exact absurd c.symm u.ne
  · rw [p, q] at c
    exact absurd (u.c₁.trans (c.trans u.c₂.symm)) u.ne
  · rw [p, q] at c
    rw [p]
    exact Or.inl ⟨q, c⟩
  · rw [p, q] at c
    rw [p]
    exact Or.inr ⟨q, fun h => u.ne h.symm⟩

/-- If every used pair inside an interval changes sides at most `G` times, the interval does not change
sides often. -/
lemma Core.window (H : Core n E) (hn : 5 ≤ n) {x y L G : ℕ} (ℓ : ℕ → Fin L)
    (hℓ : ∀ u ∈ Set.Icc x y, ∀ v ∈ Set.Icc x y, ℓ u = ℓ v → Con E A (Set.Icc x y) u v)
    (hG : ∀ a b, Used n E A a b → x ≤ a → b ≤ y → nx n b ≤ y → x ≤ nx n b → #(chg A (a + 1) b) ≤ G) :
    #(chg A x y) ≤ (2 * L + 1) * (G + 2) + 2 * L := by
  classical
  let In : ℕ × ℕ → Prop := fun p => Used n E A p.1 p.2 ∧ x ≤ p.1 ∧ p.2 ≤ y ∧ nx n p.2 ≤ y ∧ x ≤ nx n p.2
  let C : Finset (ℕ × ℕ) := {p ∈ range n ×ˢ range n | In p ∧ ∀ q, In q → ¬ (q.1 < p.1 ∧ p.2 < q.2)}
  have hC : ∀ p ∈ C, In p ∧ ∀ q, In q → ¬ (q.1 < p.1 ∧ p.2 < q.2) := fun p hp => (mem_filter.1 hp).2
  have hr : ∀ p, In p → p ∈ range n ×ˢ range n := by
    intro p hp
    have := hp.1.gap
    have := hp.1.lt
    rw [mem_product, mem_range, mem_range]
    omega
  have hmax : ∀ q, In q → ∃ p ∈ C, p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    intro q hq
    obtain ⟨p, hp, hp'⟩ := exists_max_image {p ∈ range n ×ˢ range n | In p ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2}
      (fun p => p.2 - p.1) ⟨q, mem_filter.2 ⟨hr q hq, hq, le_rfl, le_rfl⟩⟩
    obtain ⟨p1, p2, p3⟩ := mem_filter.1 hp
    refine ⟨p, mem_filter.2 ⟨p1, p2, fun r hr' hh => ?_⟩, p3⟩
    have := hp' r (mem_filter.2 ⟨hr r hr', hr', by omega, by omega⟩)
    have := p2.1.gap
    omega
  have hdis : ∀ p ∈ C, ∀ q ∈ C, p = q ∨ q.2 < p.1 ∨ p.2 < q.1 := by
    intro p hp q hq
    have hp := hC p hp
    have hq := hC q hq
    have h1 := hp.2 q hq.1
    have h2 := hq.2 p hp.1
    rcases H.laminar hn hp.1.1 hq.1.1 with h | h | h | h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h h2
    · exact absurd h h1
  let X : Finset ℕ := {v ∈ Icc x y | ∀ p ∈ C, ¬ (p.1 < v ∧ v ≤ p.2)}
  have hX : ∀ v, v ∈ X ↔ (x ≤ v ∧ v ≤ y) ∧ ∀ p ∈ C, ¬ (p.1 < v ∧ v ≤ p.2) := fun v => by
    rw [mem_filter, mem_Icc]
  have hXa : ∀ p ∈ C, p.1 ∈ X := by
    intro p hp
    have h := (hC p hp).1
    have := h.1.gap
    obtain ⟨_, h2, h3, _, _⟩ := h
    refine (hX _).2 ⟨by omega, fun q hq hh => ?_⟩
    rcases hdis p hp q hq with rfl | h | h <;> omega
  have hXb : ∀ p ∈ C, nx n p.2 ∈ X := by
    intro p hp
    have h := (hC p hp).1
    have := h.1.gap
    have hs := nx_spec n p.2
    obtain ⟨_, h2, h3, h4, h5⟩ := h
    refine (hX _).2 ⟨by omega, fun q hq hh => ?_⟩
    rcases hdis p hp q hq with rfl | h | h <;> omega
  -- connections project to the region
  have proj : ∀ u ∈ X, ∀ v ∈ X, Con E A (Set.Icc x y) u v → Con E A {v | v ∈ X} u v := by
    intro u hu v hv h
    let ρ : ℕ → ℕ := fun v =>
      if h : ∃ p ∈ C, p.1 < v ∧ v ≤ p.2 then (if (A v ↔ A h.choose.1) then h.choose.1 else nx n h.choose.2) else v
    have r1 : ∀ v ∈ X, ρ v = v := fun v hv => dite_eq_right (by
      rintro ⟨p, hp, hp'⟩
      exact ((hX v).1 hv).2 p hp hp')
    have r2 : ∀ v, ∀ p ∈ C, p.1 < v → v ≤ p.2 → ρ v = if (A v ↔ A p.1) then p.1 else nx n p.2 := by
      intro v p hp h1 h2
      have h : ∃ p ∈ C, p.1 < v ∧ v ≤ p.2 := ⟨p, hp, h1, h2⟩
      have e : h.choose = p := by
        have hs := h.choose_spec
        rcases hdis _ hs.1 p hp with e | e | e
        · exact e
        · omega
        · omega
      show dite _ _ _ = _
      rw [dite_eq_left h, e]
    have r3 : ∀ u v, E u v → (A u ↔ A v) → ∀ p ∈ C, p.1 < u → u ≤ p.2 → ρ u = ρ v := by
      intro u v e c p hp h1 h2
      rw [r2 u p hp h1 h2]
      by_cases hv : p.1 < v ∧ v ≤ p.2
      · rw [r2 v p hp hv.1 hv.2]
        simp only [c]
      · rcases H.cut_mono (hC p hp).1.1 e c h1 h2 (by omega) with ⟨rfl, k⟩ | ⟨rfl, k⟩
        · rw [ite_eq_left k, r1 _ (hXa p hp)]
        · rw [ite_eq_right k, r1 _ (hXb p hp)]
    have := Con.map (W' := {v | v ∈ X}) ρ (by
      intro a b ha hb e c
      by_cases p1 : a ∈ X
      · by_cases p2 : b ∈ X
        · right
          rw [r1 a p1, r1 b p2]
          exact ⟨e, c, p2⟩
        · left
          rw [hX] at p2
          have hb' : x ≤ b ∧ b ≤ y := hb
          simp only [hb', true_and, not_forall, not_not] at p2
          obtain ⟨p, hp, h⟩ := p2
          exact (r3 b a (H.symm _ _ e) c.symm p hp h.1 h.2).symm
      · left
        rw [hX] at p1
        have ha' : x ≤ a ∧ a ≤ y := ha
        simp only [ha', true_and, not_forall, not_not] at p1
        obtain ⟨p, hp, h⟩ := p1
        exact r3 a b e c p hp h.1 h.2) h ((hX u).1 hu).1
    rwa [r1 u hu, r1 v hv] at this
  have lab : ∀ u ∈ X, ∀ v ∈ X, ℓ u = ℓ v → Con E A {v | v ∈ X} u v := fun u hu v hv e =>
    proj u hu v hv (hℓ u ((hX u).1 hu).1 v ((hX v).1 hv).1 e)
  let D : ℕ → ℕ → Prop := fun i j => i ∈ X ∧ j ∈ X ∧ ¬ (A i ↔ A j)
  have hP := changes_le X ℓ D (fun i j h e => h.2.2 (lab i h.1 j h.2.1 e).side) (by
    intro k hk i hi j hj l hl hki hij hjl hd e1 e2
    obtain ⟨a, b, u, ha, hb, ha', hb'⟩ := H.interleave (W := {v | v ∈ X}) hi hk (lab i hi l hl e2)
      (lab k hk j hj e1) hd.2.2 hki hij hjl
    have xa := (hX _).1 ha
    have xb := (hX _).1 hb
    have xs := (hX _).1 hb'
    obtain ⟨p, hp, h1, h2⟩ := hmax (a, b) ⟨u, xa.1.1, xb.1.2, xs.1.2, xs.1.1⟩
    have := u.gap
    simp only at h1 h2
    exact ((hX _).1 ha').2 p hp (by omega))
  set P := {i ∈ X | ∃ i' ∈ X, i < i' ∧ (∀ t ∈ X, i < t → i' ≤ t) ∧ D i i'} with hPdef
  replace hP : #P ≤ 2 * L := by convert hP
  have inj : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q := by
    intro p hp q hq e
    have := (hC p hp).1.1.gap
    have := (hC q hq).1.1.gap
    rcases hdis p hp q hq with h | h | h
    · exact h
    · omega
    · omega
  have hC1 : #{p ∈ C | p.2 + 1 ≠ n} ≤ #P := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨hp, hs⟩ := mem_filter.1 hp
      have e : nx n p.2 = p.2 + 1 := by have := nx_spec n p.2; omega
      have u := (hC p hp).1.1
      have := u.gap
      refine mem_filter.2 ⟨hXa p hp, nx n p.2, hXb p hp, by omega, fun t ht h => ?_, hXa p hp, hXb p hp,
        fun h => u.ne (h.trans u.c₂.symm)⟩
      have := ((hX t).1 ht).2 p hp
      omega
    · exact inj p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 e
  have hC2 : #{p ∈ C | ¬ p.2 + 1 ≠ n} ≤ 1 := by
    refine card_le_one.2 fun p hp q hq => ?_
    obtain ⟨hp, hs⟩ := mem_filter.1 hp
    obtain ⟨hq, ht⟩ := mem_filter.1 hq
    have := (hC p hp).1.1.gap
    have := (hC q hq).1.1.gap
    rcases hdis p hp q hq with h | h | h
    · exact h
    · omega
    · omega
  have hC3 : #C ≤ 2 * L + 1 := by
    rw [← card_filter_add_card_filter_not (s := C) (fun p => p.2 + 1 ≠ n)]
    exact add_le_add (hC1.trans hP) hC2
  have hsub : chg A x y ⊆ (P ∪ C.image Prod.fst) ∪ (C.image Prod.snd ∪ C.biUnion fun p => chg A (p.1 + 1) p.2) := by
    intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.1 hi
    rw [mem_Ico] at hi
    rw [mem_union, mem_union, mem_union, mem_image, mem_image, mem_biUnion]
    by_cases h1 : i ∈ X
    · left
      by_cases h2 : i + 1 ∈ X
      · left
        exact mem_filter.2 ⟨h1, i + 1, h2, by omega, fun t _ h => h, h1, h2, hne⟩
      · right
        rw [hX] at h2
        have hb' : x ≤ i + 1 ∧ i + 1 ≤ y := by omega
        simp only [hb', true_and, not_forall, not_not] at h2
        obtain ⟨p, hp, h⟩ := h2
        have := ((hX i).1 h1).2 p hp
        exact ⟨p, hp, by omega⟩
    · right
      rw [hX] at h1
      have hb' : x ≤ i ∧ i ≤ y := by omega
      simp only [hb', true_and, not_forall, not_not] at h1
      obtain ⟨p, hp, h⟩ := h1
      by_cases e : p.2 = i
      · exact Or.inl ⟨p, hp, e⟩
      · exact Or.inr ⟨p, hp, mem_filter.2 ⟨mem_Ico.2 (by omega), hne⟩⟩
  have b1 : #(C.biUnion fun p => chg A (p.1 + 1) p.2) ≤ #C * G :=
    card_biUnion_le_card_mul _ _ _ fun p hp => by
      have h := (hC p hp).1
      exact hG _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  calc #(chg A x y) ≤ _ := card_le_card hsub
    _ ≤ (#P + #(C.image Prod.fst)) + (#(C.image Prod.snd) + #(C.biUnion fun p => chg A (p.1 + 1) p.2)) :=
      (card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _))
    _ ≤ (2 * L + #C) + (#C + #C * G) :=
      add_le_add (add_le_add hP card_image_le) (add_le_add card_image_le b1)
    _ = #C * (G + 2) + 2 * L := by ring
    _ ≤ (2 * L + 1) * (G + 2) + 2 * L := Nat.add_le_add_right (Nat.mul_le_mul_right _ hC3) _

/-! ### Nested intervals -/

/-- A chain of `d` nested used pairs around the interval from `a + 1` to `b`, not passing the step from
`n - 1` to `0`. -/
def Nest (n : ℕ) (E : ℕ → ℕ → Prop) (A : ℕ → Prop) (d a b : ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, x 0 = 0 ∧ y 0 = n - 1 ∧ x d ≤ a + 1 ∧ b ≤ y d ∧
    ∀ j < d, x j < x (j + 1) ∧ y (j + 1) < y j ∧ ∃ c, x (j + 1) = c + 1 ∧ Used n E A c (y (j + 1))

lemma Nest.step {d a b a' b' : ℕ} (h : Nest n E A d a b) (u : Used n E A a' b') (ha : a < a') (hb : b' < b) :
    Nest n E A (d + 1) a' b' := by
  obtain ⟨x, y, x0, y0, xa, yb, hs⟩ := h
  refine ⟨fun j => if j ≤ d then x j else a' + 1, fun j => if j ≤ d then y j else b', by simpa using x0,
    by simpa using y0, by simp, by simp, fun j hj => ?_⟩
  rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
  · simpa only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] using hs j h
  · simp only [le_refl, ite_true, ite_eq_right (Nat.not_succ_le_self j)]
    exact ⟨by omega, by omega, a', rfl, u⟩

/-- The bound on the number of changes inside `r` levels of used pairs, with `L` labels. -/
def levels (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (2 * L + 1) * (levels L r + 2) + 2 * L

lemma Core.chain (H : Core n E) (hn : 5 ≤ n) {m L : ℕ} (ℓ : ℕ → Fin L)
    (hℓ : ∀ u < n, ∀ v < n, ℓ u = ℓ v → Con E A (Set.Icc 0 (n - 1)) u v)
    (hm : ∀ a b, Used n E A a b → ¬ Nest n E A m a b) :
    ∀ r d a b, d + r = m → Used n E A a b → Nest n E A d a b → #(chg A (a + 1) b) ≤ levels L r := by
  intro r
  induction r with
  | zero =>
    intro d a b e u h
    obtain rfl : d = m := by omega
    exact absurd h (hm a b u)
  | succ r ih =>
    intro d a b e u h
    have hb := u.lt
    refine H.window hn ℓ (fun p hp q hq hpq => ?_) (fun a' b' u' h1 h2 h3 h4 => ?_)
    · have hp' : a + 1 ≤ p ∧ p ≤ b := hp
      have hq' : a + 1 ≤ q ∧ q ≤ b := hq
      exact H.inside u (hℓ p (by omega) q (by omega) hpq) ⟨by omega, by omega⟩ hp' hq'
    · have := nx_spec n b'
      exact ih (d + 1) a' b' (by omega) u' (h.step u' (by omega) (by omega))

/-- The whole cycle. -/
lemma Core.whole (H : Core n E) (hn : 5 ≤ n) {m L : ℕ} (ℓ : ℕ → Fin L)
    (hℓ : ∀ u < n, ∀ v < n, ℓ u = ℓ v → Con E A (Set.Icc 0 (n - 1)) u v)
    (hm : ∀ a b, Used n E A a b → ¬ Nest n E A m a b) : #(chg A 0 (n - 1)) ≤ levels L (m + 1) :=
  H.window hn ℓ
    (fun p hp q hq e => by
      have hp' : 0 ≤ p ∧ p ≤ n - 1 := hp
      have hq' : 0 ≤ q ∧ q ≤ n - 1 := hq
      exact hℓ p (by omega) q (by omega) e)
    (fun a b u _ _ _ _ => H.chain hn ℓ hℓ hm m 0 a b (by omega) u
      ⟨fun _ => 0, fun _ => n - 1, rfl, rfl, by simp, by have := u.lt; show b ≤ n - 1; omega, by simp⟩)

end Core

/-! ### The crossed ladder -/

section Main

variable {n : ℕ} {S : SimpleGraph (Fin n)}

/-- The edges of `S` in terms of natural numbers. -/
def NE (S : SimpleGraph (Fin n)) (u v : ℕ) : Prop := ∃ (hu : u < n) (hv : v < n), S.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- A path along the cycle inside one fibre. -/
lemma fibre_walk (hc : ∀ i j, CycAdj i j → S.Adj i j) {K : Type*} (φ : Fin n → K) (k : K) (u : ℕ) :
    ∀ (r : ℕ) (hr : u + r < n), (∀ t : Fin n, u ≤ t.val → t.val ≤ u + r → φ t = k) →
      ∃ q : S.Walk ⟨u, by omega⟩ ⟨u + r, hr⟩, ∀ d ∈ q.darts, φ d.fst = k ∧ φ d.snd = k := by
  intro r
  induction r with
  | zero => intro _ _; exact ⟨.nil, by simp⟩
  | succ r ih =>
    intro hr h
    obtain ⟨q, hq⟩ := ih (by omega) fun t h1 h2 => h t h1 (by omega)
    have e : S.Adj ⟨u + r, by omega⟩ ⟨u + (r + 1), hr⟩ := hc _ _ (Or.inl rfl)
    refine ⟨q.concat e, fun d hd => ?_⟩
    rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hq d hd
    · exact ⟨h _ (Nat.le_add_right _ _) (Nat.le_succ _), h _ (Nat.le_add_right _ _) le_rfl⟩

/-- A chain of nested used pairs gives a crossed ladder. -/
lemma Nest.model (hc : ∀ i j, CycAdj i j → S.Adj i j) {A : ℕ → Prop} {d a b : ℕ}
    (h : Nest n (NE S) A (d + 1) a b) : ∃ φ, Model S (XL (d + 2)) φ := by
  classical
  obtain ⟨x, y, x0, y0, -, -, hs⟩ := h
  have hlast : x (d + 1) < y (d + 1) := by
    obtain ⟨_, _, c, e, u⟩ := hs d (by omega)
    have := u.gap
    omega
  -- the innermost interval is split after its first vertex
  obtain ⟨X, Y, X0, Y0, hXY, hst, hu⟩ : ∃ X Y : ℕ → ℕ, X 0 = 0 ∧ Y 0 = n - 1 ∧ X (d + 2) = Y (d + 2) + 1 ∧
      (∀ j < d + 2, X j < X (j + 1) ∧ Y (j + 1) < Y j) ∧
      ∀ j < d + 1, ∃ c, X (j + 1) = c + 1 ∧ Used n (NE S) A c (Y (j + 1)) := by
    refine ⟨fun j => if j ≤ d + 1 then x j else x (d + 1) + 1, fun j => if j ≤ d + 1 then y j else x (d + 1),
      by simpa using x0, by simpa using y0, by simp, fun j hj => ?_, fun j hj => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
      · have := hs j h
        simp only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
        exact ⟨this.1, this.2.1⟩
      · simp only [le_refl, ite_true, ite_eq_right (Nat.not_succ_le_self (d + 1))]
        exact ⟨by omega, hlast⟩
    · simp only [ite_eq_left (Nat.succ_le_of_lt hj)]
      exact (hs j hj).2.2
  have mono : ∀ j ≤ d + 2, ∀ i ≤ j, X i ≤ X j ∧ Y j ≤ Y i := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      intro hj i hi
      rcases hi.lt_or_eq with h | rfl
      · have := ih (by omega) i (by omega)
        have := hst j (by omega)
        omega
      · exact ⟨le_rfl, le_rfl⟩
  -- the pieces
  let Pc : Fin (d + 2) × Bool → ℕ → Prop := fun k v =>
    if k.2 then X k.1 ≤ v ∧ v < X (k.1 + 1) else Y (k.1 + 1) < v ∧ v ≤ Y k.1
  have Pt : ∀ (j : Fin (d + 2)) v, Pc (j, true) v ↔ X j ≤ v ∧ v < X (j + 1) := fun j v => by simp [Pc]
  have Pf : ∀ (j : Fin (d + 2)) v, Pc (j, false) v ↔ Y (j + 1) < v ∧ v ≤ Y j := fun j v => by simp [Pc]
  have hex : ∀ v < n, ∃ k, Pc k v := by
    intro v hv
    have : ∀ j ≤ d + 2, (∃ k, Pc k v) ∨ (X j ≤ v ∧ v ≤ Y j) := by
      intro j
      induction j with
      | zero => intro _; right; omega
      | succ j ih =>
        intro hj
        rcases ih (by omega) with h | h
        · exact Or.inl h
        · by_cases h1 : v < X (j + 1)
          · exact Or.inl ⟨(⟨j, by omega⟩, true), (Pt _ _).2 ⟨h.1, h1⟩⟩
          · by_cases h2 : Y (j + 1) < v
            · exact Or.inl ⟨(⟨j, by omega⟩, false), (Pf _ _).2 ⟨h2, h.2⟩⟩
            · exact Or.inr ⟨by omega, by omega⟩
    rcases this (d + 2) le_rfl with h | h
    · exact h
    · omega
  have huniq : ∀ k k' v, Pc k v → Pc k' v → k = k' := by
    rintro ⟨⟨j, hj⟩, s⟩ ⟨⟨j', hj'⟩, s'⟩ v h h'
    have m1 := mono (d + 2) le_rfl (j + 1) (by omega)
    have m2 := mono (d + 2) le_rfl (j' + 1) (by omega)
    have key : ∀ i i', i < d + 2 → i' < d + 2 → i < i' → X (i + 1) ≤ X i' ∧ Y i' ≤ Y (i + 1) :=
      fun i i' _ _ h => mono i' (by omega) (i + 1) (by omega)
    have e : j = j' ∨ j < j' ∨ j' < j := by omega
    cases s <;> cases s' <;> simp only [Pt, Pf] at h h'
    · rcases e with rfl | e | e
      · rfl
      · have := key _ _ hj hj' e; omega
      · have := key _ _ hj' hj e; omega
    · omega
    · omega
    · rcases e with rfl | e | e
      · rfl
      · have := key _ _ hj hj' e; omega
      · have := key _ _ hj' hj e; omega
  choose f hf using fun v : Fin n => hex v.val v.isLt
  have hfk : ∀ k (v : Fin n), Pc k v → f v = k := fun k v h => huniq _ _ _ (hf v) h
  have hlt : ∀ k v, Pc k v → v < n := by
    rintro ⟨⟨j, hj⟩, s⟩ v h
    have m1 := mono (d + 2) le_rfl (j + 1) (by omega)
    have m2 := mono (j + 1) (by omega) 0 (by omega)
    have m3 := mono j (by omega) 0 (by omega)
    have := hst 0 (by omega)
    cases s <;> simp only [Pt, Pf] at h <;> omega
  have hconv : ∀ k u v t, Pc k u → Pc k v → u ≤ t → t ≤ v → Pc k t := by
    rintro ⟨j, s⟩ u v t h1 h2 h3 h4
    cases s <;> simp only [Pt, Pf] at h1 h2 ⊢ <;> omega
  have walk : ∀ u v : Fin n, u.val ≤ v.val → f u = f v →
      ∃ q : S.Walk u v, ∀ d ∈ q.darts, f d.fst = f u ∧ f d.snd = f u := by
    intro u v huv e
    have := fibre_walk hc f (f u) u.val (v.val - u.val) (by omega) fun t h1 h2 =>
      hfk _ t (hconv _ _ _ _ (hf u) (e ▸ hf v) h1 (by omega))
    have e2 : (⟨u.val + (v.val - u.val), by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
    rwa [e2] at this
  -- all edges between consecutive columns
  have four : ∀ (j : ℕ) (hj : j + 1 < d + 2) (s s' : Bool), ∃ u v : Fin n,
      f u = (⟨j, by omega⟩, s) ∧ f v = (⟨j + 1, hj⟩, s') ∧ S.Adj u v := by
    intro j hj s s'
    obtain ⟨c, hcX, u⟩ := hu j (by omega)
    have s0 := hst j (by omega)
    have s1 := hst (j + 1) hj
    have hY : Y (j + 1) + 1 < n := by
      have := mono j (by omega) 0 (by omega)
      omega
    have hnx : nx n (Y (j + 1)) = Y (j + 1) + 1 := by have := nx_spec n (Y (j + 1)); omega
    have p1 : Pc (⟨j, by omega⟩, true) c := (Pt _ _).2 ⟨by simp; omega, by simp; omega⟩
    have p2 : Pc (⟨j, by omega⟩, false) (Y (j + 1) + 1) := (Pf _ _).2 ⟨by simp, by simp; omega⟩
    have p3 : Pc (⟨j + 1, hj⟩, true) (c + 1) := (Pt _ _).2 ⟨by simp; omega, by simp; omega⟩
    have p4 : Pc (⟨j + 1, hj⟩, false) (Y (j + 1)) := (Pf _ _).2 ⟨by simp; omega, by simp⟩
    have e₂ := u.e₂
    rw [hnx] at e₂
    obtain ⟨_, _, e₁⟩ := u.e₁
    obtain ⟨_, _, e₂⟩ := e₂
    cases s <;> cases s'
    · exact ⟨⟨_, hlt _ _ p2⟩, ⟨_, hlt _ _ p4⟩, hfk _ _ p2, hfk _ _ p4, hc _ _ (Or.inr (Or.inl rfl))⟩
    · exact ⟨⟨_, hlt _ _ p2⟩, ⟨_, hlt _ _ p3⟩, hfk _ _ p2, hfk _ _ p3, e₂.symm⟩
    · exact ⟨⟨_, hlt _ _ p1⟩, ⟨_, hlt _ _ p4⟩, hfk _ _ p1, hfk _ _ p4, e₁⟩
    · exact ⟨⟨_, hlt _ _ p1⟩, ⟨_, hlt _ _ p3⟩, hfk _ _ p1, hfk _ _ p3, hc _ _ (Or.inl rfl)⟩
  refine ⟨f, ⟨fun u v e => ?_, ?_, ?_⟩⟩
  · rcases le_total u.val v.val with h | h
    · exact walk u v h e
    · obtain ⟨q, hq⟩ := walk v u h e.symm
      refine ⟨q.reverse, fun d hd => ?_⟩
      rw [SimpleGraph.Walk.mem_darts_reverse] at hd
      have := hq _ hd
      rw [e]
      exact ⟨this.2, this.1⟩
  · rintro ⟨⟨j, hj⟩, s⟩ ⟨⟨j', hj'⟩, s'⟩ (h | h)
    · simp only at h
      subst h
      exact four j hj' s s'
    · simp only at h
      subst h
      obtain ⟨u, v, h1, h2, h3⟩ := four j' hj s' s
      exact ⟨v, u, h2, h1, h3.symm⟩
  · rintro ⟨⟨j, hj⟩, s⟩
    have := hst j hj
    cases s
    · have p : Pc (⟨j, hj⟩, false) (Y j) := (Pf _ _).2 ⟨this.2, le_rfl⟩
      exact ⟨⟨_, hlt _ _ p⟩, hfk _ _ p⟩
    · have p : Pc (⟨j, hj⟩, true) (X j) := (Pt _ _).2 ⟨le_rfl, this.1⟩
      exact ⟨⟨_, hlt _ _ p⟩, hfk _ _ p⟩

/-! ### The theorem -/

lemma TypeOne.core (h : TypeOne S) : Core n (NE S) := by
  have sym : ∀ u v, NE S u v → NE S v u := fun u v ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩
  have cr : ∀ u v w z : Fin n, S.Adj u v → S.Adj w z → u.val < w.val → w.val < v.val →
      (z.val < u.val ∨ v.val < z.val) → Chord S u v ∧ Chord S w z ∧ Crosses u v w z := by
    intro u v w z e e' h1 h2 h3
    have := u.isLt
    have := v.isLt
    have := w.isLt
    have := z.isLt
    refine ⟨⟨e, ?_⟩, ⟨e', ?_⟩, ?_⟩
    · unfold CycAdj; omega
    · unfold CycAdj; omega
    · unfold Crosses Between
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨sym, fun u v ⟨h1, _⟩ => h1, ?_, ?_⟩
  · rintro u v w z w' z' ⟨hu, hv, e⟩ ⟨hw, hz, e'⟩ ⟨hw', hz', e''⟩ a1 a2 a3 b1 b2 b3
    obtain ⟨c1, c2, c3⟩ := cr _ _ _ _ e e' a1 a2 a3
    obtain ⟨_, d2, d3⟩ := cr _ _ _ _ e e'' b1 b2 b3
    have := h.once _ _ _ _ _ _ c1 c2 d2 c3 d3
    simp only [Sym2.eq_iff, Fin.mk.injEq] at this
    omega
  · rintro u v w z ⟨hu, hv, e⟩ ⟨hw, hz, e'⟩ a1 a2 a3
    obtain ⟨c1, c2, c3⟩ := cr _ _ _ _ e e' a1 a2 a3
    have := h.quad _ _ _ _ c1 c2 c3
    unfold CycAdj at this
    simp only at this
    have := nx_spec n v
    have := nx_spec n z
    omega

lemma isTour_refCycle (hn : 3 ≤ n) : IsTour (refCycle n) :=
  tour_of_list (List.nodup_finRange n) List.mem_finRange (by rw [List.length_finRange]; exact hn)

lemma con_of_steps {B : Finset (Fin n)} {A : ℕ → Prop} (hB : ∀ s ∈ B, ∀ t ∈ B, (A s.val ↔ A t.val))
    {x y : Fin n}    (h : Relation.ReflTransGen (Step S B) x y) (hx : x ∈ B) :
    Con (NE S) A (Set.Icc 0 (n - 1)) x.val y.val ∧ y ∈ B := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | @tail b c _ hbc ih =>
    exact ⟨ih.1.tail ⟨⟨b.isLt, c.isLt, hbc.1⟩, hB _ ih.2 _ hbc.2, Nat.zero_le _, Nat.le_sub_one_of_lt c.isLt⟩,
      hbc.2⟩

open Classical in
lemma mem_chg {A : ℕ → Prop} {x y i : ℕ} : i ∈ chg A x y ↔ (x ≤ i ∧ i < y) ∧ ¬ (A i ↔ A (i + 1)) := by
  unfold chg
  rw [mem_filter, mem_Ico]

open Classical in
lemma cross_le_card {V : Type*} {C T : Finset (Sym2 V)} {A : Finset V}
    (h : ∀ e ∈ C, (∃ u ∈ e, u ∈ A) → (∃ u ∈ e, u ∉ A) → e ∈ T) : cross C A ≤ #T :=
  card_le_card fun e he => h e (mem_filter.1 he).1 (mem_filter.1 he).2.1 (mem_filter.1 he).2.2

lemma cross_refCycle (hn : 3 ≤ n) (A : Finset (Fin n)) :
    cross (refCycle n) A ≤ #(chg (fun v => ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ A) 0 (n - 1)) + 1 := by
  classical
  let g : ℕ → Sym2 (Fin n) := fun i => s(⟨i % n, Nat.mod_lt _ (by omega)⟩, ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩)
  refine (cross_le_card (T := (insert (n - 1) (chg (fun v => ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ A) 0 (n - 1))).image g)
    ?_).trans (card_image_le.trans (card_insert_le _ _))
  intro e he hA hA'
  simp only [refCycle, edgeSet, List.mem_toFinset, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  obtain ⟨i, hi, rfl⟩ := (mem_carcs_iff p).1 hp
  rw [List.length_finRange] at hi
  have e : g i = s((List.finRange n)[i], (List.finRange n)[(i + 1) % (List.finRange n).length]'
      (Nat.mod_lt _ (by rw [List.length_finRange]; omega))) := by
    simp [g, Nat.mod_eq_of_lt hi]
  refine mem_image.2 ⟨i, ?_, e⟩
  by_cases h : i = n - 1
  · rw [h]; exact mem_insert_self _ _
  · refine mem_insert_of_mem (mem_chg.2 ⟨by omega, fun hh => ?_⟩)
    rw [← e] at hA hA'
    simp only [g, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show i + 1 < n by omega)] at hA hA'
    obtain ⟨u, hu, hu'⟩ := hA
    obtain ⟨v, hv, hv'⟩ := hA'
    rw [Sym2.mem_iff] at hu hv
    have k1 : (⟨i, hi⟩ : Fin n) ∈ A ↔ (⟨i + 1, by omega⟩ : Fin n) ∈ A :=
      ⟨fun h => (hh.1 ⟨hi, h⟩).2, fun h => (hh.2 ⟨by omega, h⟩).2⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto

/-- **Type-I graphs.** If `S` is a type-I graph without a crossed ladder with `m` columns, then the reference
cycle crosses every cut whose sides have at most `p` and `q` components a bounded number of times. -/
theorem typeOne_cross (hn : 3 ≤ n) (hS : TypeOne S) {m p q : ℕ} (hm : 2 ≤ m)
    (hX : ¬ ∃ φ, Model S (XL m) φ) (A : Finset (Fin n)) (hp : AtMostComponents S A p)
    (hq : AtMostComponents S Aᶜ q) : cross (refCycle n) A ≤ levels (p + q) m + 4 := by
  classical
  rcases lt_or_ge n 5 with h5 | h5
  · have h1 : cross (refCycle n) A ≤ #(refCycle n) := cross_le_card fun e he _ _ => he
    rw [(isTour_refCycle hn).card, Fintype.card_fin] at h1
    omega
  obtain ⟨c, hc⟩ := hp
  obtain ⟨c', hc'⟩ := hq
  let B : ℕ → Prop := fun v => ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ A
  let lab : Fin n → Fin (p + q) := fun v =>
    if h : v ∈ A then Fin.castAdd q (c ⟨v, h⟩) else Fin.natAdd p (c' ⟨v, mem_compl.2 h⟩)
  have hlab : ∀ u v : Fin n, lab u = lab v → Con (NE S) B (Set.Icc 0 (n - 1)) u.val v.val := by
    intro u v e
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp only [lab, dite_eq_left hu, dite_eq_left hv] at e
      refine (con_of_steps (A := B) (fun s hs t ht => ?_) (hc ⟨u, hu⟩ ⟨v, hv⟩ (Fin.castAdd_injective _ _ e)) hu).1
      exact ⟨fun _ => ⟨t.isLt, ht⟩, fun _ => ⟨s.isLt, hs⟩⟩
    · simp only [lab, dite_eq_left hu, dite_eq_right hv] at e
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := (c ⟨u, hu⟩).isLt
      omega
    · simp only [lab, dite_eq_right hu, dite_eq_left hv] at e
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := (c ⟨v, hv⟩).isLt
      omega
    · simp only [lab, dite_eq_right hu, dite_eq_right hv] at e
      refine (con_of_steps (A := B) (fun s hs t ht => ?_)
        (hc' ⟨u, mem_compl.2 hu⟩ ⟨v, mem_compl.2 hv⟩ (Fin.natAdd_injective _ _ e)) (mem_compl.2 hu)).1
      exact ⟨fun h => absurd h.2 (mem_compl.1 hs), fun h => absurd h.2 (mem_compl.1 ht)⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have key := hS.core.whole (A := B) h5 (m := d + 1)
    (fun v => lab ⟨v % n, Nat.mod_lt _ (by omega)⟩) (fun u hu v hv e => by
      have := hlab _ _ e
      simpa only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this)
    (fun a b _ h => hX (h.model hS.cycle))
  exact (cross_refCycle hn A).trans ((Nat.add_le_add_right key 1).trans (Nat.add_le_add_left (by norm_num) _))

/-- The bound depends only on the number of columns and the numbers of components. -/
theorem typeOne_bounded : ∃ K : ℕ → ℕ → ℕ → ℕ, ∀ (n : ℕ) (S : SimpleGraph (Fin n)) (m p q : ℕ)
    (A : Finset (Fin n)), 3 ≤ n → TypeOne S → 2 ≤ m → (¬ ∃ φ, Model S (XL m) φ) → AtMostComponents S A p →
    AtMostComponents S Aᶜ q → cross (refCycle n) A ≤ K m p q :=
  ⟨fun m p q => levels (p + q) m + 4, fun _ _ _ _ _ A hn hS hm hX hp hq => typeOne_cross hn hS hm hX A hp hq⟩

/-- The reference cycle crosses every bond a bounded number of times. -/
theorem typeOne_bond (hn : 3 ≤ n) (hS : TypeOne S) {m : ℕ} (hm : 2 ≤ m) (hX : ¬ ∃ φ, Model S (XL m) φ) :
    IsTour (refCycle n) ∧ ∀ A, Bond S A → cross (refCycle n) A ≤ levels 2 m + 4 :=
  ⟨isTour_refCycle hn, fun A hA => typeOne_cross (p := 1) (q := 1) hn hS hm hX A
    ⟨fun _ => 0, fun x y _ => hA.left _ x.2 _ y.2⟩ ⟨fun _ => 0, fun x y _ => hA.right _ x.2 _ y.2⟩⟩

end Main

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.typeOne_cross
#print axioms TourSuperclass.Universal.typeOne_bounded
#print axioms TourSuperclass.Universal.typeOne_bond
