import TourSuperclass.Bonds

/-!
A tour that crosses every bond at most `k` times is within a factor `k / 2` of optimal for every weighting
(`open/edge_addition/UNIVERSAL.md`). The distances along a closed walk of length `w` are dominated by bonds of
total mass at most `w / 2`. The walk is built from ears.
-/

open Finset

namespace TourSuperclass

namespace Universal

set_option linter.unusedSectionVars false

/-! ### Sums over rectangles -/

lemma sum_Ico_tele (h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : ∑ i ∈ Ico a b, (h (i + 1) - h i) = h b - h a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; ring

lemma sum_rect (F : ℕ → ℕ → ℝ) {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, (F i j + F (i + 1) (j + 1) - F i (j + 1) - F (i + 1) j) =
      F b d - F b c - F a d + F a c := by
  have h1 : ∀ i, ∑ j ∈ Ico c d, (F i j + F (i + 1) (j + 1) - F i (j + 1) - F (i + 1) j) =
      (F (i + 1) d - F (i + 1) c) - (F i d - F i c) := by
    intro i
    rw [← sum_Ico_tele (fun j => F (i + 1) j) hcd, ← sum_Ico_tele (fun j => F i j) hcd, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i _ => h1 i, sum_Ico_tele (fun i => F i d - F i c) hab]
  ring

/-! ### Domination -/

section Dom

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V)

/-- `A` is connected in `S`. -/
def Cn (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (Step S A) x y

/-- A bond of the subgraph on `X`. -/
structure BondIn (X A : Finset V) : Prop where
  sub : A ⊆ X
  left : Cn S A
  right : Cn S (X \ A)
  adj : ∃ a ∈ A, ∃ b ∈ X \ A, S.Adj a b

open Classical in
/-- Separation by a family of cuts. -/
noncomputable def sep {ι : Type} [Fintype ι] (l : ι → ℝ) (A : ι → Finset V) (x y : V) : ℝ :=
  ∑ i, if (x ∈ A i ↔ y ∈ A i) then 0 else l i

/-- Bonds of total mass at most `m` dominate the distances on `X`. -/
def Dom [PseudoMetricSpace V] (X : Finset V) (m : ℝ) : Prop :=
  Cn S X ∧ ∃ (ι : Type) (_ : Fintype ι) (l : ι → ℝ) (A : ι → Finset V),
    (∀ i, 0 ≤ l i) ∧ (∀ i, 0 < l i → BondIn S X (A i)) ∧ ∑ i, l i ≤ m ∧
      ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ sep l A x y

variable {S}

lemma Step.symm_gen {A : Finset V} {x y : V} (h : Relation.ReflTransGen (Step S A) x y) (hx : x ∈ A) :
    Relation.ReflTransGen (Step S A) y x ∧ y ∈ A := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | tail _ hbc ih => exact ⟨Relation.ReflTransGen.head ⟨hbc.1.symm, ih.2⟩ ih.1, hbc.2⟩

/-- Adding vertices that are connected to `B`. -/
lemma Cn.extend {B B' : Finset V} (hB : Cn S B) (hsub : B ⊆ B')
    (h : ∀ x ∈ B', ∃ b ∈ B, Relation.ReflTransGen (Step S B') x b) : Cn S B' := by
  intro x hx y hy
  obtain ⟨b, hb, h1⟩ := h x hx
  obtain ⟨c, hc, h2⟩ := h y hy
  have h3 : Relation.ReflTransGen (Step S B') b c :=
    Relation.ReflTransGen.mono (r := Step S B) (p := Step S B') (fun u w (huw : Step S B u w) =>
      (⟨huw.1, hsub huw.2⟩ : Step S B' u w)) _ _ (hB b hb c hc)
  exact (h1.trans h3).trans (Step.symm_gen h2 hy).1

lemma sep_nonneg {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (A : ι → Finset V) (x y : V) :
    0 ≤ sep l A x y := sum_nonneg fun i _ => by
  split_ifs
  · exact le_rfl
  · exact hl i

lemma sep_comm {ι : Type} [Fintype ι] (l : ι → ℝ) (A : ι → Finset V) (x y : V) :
    sep l A x y = sep l A y x := by
  unfold sep
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (x ∈ A i ↔ y ∈ A i)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- The distance from the nearer end. -/
lemma g_concave {L o n p q : ℝ} (h : p + q = o + n) (hp : n ≤ p) (hq : n ≤ q) :
    min o (L - o) + min n (L - n) ≤ min p (L - p) + min q (L - q) := by
  rcases min_cases o (L - o) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases min_cases n (L - n) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases min_cases p (L - p) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rcases min_cases q (L - q) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
    rw [e1, e2, e3, e4] <;> linarith

/-- **Adding an ear.** -/
lemma Dom.ear [PseudoMetricSpace V] {X : Finset V} {m : ℝ} (h : Dom S X m) {r : ℕ} {v : ℕ → V}
    (h0 : v 0 ∈ X) (hr : v (r + 1) ∈ X) (hnew : ∀ i, 1 ≤ i → i ≤ r → v i ∉ X)
    (hinj : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → v i = v j → i = j)
    (hadj : ∀ i ≤ r, S.Adj (v i) (v (i + 1))) :
    Dom S (X ∪ (Icc 1 r).image v) (m + (∑ i ∈ range (r + 1), dist (v i) (v (i + 1))) / 2) := by
  classical
  obtain ⟨hX, ι, _, l, A, l0, lB, lm, ld⟩ := h
  let s : ℕ → ℝ := fun i => ∑ t ∈ range i, dist (v t) (v (t + 1))
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : ∀ i, s (i + 1) = s i + dist (v i) (v (i + 1)) := fun i => sum_range_succ _ _
  have hmono : ∀ {i j}, i ≤ j → s i ≤ s j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [hs1]; have := dist_nonneg (x := v j) (y := v (j + 1)); linarith
  have hds : ∀ {i j}, i ≤ j → dist (v i) (v j) ≤ s j - s i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      rw [hs1]; have := dist_triangle (v i) (v j) (v (j + 1)); linarith
  set L := s (r + 1) with hL
  have hL' : ∑ i ∈ range (r + 1), dist (v i) (v (i + 1)) = L := rfl
  rw [hL']
  let X' := X ∪ (Icc 1 r).image v
  have hX' : ∀ x, x ∈ X' ↔ x ∈ X ∨ ∃ i, (1 ≤ i ∧ i ≤ r) ∧ v i = x := fun x => by simp [X']
  -- the nearer end
  let e : ℕ → V := fun i => if 2 * s i ≤ L then v 0 else v (r + 1)
  have heX : ∀ i, e i ∈ X := fun i => by simp only [e]; split_ifs <;> assumption
  -- extension of a subset of `X`
  let ext : Finset V → Finset V := fun B => B ∪ ((Icc 1 r).filter fun i => e i ∈ B).image v
  have hext : ∀ B x, x ∈ ext B ↔ x ∈ B ∨ ∃ i, (1 ≤ i ∧ i ≤ r) ∧ e i ∈ B ∧ v i = x := fun B x => by
    simp [ext, and_assoc]
  have hextX : ∀ B, B ⊆ X → ∀ x ∈ X, (x ∈ ext B ↔ x ∈ B) := by
    intro B hB x hx
    rw [hext]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨i, ⟨h1, h2⟩, _, rfl⟩)
    · exact h
    · exact absurd hx (hnew i h1 h2)
  have hextv : ∀ B, B ⊆ X → ∀ i, 1 ≤ i → i ≤ r → (v i ∈ ext B ↔ e i ∈ B) := by
    intro B hB i h1 h2
    rw [hext]
    constructor
    · rintro (h | ⟨j, ⟨h3, h4⟩, h5, h6⟩)
      · exact absurd (hB h) (hnew i h1 h2)
      · rwa [← hinj j i h3 h4 h1 h2 h6]
    · exact fun h => Or.inr ⟨i, ⟨h1, h2⟩, h, rfl⟩
  have hextcn : ∀ B, B ⊆ X → Cn S B → Cn S (ext B) := by
    intro B hBX hB
    have left : ∀ i, i ≤ r → 2 * s i ≤ L → v 0 ∈ B → Relation.ReflTransGen (Step S (ext B)) (v i) (v 0) := by
      intro i
      induction i with
      | zero => exact fun _ _ _ => .refl
      | succ i ih =>
        intro hi hsi hB0
        have hsi' : 2 * s i ≤ L := by have := hmono (Nat.le_succ i); simp only [Nat.succ_eq_add_one] at this; linarith
        refine Relation.ReflTransGen.head ⟨(hadj i (by omega)).symm, ?_⟩ (ih (by omega) hsi' hB0)
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact (hext B _).2 (Or.inl hB0)
        · rw [hextv B hBX i hpos (by omega)]
          simp only [e, ite_eq_left hsi']; exact hB0
    have right : ∀ k i, i + k = r + 1 → 1 ≤ i → ¬ 2 * s i ≤ L → v (r + 1) ∈ B →
        Relation.ReflTransGen (Step S (ext B)) (v i) (v (r + 1)) := by
      intro k
      induction k with
      | zero =>
        intro i hi _ _ _
        obtain rfl : i = r + 1 := by omega
        exact .refl
      | succ k ih =>
        intro i hi h1 hsi hB1
        have hsi' : ¬ 2 * s (i + 1) ≤ L := by
          have := hmono (Nat.le_succ i); simp only [Nat.succ_eq_add_one] at this
          intro h; exact hsi (by linarith)
        refine Relation.ReflTransGen.head ⟨hadj i (by omega), ?_⟩ (ih (i + 1) (by omega) (by omega) hsi' hB1)
        rcases Nat.lt_or_ge i r with hir | hir
        · rw [hextv B hBX (i + 1) (by omega) hir]
          simp only [e, ite_eq_right hsi']; exact hB1
        · obtain rfl : i = r := by omega
          exact (hext B _).2 (Or.inl hB1)
    refine hB.extend (fun x hx => (hext B x).2 (Or.inl hx)) fun x hx => ?_
    rcases (hext B x).1 hx with h | ⟨i, ⟨h1, h2⟩, h3, rfl⟩
    · exact ⟨x, h, .refl⟩
    · by_cases hsi : 2 * s i ≤ L
      · simp only [e, ite_eq_left hsi] at h3
        exact ⟨_, h3, left i h2 hsi h3⟩
      · simp only [e, ite_eq_right hsi] at h3
        exact ⟨_, h3, right (r + 1 - i) i (by omega) h1 hsi h3⟩
  have hextc : ∀ B, B ⊆ X → X' \ ext B = ext (X \ B) := by
    intro B hB
    ext x
    rw [mem_sdiff, hX']
    by_cases hx : x ∈ X
    · rw [hextX B hB x hx, hextX _ sdiff_subset x hx, mem_sdiff]
      exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨Or.inl hx, h.2⟩⟩
    · constructor
      · rintro ⟨h | ⟨i, ⟨h1, h2⟩, rfl⟩, h3⟩
        · exact absurd h hx
        · rw [hextv B hB i h1 h2] at h3
          rw [hextv _ sdiff_subset i h1 h2, mem_sdiff]
          exact ⟨heX i, h3⟩
      · intro h
        rcases (hext _ x).1 h with h | ⟨i, ⟨h1, h2⟩, h3, rfl⟩
        · exact absurd (mem_sdiff.1 h).1 hx
        · refine ⟨Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩, ?_⟩
          rw [hextv B hB i h1 h2]
          exact (mem_sdiff.1 h3).2
  -- intervals of the ear
  let I : ℕ → ℕ → Finset V := fun i j => (Ioc i j).image v
  have hI : ∀ i j x, x ∈ I i j ↔ ∃ t, (i < t ∧ t ≤ j) ∧ v t = x := fun i j x => by simp [I]
  have hIv : ∀ i j t, j ≤ r → 1 ≤ t → t ≤ r → (v t ∈ I i j ↔ i < t ∧ t ≤ j) := by
    intro i j t hj h1 h2
    rw [hI]
    constructor
    · rintro ⟨u, ⟨h3, h4⟩, h5⟩
      rwa [← hinj u t (by omega) (by omega) h1 h2 h5, and_iff_left h4]
    · exact fun h => ⟨t, h, rfl⟩
  have hIX : ∀ i j x, j ≤ r → x ∈ X → x ∉ I i j := by
    intro i j x hj hx h
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := (hI i j x).1 h
    exact hnew t (by omega) (by omega) hx
  have hIbond : ∀ i j, i < j → j ≤ r → BondIn S X' (I i j) := by
    intro i j hij hj
    have up : ∀ k a, i < a → a + k ≤ j → Relation.ReflTransGen (Step S (I i j)) (v a) (v (a + k)) := by
      intro k
      induction k with
      | zero => exact fun _ _ _ => .refl
      | succ k ih =>
        intro a ha hk
        refine (ih a ha (by omega)).tail ⟨hadj (a + k) (by omega), ?_⟩
        exact (hI i j _).2 ⟨a + k + 1, by omega, rfl⟩
    have hcn : Cn S (I i j) := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := (hI i j x).1 hx
      obtain ⟨b, hb, rfl⟩ := (hI i j y).1 hy
      rcases le_total a b with hab | hab
      · have := up (b - a) a ha.1 (by omega)
        rwa [show a + (b - a) = b by omega] at this
      · have := up (a - b) b hb.1 (by omega)
        rw [show b + (a - b) = a by omega] at this
        exact (Step.symm_gen this hy).1
    have hmem : ∀ t, t ≤ r + 1 → (t ≤ i ∨ j < t) → v t ∈ X' \ I i j := by
      intro t ht h
      rw [mem_sdiff, hX']
      rcases Nat.eq_zero_or_pos t with rfl | h1
      · exact ⟨Or.inl h0, hIX i j _ hj h0⟩
      · rcases Nat.lt_or_ge r t with h2 | h2
        · obtain rfl : t = r + 1 := by omega
          exact ⟨Or.inl hr, hIX i j _ hj hr⟩
        · exact ⟨Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩, fun h' => by rw [hIv i j t hj h1 h2] at h'; omega⟩
    refine ⟨fun x hx => ?_, hcn, ?_, v (i + 1), (hI i j _).2 ⟨i + 1, by omega, rfl⟩, v i,
      hmem i (by omega) (Or.inl le_rfl), (hadj i (by omega)).symm⟩
    · obtain ⟨t, ht, rfl⟩ := (hI i j x).1 hx
      exact (hX' _).2 (Or.inr ⟨t, by omega, rfl⟩)
    · have left : ∀ t, t ≤ i → Relation.ReflTransGen (Step S (X' \ I i j)) (v t) (v 0) := by
        intro t
        induction t with
        | zero => exact fun _ => .refl
        | succ t ih =>
          intro ht
          exact Relation.ReflTransGen.head ⟨(hadj t (by omega)).symm, hmem t (by omega) (Or.inl (by omega))⟩
            (ih (by omega))
      have right : ∀ k t, t + k = r + 1 → j < t →
          Relation.ReflTransGen (Step S (X' \ I i j)) (v t) (v (r + 1)) := by
        intro k
        induction k with
        | zero =>
          intro t ht _
          obtain rfl : t = r + 1 := by omega
          exact .refl
        | succ k ih =>
          intro t ht hjt
          exact Relation.ReflTransGen.head ⟨hadj t (by omega), hmem (t + 1) (by omega) (Or.inr (by omega))⟩
            (ih (t + 1) (by omega) (by omega))
      refine hX.extend (fun x hx => mem_sdiff.2 ⟨(hX' x).2 (Or.inl hx), hIX i j x hj hx⟩) fun x hx => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      rcases (hX' x).1 h1 with h | ⟨t, ⟨h3, h4⟩, rfl⟩
      · exact ⟨x, h, .refl⟩
      · rw [hIv i j t hj h3 h4] at h2
        by_cases hti : t ≤ i
        · exact ⟨_, h0, left t hti⟩
        · exact ⟨_, hr, right (r + 1 - t) t (by omega) (by omega)⟩
  -- weights of the intervals
  let g : ℝ → ℝ := fun x => min x (L - x)
  let F : ℕ → ℕ → ℝ := fun i j => g (s j - s i)
  let w : ℕ → ℕ → ℝ := fun i j => (F i j + F (i + 1) (j + 1) - F i (j + 1) - F (i + 1) j) / 2
  have hw0 : ∀ i j, i < j → 0 ≤ w i j := by
    intro i j hij
    have := g_concave (L := L) (o := s (j + 1) - s i) (n := s j - s (i + 1)) (p := s j - s i)
      (q := s (j + 1) - s (i + 1)) (by ring)
      (by have := hmono (Nat.le_succ i); simp only [Nat.succ_eq_add_one] at this; linarith)
      (by have := hmono (Nat.le_succ j); simp only [Nat.succ_eq_add_one] at this; linarith)
    simp only [w, F, g]
    linarith
  have hL0 : 0 ≤ L := by have := hmono (Nat.zero_le (r + 1)); rw [hs0] at this; exact this
  have hg0 : g 0 = 0 := by simp [g, hL0]
  have hgsym : ∀ x, g (L - x) = g x := fun x => by simp only [g]; rw [min_comm]; congr 1; ring
  have hgL : g L = 0 := by have := hgsym 0; rw [sub_zero, hg0] at this; exact this
  have hrect : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, w i j =
      (F b d - F b c - F a d + F a c) / 2 := by
    intro a b c d hab hcd
    rw [← sum_rect F hab hcd, sum_div]
    exact sum_congr rfl fun i _ => by rw [sum_div]
  -- the new family
  let κ := Fin (r + 1) × Fin (r + 1)
  let lw : κ → ℝ := fun p => if p.1.val < p.2.val then w p.1 p.2 else 0
  let Iw : κ → Finset V := fun p => I p.1 p.2
  have hlw : ∀ p, 0 ≤ lw p := fun p => by
    simp only [lw]; split_ifs with h
    · exact hw0 _ _ h
    · exact le_rfl
  -- lower bound for separation by a set of index pairs
  have hlow : ∀ (R : Finset (ℕ × ℕ)) (x y : V),
      (∀ q ∈ R, q.1 < q.2 ∧ q.2 ≤ r ∧ ¬ (x ∈ I q.1 q.2 ↔ y ∈ I q.1 q.2)) →
      ∑ q ∈ R, w q.1 q.2 ≤ sep lw Iw x y := by
    intro R x y hR
    let T : Finset κ := univ.filter fun p => (p.1.val, p.2.val) ∈ R
    have h1 : ∑ q ∈ R, w q.1 q.2 = ∑ p ∈ T, w p.1 p.2 := by
      symm
      refine sum_bij (fun p _ => (p.1.val, p.2.val)) (fun p hp => (mem_filter.1 hp).2) ?_ ?_ fun _ _ => rfl
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · rintro ⟨i, j⟩ hq
        obtain ⟨h1, h2, _⟩ := hR _ hq
        simp only at h1 h2
        exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
    rw [h1]
    unfold sep
    refine le_trans (sum_le_sum (g := fun p => if (x ∈ Iw p ↔ y ∈ Iw p) then 0 else lw p) fun p hp => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun p _ _ => ?_)
    · obtain ⟨h3, _, h5⟩ := hR _ (mem_filter.1 hp).2
      rw [ite_eq_right h5]
      simp only [lw]
      rw [ite_eq_left h3]
    · split_ifs
      · exact le_rfl
      · exact hlw p
  -- an ear vertex against a vertex of `X`
  have hvx : ∀ a, 1 ≤ a → a ≤ r → ∀ x ∈ X, g (s a) ≤ sep lw Iw (v a) x := by
    intro a h1 h2 x hx
    have := hlow (Ico 0 a ×ˢ Ico a (r + 1)) (v a) x (by
      rintro ⟨i, j⟩ hq
      simp only [mem_product, mem_Ico] at hq
      refine ⟨by omega, by omega, fun hiff => hIX i j x (by omega) hx (hiff.1 ?_)⟩
      rw [hIv i j a (by omega) h1 h2]; omega)
    rw [sum_product, hrect (by omega) (by omega)] at this
    refine le_trans (le_of_eq ?_) this
    simp only [F, hs0, sub_zero, sub_self, hg0]
    rw [← hL, hgsym, hgL]; ring
  -- two ear vertices
  have hvv : ∀ a b, 1 ≤ a → a < b → b ≤ r → g (s b - s a) ≤ sep lw Iw (v a) (v b) := by
    intro a b h1 hab h2
    have hdisj : Disjoint (Ico 0 a ×ˢ Ico a b) (Ico a b ×ˢ Ico b (r + 1)) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hq hq'
      simp only [mem_product, mem_Ico] at hq hq'
      omega
    have := hlow ((Ico 0 a ×ˢ Ico a b) ∪ (Ico a b ×ˢ Ico b (r + 1))) (v a) (v b) (by
      rintro ⟨i, j⟩ hq
      simp only [mem_union, mem_product, mem_Ico] at hq
      refine ⟨by omega, by omega, ?_⟩
      rw [hIv i j a (by omega) h1 (by omega), hIv i j b (by omega) (by omega) h2]
      omega)
    rw [sum_union hdisj, sum_product, sum_product, hrect (by omega) (by omega), hrect (by omega) (by omega)] at this
    refine le_trans (le_of_eq ?_) this
    simp only [F, hs0, sub_zero, sub_self, hg0]
    rw [← hL, hgsym, hgsym]; ring
  have htotal : ∑ p, lw p ≤ L / 2 := by
    have e1 : ∑ p, lw p = ∑ j ∈ range (r + 1), ∑ i ∈ range (r + 1), if i < j then w i j else 0 := by
      rw [Fintype.sum_prod_type_right]
      simp only [lw]
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range (r + 1), if i < j then w i j else 0)]
      refine sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < j.val then w i j.val else 0)]
    have e2 : ∀ j ∈ range (r + 1), (∑ i ∈ range (r + 1), if i < j then w i j else 0) =
        (g (dist (v j) (v (j + 1))) - g (s (j + 1)) + g (s j)) / 2 := by
      intro j hj
      rw [mem_range] at hj
      rw [← sum_filter]
      have e3 : (range (r + 1)).filter (fun i => i < j) = Ico 0 j := by
        ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
      have e4 : ∑ i ∈ Ico 0 j, w i j = ∑ i ∈ Ico 0 j, ∑ t ∈ Ico j (j + 1), w i t :=
        sum_congr rfl fun i _ => by rw [Nat.Ico_succ_singleton, sum_singleton]
      rw [e3, e4, hrect (by omega) (by omega)]
      simp only [F, hs0, sub_zero, sub_self, hg0]
      rw [hs1]; ring_nf
    rw [e1, sum_congr rfl e2, ← sum_div]
    have e5 : ∀ n, ∑ j ∈ range n, (g (dist (v j) (v (j + 1))) - g (s (j + 1)) + g (s j)) ≤ s n - g (s n) := by
      intro n
      induction n with
      | zero => simp [hs0, hg0]
      | succ n ih =>
        rw [sum_range_succ]
        have : g (dist (v n) (v (n + 1))) ≤ dist (v n) (v (n + 1)) := min_le_left _ _
        have := hs1 n
        linarith
    have := e5 (r + 1)
    rw [← hL, hgL] at this
    linarith
  -- put everything together
  have hold : ∀ x ∈ X, ∀ y ∈ X, sep l (fun i => if 0 < l i then ext (A i) else ∅) x y = sep l A x y := by
    intro x hx y hy
    unfold sep
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < l i
    · simp only [ite_eq_left hi]
      have h1 := hextX _ (lB i hi).sub x hx
      have h2 := hextX _ (lB i hi).sub y hy
      simp only [h1, h2]
    · have : l i = 0 := le_antisymm (not_lt.1 hi) (l0 i)
      simp [this]
  have hne : ∀ a, 1 ≤ a → a ≤ r → ∀ y, sep l (fun i => if 0 < l i then ext (A i) else ∅) (v a) y =
      sep l (fun i => if 0 < l i then ext (A i) else ∅) (e a) y := by
    intro a h1 h2 y
    unfold sep
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < l i
    · simp only [ite_eq_left hi]
      have h3 := hextv _ (lB i hi).sub a h1 h2
      have h4 := hextX _ (lB i hi).sub _ (heX a)
      simp only [h3, h4]
    · have : l i = 0 := le_antisymm (not_lt.1 hi) (l0 i)
      simp [this]
  set A' : ι → Finset V := fun i => if 0 < l i then ext (A i) else ∅ with hA'
  refine ⟨hX.extend (fun x hx => (hX' x).2 (Or.inl hx)) fun x hx => ?_, ι ⊕ κ, inferInstance, Sum.elim l lw,
    Sum.elim A' Iw, ?_, ?_, ?_, ?_⟩
  · rcases (hX' x).1 hx with h | ⟨i, ⟨h1, h2⟩, rfl⟩
    · exact ⟨x, h, .refl⟩
    · have : ∀ t, t ≤ r → Relation.ReflTransGen (Step S X') (v t) (v 0) := by
        intro t
        induction t with
        | zero => exact fun _ => .refl
        | succ t ih =>
          intro ht
          refine Relation.ReflTransGen.head ⟨(hadj t (by omega)).symm, ?_⟩ (ih (by omega))
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · exact (hX' _).2 (Or.inl h0)
          · exact (hX' _).2 (Or.inr ⟨t, ⟨hpos, by omega⟩, rfl⟩)
      exact ⟨_, h0, this i h2⟩
  · rintro (i | p)
    · exact l0 i
    · exact hlw p
  · rintro (i | p) hpos
    · have hi : 0 < l i := hpos
      have hb := lB i hi
      simp only [Sum.elim_inl, hA', ite_eq_left hi]
      obtain ⟨a, ha, b, hb', hab⟩ := hb.adj
      refine ⟨fun x hx => ?_, hextcn _ hb.sub hb.left, ?_, a, (hext _ _).2 (Or.inl ha), b, ?_, hab⟩
      · rcases (hext _ x).1 hx with h | ⟨t, ht, _, rfl⟩
        · exact (hX' x).2 (Or.inl (hb.sub h))
        · exact (hX' _).2 (Or.inr ⟨t, ht, rfl⟩)
      · rw [hextc _ hb.sub]; exact hextcn _ sdiff_subset hb.right
      · rw [hextc _ hb.sub]; exact (hext _ _).2 (Or.inl hb')
    · have hp : 0 < lw p := hpos
      simp only [lw] at hp
      split_ifs at hp with hlt
      · exact hIbond _ _ hlt (by have := p.2.isLt; omega)
      · exact absurd hp (lt_irrefl _)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith
  · have hsplit : ∀ x y, sep (Sum.elim l lw) (Sum.elim A' Iw) x y = sep l A' x y + sep lw Iw x y := by
      intro x y
      unfold sep
      rw [Fintype.sum_sum_type]
      rfl
    have hg : ∀ a, 1 ≤ a → a ≤ r → dist (v a) (e a) ≤ g (s a) := by
      intro a h1 h2
      by_cases hsa : 2 * s a ≤ L
      · simp only [e, ite_eq_left hsa, g]
        rw [min_eq_left (by linarith), dist_comm]
        have := hds (Nat.zero_le a); rw [hs0] at this; linarith
      · simp only [e, ite_eq_right hsa, g]
        rw [min_eq_right (by linarith)]
        exact hds (by omega)
    have caseVX : ∀ a, 1 ≤ a → a ≤ r → ∀ y ∈ X, dist (v a) y ≤ sep (Sum.elim l lw) (Sum.elim A' Iw) (v a) y := by
      intro a h1 h2 y hy
      rw [hsplit, hne a h1 h2, hold _ (heX a) y hy]
      have := ld _ (heX a) y hy
      have := hvx a h1 h2 y hy
      have := hg a h1 h2
      have := dist_triangle (v a) (e a) y
      linarith
    have caseVV : ∀ a b, 1 ≤ a → a < b → b ≤ r →
        dist (v a) (v b) ≤ sep (Sum.elim l lw) (Sum.elim A' Iw) (v a) (v b) := by
      intro a b h1 hab h2
      rw [hsplit, hne a h1 (by omega), sep_comm l A', hne b (by omega) h2, sep_comm l A',
        hold _ (heX a) _ (heX b)]
      have h3 := ld _ (heX a) _ (heX b)
      have h4 := hvv a b h1 hab h2
      have h5 := sep_nonneg l0 A (e a) (e b)
      have h6 := hds hab.le
      have h7 := hg a h1 (by omega)
      have h8 := hg b (by omega) h2
      have hsab := hmono hab.le
      simp only [g] at h4
      rcases le_total (s b - s a) (L - (s b - s a)) with hc | hc
      · rw [min_eq_left hc] at h4
        linarith
      · rw [min_eq_right hc] at h4
        have ha : 2 * s a ≤ L := by
          have := hmono (show b ≤ r + 1 by omega); linarith
        have hb : L ≤ 2 * s b := by
          have := hmono (Nat.zero_le a); rw [hs0] at this; linarith
        have h9 : g (s a) = s a := min_eq_left (by linarith)
        have h10 : g (s b) = L - s b := min_eq_right (by linarith)
        rw [h9] at h7
        rw [h10] at h8
        have := dist_triangle (v a) (e a) (v b)
        have := dist_triangle (e a) (e b) (v b)
        have := dist_comm (e b) (v b)
        linarith
    intro x hx y hy
    rcases (hX' x).1 hx with hx | ⟨a, ⟨a1, a2⟩, rfl⟩ <;> rcases (hX' y).1 hy with hy | ⟨b, ⟨b1, b2⟩, rfl⟩
    · rw [hsplit, hold x hx y hy]
      have := ld x hx y hy
      have := sep_nonneg hlw Iw x y
      linarith
    · rw [dist_comm, sep_comm]; exact caseVX b b1 b2 x hx
    · exact caseVX a a1 a2 y hy
    · rcases Nat.lt_trichotomy a b with h | h | h
      · exact caseVV a b a1 h b2
      · subst h
        rw [dist_self]
        refine sep_nonneg ?_ _ _ _
        rintro (i | p)
        · exact l0 i
        · exact hlw p
      · rw [dist_comm, sep_comm]; exact caseVV b a b1 h a2

/-- Adding a walk that starts and ends in `X`. -/
lemma Dom.walk [PseudoMetricSpace V] : ∀ (n : ℕ) {X : Finset V} {m : ℝ} {v : ℕ → V}, Dom S X m →
    v 0 ∈ X → v n ∈ X → (∀ i < n, S.Adj (v i) (v (i + 1))) →
    Dom S (X ∪ (range (n + 1)).image v) (m + (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X m v hD h0 hn hadj
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : X ∪ (range (0 + 1)).image v = X := by
      refine union_eq_left.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain rfl : i = 0 := by have := mem_range.1 hi; omega
      exact h0
    rw [this]; simpa using hD
  by_cases hin : ∃ t, 0 < t ∧ t < n ∧ v t ∈ X
  · -- an inner vertex in `X`: cut the walk there
    obtain ⟨t, t0, tn, htX⟩ := hin
    have h1 := ih t tn hD h0 htX fun i hi => hadj i (by omega)
    have h2 := ih (n - t) (by omega) (v := fun i => v (t + i)) h1 (by
        exact mem_union_left _ htX) (by
        simp only [show t + (n - t) = n by omega]
        exact mem_union_left _ hn) (fun i hi => by
        have := hadj (t + i) (by omega)
        rwa [add_assoc] at this)
    have e1 : X ∪ (range (t + 1)).image v ∪ (range (n - t + 1)).image (fun i => v (t + i)) =
        X ∪ (range (n + 1)).image v := by
      rw [union_assoc]
      congr 1
      ext x
      simp only [mem_union, mem_image, mem_range]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨t + i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hit : i ≤ t
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i - t, by omega, by congr 1; omega⟩
    rw [e1] at h2
    have e2 : ∑ i ∈ range n, dist (v i) (v (i + 1)) = (∑ i ∈ range t, dist (v i) (v (i + 1))) +
        ∑ i ∈ range (n - t), dist (v (t + i)) (v (t + (i + 1))) := by
      conv_lhs => rw [show n = t + (n - t) by omega]
      rw [sum_range_add]
      rfl
    rw [e2]
    convert h2 using 1
    ring
  push Not at hin
  by_cases hrep : ∃ i j, 0 < i ∧ i < j ∧ j < n ∧ v i = v j
  · -- a repeated inner vertex: take the loop out and add it afterwards
    obtain ⟨i, j, hi, hij, hj, hvij⟩ := hrep
    let u : ℕ → V := fun t => if t ≤ i then v t else v (t + (j - i))
    have hu1 : ∀ t, t ≤ i → u t = v t := fun t ht => by simp [u, ht]
    have hu2 : ∀ t, i ≤ t → u t = v (t + (j - i)) := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · simp [u, show ¬ t ≤ i by omega]
      · subst h
        rw [hu1 _ le_rfl, hvij]; congr 1; omega
    have hdu : ∀ t < n - (j - i), S.Adj (u t) (u (t + 1)) := by
      intro t ht
      rcases Nat.lt_or_ge t i with h | h
      · rw [hu1 t h.le, hu1 (t + 1) h]; exact hadj t (by omega)
      · rw [hu2 t h, hu2 (t + 1) (by omega)]
        have := hadj (t + (j - i)) (by omega)
        rwa [show t + (j - i) + 1 = t + 1 + (j - i) by omega] at this
    have h1 := ih (n - (j - i)) (by omega) (v := u) hD (by rw [hu1 0 (by omega)]; exact h0)
      (by rw [hu2 _ (by omega), show n - (j - i) + (j - i) = n by omega]; exact hn) hdu
    have hvi : v i ∈ X ∪ (range (n - (j - i) + 1)).image u :=
      mem_union_right _ (mem_image.2 ⟨i, mem_range.2 (by omega), hu1 i le_rfl⟩)
    have h2 := ih (j - i) (by omega) (v := fun t => v (i + t)) h1 (by exact hvi)
      (by simp only [show i + (j - i) = j by omega]; rw [← hvij]; exact hvi) (fun t ht => by
        have := hadj (i + t) (by omega)
        rwa [add_assoc] at this)
    have e1 : X ∪ (range (n - (j - i) + 1)).image u ∪ (range (j - i + 1)).image (fun t => v (i + t)) =
        X ∪ (range (n + 1)).image v := by
      rw [union_assoc]
      congr 1
      ext x
      simp only [mem_union, mem_image, mem_range]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases Nat.lt_or_ge i t with h | h
          · exact ⟨t + (j - i), by omega, (hu2 t h.le).symm⟩
          · exact ⟨t, by omega, (hu1 t h).symm⟩
        · exact ⟨i + t, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rcases Nat.lt_or_ge t i with h | h
        · exact Or.inl ⟨t, by omega, hu1 t h.le⟩
        · rcases Nat.lt_or_ge j t with h' | h'
          · exact Or.inl ⟨t - (j - i), by omega, by rw [hu2 _ (by omega)]; congr 1; omega⟩
          · exact Or.inr ⟨t - i, by omega, by congr 1; omega⟩
    rw [e1] at h2
    have e2 : ∑ t ∈ range n, dist (v t) (v (t + 1)) =
        (∑ t ∈ range (n - (j - i)), dist (u t) (u (t + 1))) +
          ∑ t ∈ range (j - i), dist (v (i + t)) (v (i + (t + 1))) := by
      have a1 : ∑ t ∈ range n, dist (v t) (v (t + 1)) = (∑ t ∈ range i, dist (v t) (v (t + 1))) +
          ((∑ t ∈ range (j - i), dist (v (i + t)) (v (i + t + 1))) +
            ∑ t ∈ range (n - j), dist (v (j + t)) (v (j + t + 1))) := by
        conv_lhs => rw [show n = i + ((j - i) + (n - j)) by omega]
        rw [sum_range_add, sum_range_add]
        congr 2
        refine sum_congr rfl fun t _ => ?_
        rw [show i + (j - i + t) = j + t by omega]
      have a2 : ∑ t ∈ range (n - (j - i)), dist (u t) (u (t + 1)) =
          (∑ t ∈ range i, dist (v t) (v (t + 1))) + ∑ t ∈ range (n - j), dist (v (j + t)) (v (j + t + 1)) := by
        conv_lhs => rw [show n - (j - i) = i + (n - j) by omega]
        rw [sum_range_add]
        congr 1
        · refine sum_congr rfl fun t ht => ?_
          rw [mem_range] at ht
          rw [hu1 t ht.le, hu1 (t + 1) ht]
        · refine sum_congr rfl fun t _ => ?_
          rw [hu2 _ (by omega), hu2 _ (by omega), show i + t + (j - i) = j + t by omega,
            show i + t + 1 + (j - i) = j + t + 1 by omega]
      have a3 : ∑ t ∈ range (j - i), dist (v (i + t)) (v (i + (t + 1))) =
          ∑ t ∈ range (j - i), dist (v (i + t)) (v (i + t + 1)) := rfl
      rw [a1, a2, a3]; ring
    rw [e2]
    convert h2 using 1
    ring
  push Not at hrep
  -- a simple ear
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have h1 := hD.ear (r := r) (v := v) h0 hn (fun i h1 h2 => hin i h1 (by omega))
    (fun i j i1 i2 j1 j2 h => by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hrep i j i1 hlt (by omega) h
      · exact hrep j i j1 hlt (by omega) h.symm)
    (fun i hi => hadj i (by omega))
  have e1 : X ∪ (Icc 1 r).image v = X ∪ (range (r + 1 + 1)).image v := by
    ext x
    simp only [mem_union, mem_image, mem_Icc, mem_range]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact Or.inl h0
        · rcases Nat.lt_or_ge r i with h | h
          · obtain rfl : i = r + 1 := by omega
            exact Or.inl hn
          · exact Or.inr ⟨i, ⟨hpos, h⟩, rfl⟩
  rwa [e1] at h1

/-- **Domination.** The distances along a closed walk through all vertices are dominated by bonds of total
mass at most half its length. -/
theorem dom_closed_walk [PseudoMetricSpace V] {u : V} (p : S.Walk u u) (hp : ∀ x, x ∈ p.support) :
    Dom S univ ((p.darts.map fun d => dist d.fst d.snd).sum / 2) := by
  classical
  have h0 : Dom S {u} 0 := by
    refine ⟨fun x hx y hy => ?_, Fin 0, inferInstance, fun _ => 0, fun _ => ∅, by simp, by simp, by simp, ?_⟩
    · rw [mem_singleton] at hx hy; rw [hx, hy]
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      rw [hx, hy, dist_self]; simp [sep]
  have h1 := Dom.walk p.length (v := p.getVert) h0 (by simp) (by simp) fun i hi => p.adj_getVert_succ hi
  have e1 : ({u} : Finset V) ∪ (range (p.length + 1)).image p.getVert = univ := by
    refine eq_univ_iff_forall.2 fun x => mem_union_right _ ?_
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hp x)
    exact mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩
  have e2 : ∀ {x y : V} (q : S.Walk x y), (q.darts.map fun d => dist d.fst d.snd).sum =
      ∑ i ∈ range q.length, dist (q.getVert i) (q.getVert (i + 1)) := by
    intro x y q
    induction q with
    | nil => simp
    | cons h q ih =>
      rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih, SimpleGraph.Walk.length_cons,
        sum_range_succ']
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, zero_add]
      ring
  rw [e1, ← e2, zero_add] at h1
  exact h1

/-- **The exact factor.** A tour that crosses every bond at most `k` times is within a factor `k / 2` of
every tour, for every weighting. With `bond_lower`, this is best possible. -/
theorem bond_half {k : ℕ} {C : Finset (Sym2 V)} (hk : ∀ A, Bond S A → cross C A ≤ k)
    (M : PseudoMetricSpace V) (hM : GraphMetric S M) {T₀ : Finset (Sym2 V)} (hT₀ : IsTour T₀) :
    @length V M C ≤ k / 2 * @length V M T₀ := by
  classical
  letI := M
  obtain ⟨u, p, hp, hpl⟩ := closed_walk hM hT₀
  obtain ⟨_, ι, _, l, A, l0, lB, lm, ld⟩ := dom_closed_walk p hp
  have hstep : ∀ e : Sym2 V, len e ≤ ∑ i, if (∃ x ∈ e, x ∈ A i) ∧ ∃ x ∈ e, x ∉ A i then l i else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [len_mk]
      refine (ld a (mem_univ _) b (mem_univ _)).trans (le_of_eq ?_)
      unfold sep
      refine sum_congr rfl fun i _ => ?_
      by_cases ha : a ∈ A i <;> by_cases hb : b ∈ A i <;> simp [ha, hb]
  have hbond : ∀ i, 0 < l i → cross C (A i) ≤ k := by
    intro i hi
    have h := lB i hi
    refine hk _ ⟨h.left, ?_, ?_⟩
    · rw [compl_eq_univ_sdiff]; exact h.right
    · obtain ⟨a, ha, b, hb, hab⟩ := h.adj
      exact ⟨a, ha, b, by rw [compl_eq_univ_sdiff]; exact hb, hab⟩
  calc length C = ∑ e ∈ C, len e := rfl
    _ ≤ ∑ e ∈ C, ∑ i, if (∃ x ∈ e, x ∈ A i) ∧ ∃ x ∈ e, x ∉ A i then l i else 0 := sum_le_sum fun e _ => hstep e
    _ = ∑ i, cross C (A i) * l i := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      unfold cross
      congr!
    _ ≤ ∑ i, k * l i := sum_le_sum fun i _ => by
      rcases (l0 i).lt_or_eq with hi | hi
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbond i hi) (l0 i)
      · rw [← hi]; simp
    _ = k * ∑ i, l i := (mul_sum _ _ _).symm
    _ ≤ k * ((p.darts.map fun d => dist d.fst d.snd).sum / 2) := mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg k)
    _ ≤ k * (length T₀ / 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    _ = k / 2 * length T₀ := by ring

end Dom

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.dom_closed_walk
#print axioms TourSuperclass.Universal.bond_half
