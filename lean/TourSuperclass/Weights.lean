import Mathlib

/-!
Lemma 1 of `closed/engulfment/COUNTEREXAMPLE_THEOREM.md`: the weighting makes `C` the unique optimal tour
and `F` the unique optimal `G'_k`. Edge sets are finsets of unordered pairs.
-/

open Finset

namespace TourSuperclass

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `C` is the edge set of a Hamiltonian cycle: the vertices, listed cyclically by `f`. -/
def IsTour (C : Finset (Sym2 V)) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (f : ZMod n ≃ V), 3 ≤ n ∧
    C = univ.image (fun i : ZMod n => s(f i, f (i + 1)))

/-- Number of edges of `H` at `v`. -/
def deg (H : Finset (Sym2 V)) (v : V) : ℕ := #{x ∈ H | v ∈ x}

/-- Feasible for `G'_k`: a loopless edge set containing a tour, with minimum degree `≥ k`. -/
def Feasible (k : ℕ) (H : Finset (Sym2 V)) : Prop :=
  (∀ x ∈ H, ¬ x.IsDiag) ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧ ∀ v, k ≤ deg H v

/-- Total weight of an edge set. -/
def weight (w : Sym2 V → ℕ) (H : Finset (Sym2 V)) : ℕ := ∑ x ∈ H, w x

/-- `H` is the unique minimum-weight edge set satisfying `S`. -/
def IsUniqueMin (w : Sym2 V → ℕ) (S : Finset (Sym2 V) → Prop) (H : Finset (Sym2 V)) : Prop :=
  S H ∧ ∀ H', S H' → H' ≠ H → weight w H < weight w H'

/-- Path edges 4, the missing edge 7, the rest of `F` 6, everything else 8. -/
def theWeight (P F : Finset (Sym2 V)) (e x : Sym2 V) : ℕ :=
  if x ∈ P then 4 else if x = e then 7 else if x ∈ F then 6 else 8

omit [Fintype V] [DecidableEq V] in
lemma two_ne {n : ℕ} (hn : 3 ≤ n) : (1 + 1 : ZMod n) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; rw [← h]; norm_num
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 h2)
  omega

omit [Fintype V] [DecidableEq V] in
lemma one_ne {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  exact two_ne hn (by rw [h]; simp)

omit [Fintype V] [DecidableEq V] in
lemma edge_inj {n : ℕ} (hn : 3 ≤ n) (f : ZMod n ≃ V) :
    Function.Injective (fun i : ZMod n => s(f i, f (i + 1))) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact f.injective h1
  · have a := f.injective h1
    have b := f.injective h2
    exfalso
    apply two_ne hn
    have : j + (1 + 1) = j := by rw [← add_assoc, ← a, b]
    simpa using this

lemma IsTour.card {C : Finset (Sym2 V)} (h : IsTour C) : #C = Fintype.card V := by
  obtain ⟨n, _, f, hn, rfl⟩ := h
  rw [card_image_of_injective _ (edge_inj hn f), card_univ, Fintype.card_congr f]

lemma IsTour.deg_eq {C : Finset (Sym2 V)} (h : IsTour C) (v : V) : deg C v = 2 := by
  obtain ⟨n, _, f, hn, rfl⟩ := h
  obtain ⟨i, rfl⟩ := f.surjective v
  have : ({x ∈ univ.image (fun i : ZMod n => s(f i, f (i + 1))) | f i ∈ x}) =
      ({i, i - 1} : Finset (ZMod n)).image (fun i => s(f i, f (i + 1))) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      refine ⟨j, ?_, rfl⟩
      rcases Sym2.mem_iff.1 hj with h | h
      · exact Or.inl (f.injective h).symm
      · exact Or.inr (by rw [f.injective h]; simp)
    · rintro ⟨j, rfl | rfl, rfl⟩
      · exact ⟨⟨j, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨⟨i - 1, rfl⟩, by simp⟩
  unfold deg
  rw [this, card_image_of_injective _ (edge_inj hn f), card_pair]
  intro h
  exact one_ne hn (by simpa using h.symm)

/-- Handshake lemma for loopless edge sets. -/
lemma sum_deg {H : Finset (Sym2 V)} (hH : ∀ x ∈ H, ¬ x.IsDiag) :
    ∑ v, deg H v = 2 * #H := by
  have h1 : ∀ v, deg H v = ∑ x ∈ H, if v ∈ x then 1 else 0 := fun v => by
    unfold deg; rw [card_filter]
  simp_rw [h1]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  induction x using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hH _ hx (Sym2.mk_isDiag_iff.2 h)
    rw [← card_filter]
    have : (univ.filter fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
    rw [this, card_pair hab]

omit [Fintype V] in
lemma deg_insert {P : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ P) (v : V) :
    deg (insert e P) v = deg P v + if v ∈ e then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
  · rfl

/-- The only tour containing a tour-minus-an-edge is that tour. -/
lemma tour_unique {P T : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ P)
    (hC : IsTour (insert e P)) (hT : IsTour T) (hP : P ⊆ T) : T = insert e P := by
  have hc : #T = #P + 1 := by rw [hT.card, ← hC.card, card_insert_of_notMem he]
  obtain ⟨e', he', rfl⟩ : ∃ e', e' ∉ P ∧ T = insert e' P := by
    have h1 : #(T \ P) = 1 := by rw [card_sdiff_of_subset hP]; omega
    obtain ⟨e', h⟩ := card_eq_one.1 h1
    refine ⟨e', fun hh => ?_, ?_⟩
    · have : e' ∈ T \ P := by rw [h]; simp
      exact (mem_sdiff.1 this).2 hh
    · rw [insert_eq, ← h, sdiff_union_of_subset hP]
  congr 1
  ext v
  have a := hC.deg_eq v
  have b := hT.deg_eq v
  rw [deg_insert he] at a
  rw [deg_insert he'] at b
  by_cases h1 : v ∈ e <;> by_cases h2 : v ∈ e' <;> simp [h1, h2] at a b ⊢ <;> omega

omit [Fintype V] in
lemma weight_lower (P F H : Finset (Sym2 V)) (e : Sym2 V) (hPF : P ⊆ F) (heF : e ∉ F) :
    4 * #H + 2 * #(H \ P) + #(H \ F) ≤ weight (theWeight P F e) H := by
  have hs : 4 * #H + 2 * #(H \ P) + #(H \ F) =
      ∑ x ∈ H, (4 + 2 * (if x ∉ P then 1 else 0) + if x ∉ F then 1 else 0) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter,
      sum_const, smul_eq_mul, sdiff_eq_filter, sdiff_eq_filter, mul_comm 4]
  rw [hs]
  refine sum_le_sum fun x _ => ?_
  unfold theWeight
  by_cases h1 : x ∈ P
  · simp [h1, hPF h1]
  · by_cases h2 : x = e
    · subst h2; simp [h1, heF]
    · by_cases h3 : x ∈ F <;> simp [h1, h2, h3]

omit [Fintype V] in
lemma weight_P (P F : Finset (Sym2 V)) (e : Sym2 V) :
    weight (theWeight P F e) P = 4 * #P := by
  unfold weight
  rw [sum_congr rfl (g := fun _ => 4) (fun x hx => by simp [theWeight, hx])]
  simp [mul_comm]

omit [Fintype V] in
lemma weight_F {P F : Finset (Sym2 V)} {e : Sym2 V} (hPF : P ⊆ F) (heF : e ∉ F) :
    weight (theWeight P F e) F = 4 * #P + 6 * #(F \ P) := by
  have h : weight (theWeight P F e) (F \ P) = 6 * #(F \ P) := by
    unfold weight
    rw [sum_congr rfl (g := fun _ => 6) (fun x hx => ?_)]
    · simp [mul_comm]
    · have hx' := mem_sdiff.1 hx
      have : x ≠ e := fun h => heF (h ▸ hx'.1)
      simp [theWeight, hx'.1, hx'.2, this]
  rw [← weight_P P F e, ← h]
  unfold weight
  rw [add_comm, sum_sdiff hPF]

/-- **Lemma 1.** The tour `C = insert e P` is the unique optimal tour, `F` is the unique
optimal `G'_k`, and `C ⊄ F`. -/
theorem lemma1 {k : ℕ} {P F : Finset (Sym2 V)} {e : Sym2 V}
    (hPF : P ⊆ F) (heF : e ∉ F) (hC : IsTour (insert e P)) (hF : Feasible k F)
    (hcard : #F = (k * Fintype.card V + 1) / 2) :
    IsUniqueMin (theWeight P F e) IsTour (insert e P) ∧
    IsUniqueMin (theWeight P F e) (Feasible k) F ∧ ¬ insert e P ⊆ F := by
  have heP : e ∉ P := fun h => heF (hPF h)
  have hPc : #P + 1 = Fintype.card V := by rw [← hC.card, card_insert_of_notMem heP]
  refine ⟨⟨hC, fun T hT hne => ?_⟩, ⟨hF, fun H hH hne => ?_⟩, fun h => heF (h (by simp))⟩
  · have hw : weight (theWeight P F e) (insert e P) = 7 + 4 * #P := by
      rw [← weight_P P F e]
      unfold weight
      rw [sum_insert heP]
      simp [theWeight, heP]
    have hlow := weight_lower P F T e hPF heF
    have hTc := hT.card
    have h1 : #(T ∩ P) < #P := by
      refine card_lt_card ⟨inter_subset_right, fun h => hne ?_⟩
      exact tour_unique heP hC hT fun x hx => (mem_inter.1 (h hx)).1
    have h2 := card_sdiff_add_card_inter T P
    omega
  · have hlow := weight_lower P F H e hPF heF
    have hdeg : k * Fintype.card V ≤ 2 * #H := by
      rw [← sum_deg hH.1, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun v _ => hH.2.2 v
    rw [weight_F hPF heF]
    have hFP := card_sdiff_add_card_eq_card hPF
    have hHP := card_sdiff_add_card_inter H P
    have hi : #(H ∩ P) ≤ #P := card_le_card inter_subset_right
    by_cases hsub : H ⊆ F
    · have := card_lt_card (ssubset_of_subset_of_ne hsub hne)
      omega
    · have : 0 < #(H \ F) := card_pos.2 (sdiff_nonempty.2 hsub)
      omega

end TourSuperclass

#print axioms TourSuperclass.lemma1
