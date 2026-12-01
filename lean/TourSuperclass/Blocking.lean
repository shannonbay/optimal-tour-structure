import TourSuperclass.GapLower
import TourSuperclass.Insertion

/-!
Theorem 1 of `open/tour_blocking/TOUR_BLOCKING.md`: over graphs `H` on `N` vertices that contain a
tour and have minimum degree `≥ δ`, the worst metric ratio of the best tour in `H` to the best tour
is exactly `min (N / 2) (N - δ)`.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

section Circle

variable {V : Type*} {n : ℕ} [NeZero n]

/-- Forward distance along the tour listed by `f`. -/
def fwd (f : ZMod n ≃ V) (x y : V) : ℕ := (f.symm y - f.symm x).val

lemma fwd_pos (f : ZMod n ≃ V) (x y : V) : fwd f x y + (f.symm x).val =
    (f.symm y).val + (if (f.symm y).val < (f.symm x).val then 1 else 0) * n := by
  unfold fwd
  have h := ZMod.val_add (f.symm y - f.symm x) (f.symm x)
  rw [sub_add_cancel] at h
  have h1 := ZMod.val_lt (f.symm y - f.symm x)
  have h2 := ZMod.val_lt (f.symm x)
  by_cases hlt : (f.symm y - f.symm x).val + (f.symm x).val < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [ite_eq_right (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [ite_eq_left (by omega)]; omega

lemma circ_fwd (f : ZMod n ≃ V) : Circ n (fwd f) := by
  refine ⟨fun x => by simp [fwd], fun x y hxy => ?_, fun x y z => ?_⟩
  · have h1 := fwd_pos f x y
    have h2 := fwd_pos f y x
    have hne : (f.symm x).val ≠ (f.symm y).val := fun h =>
      hxy (f.symm.injective (ZMod.val_injective n h))
    split_ifs at h1 h2 <;> omega
  · have h1 := fwd_pos f x y
    have h2 := fwd_pos f y z
    have h3 := fwd_pos f x z
    have b1 : fwd f x y < n := ZMod.val_lt _
    have b2 : fwd f y z < n := ZMod.val_lt _
    have b3 : fwd f x z < n := ZMod.val_lt _
    split_ifs at h1 h2 h3 <;> omega

end Circle

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] {n : ℕ} [NeZero n]

/-- Length of the tour listed by `f`. -/
noncomputable def total (f : ZMod n ≃ V) : ℝ := ∑ i, dist (f i) (f (i + 1))

/-- Up to a potential, a step costs at most its share of the tour. -/
lemma step_le (f : ZMod n ≃ V) : ∃ G : V → ℝ, ∀ x y,
    n * dist x y + G x ≤ G y + total f * fwd f x y := by
  let h : ℕ → V := fun l => f (l : ZMod n)
  let X : ℕ → ℝ := fun k => ∑ i ∈ range k, dist (h i) (h (i + 1))
  have hX : X n = total f := by
    simp only [X, total, h]
    rw [sum_zmod]
    simp
  have hpos : ∀ x, h (f.symm x).val = x := fun x => by simp [h]
  have h0n : h 0 = h n := by simp [h]
  have key : ∀ x y, dist x y + X (f.symm x).val ≤ X (f.symm y).val +
      total f * (if (f.symm y).val < (f.symm x).val then 1 else 0 : ℕ) := by
    intro x y
    have hI : ∀ {a b : ℕ}, a ≤ b → dist (h a) (h b) + X a ≤ X b := by
      intro a b hab
      have e := sum_range_add_sum_Ico (fun i => dist (h i) (h (i + 1))) hab
      have := dist_le_Ico_sum_dist h hab
      simp only [X]
      linarith
    split_ifs with hlt
    · have h1 := hI (ZMod.val_lt (f.symm x)).le
      have h2 := hI (Nat.zero_le (f.symm y).val)
      have h3 := dist_triangle (h (f.symm x).val) (h n) (h (f.symm y).val)
      have h4 : X 0 = 0 := by simp [X]
      rw [hX] at h1
      rw [h4, h0n] at h2
      rw [hpos] at h1 h2 h3
      rw [hpos] at h3
      push_cast
      linarith
    · have h1 := hI (not_lt.1 hlt)
      rw [hpos, hpos] at h1
      push_cast
      linarith
  refine ⟨fun x => n * X (f.symm x).val - total f * (f.symm x).val, fun x y => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (key x y) (Nat.cast_nonneg (α := ℝ) n)
  have h2 : (fwd f x y : ℝ) + (f.symm x).val = (f.symm y).val +
      (if (f.symm y).val < (f.symm x).val then 1 else 0 : ℕ) * n := by
    exact_mod_cast fwd_pos f x y
  have h3 : (fwd f x y : ℝ) = (f.symm y).val +
      (if (f.symm y).val < (f.symm x).val then 1 else 0 : ℕ) * n - (f.symm x).val := by linarith
  rw [h3]
  nlinarith

lemma length_tour (hn : 3 ≤ n) (f : ZMod n ≃ V) :
    length (univ.image (fun i : ZMod n => s(f i, f (i + 1)))) = total f := by
  unfold length total
  rw [sum_image fun a _ b _ h => edge_inj hn f h]
  simp

lemma cost_dist_le (f : ZMod n ≃ V) (t : List V) :
    n * cost (fun x y : V => dist x y) (carcs t) ≤ total f * cost (fwd f) (carcs t) := by
  obtain ⟨G, hG⟩ := step_le f
  have path : ∀ (l : List V) (x y : V), n * cost (fun x y : V => dist x y) (arcs x l y) + G x ≤
      G y + total f * cost (fwd f) (arcs x l y) := by
    intro l
    induction l with
    | nil => intro x y; simpa [arcs] using hG x y
    | cons z l ih =>
      intro x y
      have h1 := ih z y
      have h2 := hG x z
      simp only [arcs, cost_cons]
      push_cast
      rw [mul_add, mul_add]
      linarith
  cases t with
  | nil => simp [carcs]
  | cons x l => have := path l x x; simp only [carcs]; linarith

omit [Fintype V] [DecidableEq V] [PseudoMetricSpace V] in
lemma arcs_zip (x : V) (l : List V) (y : V) : arcs x l y = (x :: l).zip (l ++ [y]) := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih => simp [arcs, ih]

omit [Fintype V] [DecidableEq V] [PseudoMetricSpace V] in
lemma mem_carcs_iff {t : List V} (p : V × V) : p ∈ carcs t ↔
    ∃ (i : ℕ) (h : i < t.length), p = (t[i], t[(i + 1) % t.length]'(Nat.mod_lt _ (by omega))) := by
  have hz : carcs t = t.zip (t.rotate 1) := by
    cases t with
    | nil => rfl
    | cons x l => simp [carcs, arcs_zip]
  rw [hz, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < t.length := by simpa using hi
    exact ⟨i, hi', by simp [List.getElem_rotate]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, by simp [List.getElem_rotate]⟩

/-- Edge set of a cyclic list. -/
def edgeSet (L : List (V × V)) : Finset (Sym2 V) := (L.map fun p => s(p.1, p.2)).toFinset

omit [PseudoMetricSpace V] in
lemma tour_of_list {t : List V} (hn : t.Nodup) (hV : ∀ x, x ∈ t) (h3 : 3 ≤ t.length) :
    IsTour (edgeSet (carcs t)) := by
  have := tour_of_fin h3 (hn.getEquivOfForallMemList t hV)
  convert this using 1
  ext x
  simp only [edgeSet, List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and,
    mem_carcs_iff, List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i.val, i.isLt, rfl⟩, rfl⟩

lemma length_edgeSet (L : List (V × V)) :
    length (edgeSet L) ≤ cost (fun x y : V => dist x y) L := by
  induction L with
  | nil => simp [edgeSet, length]
  | cons p L ih =>
    have e : edgeSet (p :: L) = {s(p.1, p.2)} ∪ edgeSet L := by
      ext x; simp [edgeSet]
    rw [e, cost_cons]
    refine (length_union_le _ _).trans ?_
    simp only [length, sum_singleton, len_mk] at ih ⊢
    linarith

lemma card_nb {H : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag) (x : V) :
    #(nb (fun a b => s(a, b) ∈ H) univ x) + 1 + deg H x = Fintype.card V := by
  have e : nb (fun a b => s(a, b) ∈ H) univ x =
      (univ.erase x) \ ({v | s(x, v) ∈ H} : Finset V) := by
    ext y; simp [nb]
  have hsub : ({v | s(x, v) ∈ H} : Finset V) ⊆ univ.erase x := by
    intro y hy
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rintro rfl
    exact hl _ (mem_filter.1 hy).2 (Sym2.mk_isDiag_iff.2 rfl)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have := card_le_card hsub
  rw [e, card_sdiff_of_subset hsub, deg_eq_card]
  rw [card_erase_of_mem (mem_univ x), card_univ] at this ⊢
  omega

/-- A Hamiltonian cycle of winding number at most `a + 1` is a tour of at most `a + 1` times the
length of the circle. -/
lemma tour_of_good (hn : 3 ≤ n) (f : ZMod n ≃ V) {H : Finset (Sym2 V)} {a : ℕ} {t : List V}
    (h : Good (fun a b => s(a, b) ∈ H) (fwd f) n univ a t) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ (a + 1 : ℕ) * total f := by
  obtain ⟨htn, htV, htc, htb⟩ := h
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hmem : ∀ x, x ∈ t := fun x => List.mem_toFinset.1 (htV ▸ mem_univ x)
  have hlen : t.length = n := by
    rw [← List.toFinset_card_of_nodup htn, htV, card_univ, hcard]
  refine ⟨edgeSet (carcs t), tour_of_list htn hmem (by omega), ?_, ?_⟩
  · intro x hx
    simp only [edgeSet, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact htc p hp
  · refine (length_edgeSet _).trans ?_
    have h1 := cost_dist_le f t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have htot : 0 ≤ total f := sum_nonneg fun _ _ => dist_nonneg
    have h3 : ((cost (fwd f) (carcs t) : ℕ) : ℝ) ≤ (a + 1 : ℕ) * n := by exact_mod_cast htb
    have h4 := mul_le_mul_of_nonneg_left h3 htot
    have h5 : n * cost (fun x y : V => dist x y) (carcs t) ≤ n * ((a + 1 : ℕ) * total f) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 hn0

/-- If `N ≤ 2δ`, then `H` contains a tour of length at most `N - δ` times any tour. -/
theorem exists_tour_le {δ : ℕ} {H C : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hδ : ∀ v, δ ≤ deg H v) (h2 : Fintype.card V ≤ 2 * δ) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ (Fintype.card V - δ : ℕ) * length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hnb := card_nb hl
  have hδn : δ + 1 ≤ n := by
    have := hnb (f 0); have := hδ (f 0); omega
  obtain ⟨t, ht⟩ := exists_good (circ_fwd f) (by omega)
    (H := fun a b => s(a, b) ∈ H) (fun x y h => by rwa [Sym2.eq_swap])
    (fun x h => hl _ h (Sym2.mk_isDiag_iff.2 rfl)) n univ (n - δ - 1)
    (by rw [card_univ, hcard]) (by rw [card_univ, hcard]; omega)
    (fun x _ => by have := hnb x; have := hδ x; omega)
  have := tour_of_good hn f ht
  rw [length_tour hn, hcard]
  rwa [show n - δ - 1 + 1 = n - δ by omega] at this

/-- Any tour is at most `⌊N/2⌋` times any other. -/
theorem tour_le_half {T C : Finset (Sym2 V)} (hT : IsTour T) (hC : IsTour C) :
    length T ≤ (Fintype.card V / 2 : ℕ) * length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  obtain ⟨m, _, g, hm, rfl⟩ := hT
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hmn : m = n := by rw [← hcard, ← Fintype.card_congr g, ZMod.card]
  subst hmn
  rw [length_tour hn, length_tour hn, hcard]
  obtain ⟨G, hG⟩ := step_le f
  have hn0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htot : 0 ≤ total f := sum_nonneg fun _ _ => dist_nonneg
  have shift : ∀ F : V → ℝ, ∑ i, F (g (i + 1)) = ∑ i, F (g i) := fun F =>
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i => F (g i)
  have shiftZ : ∑ i, f.symm (g (i + 1)) = ∑ i, f.symm (g i) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i => f.symm (g i)
  have b1 : m * total g ≤ total f * (∑ i, fwd f (g i) (g (i + 1)) : ℕ) := by
    have := sum_le_sum fun i (_ : i ∈ univ) => hG (g i) (g (i + 1))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, shift G] at this
    push_cast
    unfold total at this ⊢
    linarith
  have b2 : m * total g ≤ total f * (∑ i, fwd f (g (i + 1)) (g i) : ℕ) := by
    have := sum_le_sum fun i (_ : i ∈ univ) => hG (g (i + 1)) (g i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, shift G] at this
    have e : total g = ∑ i, dist (g (i + 1)) (g i) := sum_congr rfl fun i _ => dist_comm _ _
    rw [e]
    push_cast
    linarith
  have hdiv : m ∣ ∑ i, fwd f (g i) (g (i + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [fwd, ZMod.natCast_val, ZMod.cast_id', id_eq]
    rw [sum_sub_distrib, shiftZ, sub_self]
  have hsum : ∑ i, fwd f (g i) (g (i + 1)) + ∑ i, fwd f (g (i + 1)) (g i) = m * m := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => m) fun i _ => (circ_fwd f).add _ _ ?_]
    · simp [ZMod.card]
    · intro h
      exact one_ne hn (by simpa using (g.injective h).symm)
  obtain ⟨k, hk⟩ := hdiv
  have hcase : ∃ j : ℕ, j ≤ m / 2 ∧ m * total g ≤ total f * (m * j : ℕ) := by
    by_cases hk2 : k ≤ m / 2
    · exact ⟨k, hk2, hk ▸ b1⟩
    · have hkm : k ≤ m := by
        have : m * k ≤ m * m := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨m - k, by omega, ?_⟩
      have : ∑ i, fwd f (g (i + 1)) (g i) = m * (m - k) := by
        rw [Nat.mul_sub]; omega
      exact this ▸ b2
  obtain ⟨j, hj, hb⟩ := hcase
  have hj' : (j : ℝ) ≤ (m / 2 : ℕ) := by exact_mod_cast hj
  have h4 := mul_le_mul_of_nonneg_left hj' htot
  have h5 : m * total g ≤ m * ((m / 2 : ℕ) * total f) := by
    push_cast at hb h4 ⊢
    nlinarith
  exact le_of_mul_le_mul_left h5 hn0

/-- **Upper bound.** A graph with minimum degree `≥ δ` that contains a tour contains one of length
at most `min (N / 2) (N - δ)` times any tour. -/
theorem min_degree_upper {δ : ℕ} {H C : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hδ : ∀ v, δ ≤ deg H v) (hT : ∃ T, IsTour T ∧ T ⊆ H) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧
      length T ≤ (min (Fintype.card V / 2) (Fintype.card V - δ) : ℕ) * length C := by
  by_cases h : Fintype.card V / 2 ≤ Fintype.card V - δ
  · obtain ⟨T, hT, hTH⟩ := hT
    rw [min_eq_left h]
    exact ⟨T, hT, hTH, tour_le_half hT hC⟩
  · rw [min_eq_right (by omega)]
    exact exists_tour_le hl hδ (by omega) hC

end Upper

section Lower

/-- Two clusters: distance `1` across, `ε` inside. -/
noncomputable def clusterDist (n s : ℕ) (ε : ℝ) (a b : Fin n) : ℝ :=
  if a = b then 0 else if (a.val < s ↔ b.val < s) then ε else 1

/-- The two-cluster metric space. -/
@[instance_reducible] noncomputable def clusterMetric (n s : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    MetricSpace (Fin n) where
  dist := clusterDist n s ε
  dist_self a := by simp [clusterDist]
  dist_comm a b := by simp only [clusterDist, eq_comm, iff_comm]
  dist_triangle a b c := by
    simp only [clusterDist]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hbc : b = c
      · subst hbc; simp
      · rw [ite_eq_right hab, ite_eq_right hbc]
        by_cases hac : a = c
        · rw [ite_eq_left hac]; split_ifs <;> linarith
        · rw [ite_eq_right hac]
          by_cases h1 : a.val < s <;> by_cases h2 : b.val < s <;> by_cases h3 : c.val < s <;>
            simp [h1, h2, h3] <;> linarith
  eq_of_dist_eq_zero {a b} h := by
    by_contra hab
    simp only [clusterDist, hab, ite_false] at h
    split_ifs at h <;> linarith

lemma card_low {N s : ℕ} (h : s ≤ N) : #({a | a.val < s} : Finset (Fin N)) = s := by
  have : ({a | a.val < s} : Finset (Fin N)) =
      (univ : Finset (Fin s)).map (Fin.castLEEmb h) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h => ⟨⟨a, h⟩, by ext; simp⟩, by rintro ⟨b, rfl⟩; simp⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- The two-cluster metric: some tour avoids every edge inside the first `s` vertices, and every
such tour costs nearly `s` times the cheapest. -/
theorem cluster_lower {N s : ℕ} (hN : 3 ≤ N) (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ N) {η : ℝ}
    (hη : 0 < η) :
    ∃ _ : MetricSpace (Fin N),
      (∃ T : Finset (Sym2 (Fin N)), IsTour T ∧
        ∀ a b : Fin N, a.val < s → b.val < s → s(a, b) ∉ T) ∧
      ∃ C : Finset (Sym2 (Fin N)), IsTour C ∧ 0 < length C ∧
        ∀ T : Finset (Sym2 (Fin N)), IsTour T →
          (∀ a b : Fin N, a.val < s → b.val < s → s(a, b) ∉ T) →
          (s - η) * length C ≤ length T := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set ε : ℝ := min 1 (2 * η / (s * N)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : s * (N * ε) ≤ 2 * η := by
    have : ε ≤ 2 * η / (s * N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let M := clusterMetric N s ε hε0 hε1
  have hd : ∀ a b : Fin N, dist a b = clusterDist N s ε a b := fun _ _ => rfl
  let adj : Fin N → Fin N → Prop := fun a b => a ≠ b ∧ ¬ (a.val < s ∧ b.val < s)
  have hadj : ∀ a b, adj a b ↔ adj b a := fun a b => by
    simp only [adj, ne_comm, and_comm]
  let S : Finset (Fin N) := {a | a.val < s}
  have hSc : #S = s := card_low (by omega)
  let H := edgesOf adj hadj
  have hmem : ∀ a b, s(a, b) ∈ H ↔ adj a b := fun a b => mem_edgesOf a b
  have hloop : ∀ x ∈ H, ¬ x.IsDiag := by
    intro x
    induction x using Sym2.ind with
    | _ a b =>
      intro hx hd
      exact ((hmem a b).1 hx).1 (Sym2.mk_isDiag_iff.1 hd)
  have hdeg : ∀ v, N - s ≤ deg H v := by
    intro v
    rw [deg_eq_card]
    by_cases hv : v.val < s
    · have e : ({u | s(v, u) ∈ H} : Finset (Fin N)) = univ \ S := by
        ext u
        simp only [hmem, adj, S, mem_filter, mem_univ, true_and, mem_sdiff, hv]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rintro rfl
        exact h hv
      rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc]
    · have e : ({u | s(v, u) ∈ H} : Finset (Fin N)) = univ.erase v := by
        ext u
        simp only [hmem, adj, mem_filter, mem_univ, true_and, mem_erase, and_true, hv, false_and,
          not_false_eq_true]
        exact ne_comm
      rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
  have hC := tour_of_fin hN (Equiv.refl (Fin N))
  set C := univ.image fun t : Fin N =>
    s((Equiv.refl (Fin N)) t, (Equiv.refl (Fin N)) ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
    with hCdef
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  obtain ⟨T₀, hT₀, hT₀H, _⟩ := exists_tour_le hloop hdeg (by rw [hcard]; omega) hC
  have hClen : length C ≤ 2 + N * ε := by
    have e : C = univ.biUnion fun t : Fin N =>
        {s(t, (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))} := by
      rw [hCdef, biUnion_singleton]; rfl
    rw [e]
    refine (length_biUnion_le _ _).trans ?_
    have hstep : ∀ t : Fin N, length ({s(t, (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))}) ≤
        ε + if t ∈ ({⟨s - 1, by omega⟩, ⟨N - 1, by omega⟩} : Finset (Fin N)) then 1 else 0 := by
      intro t
      simp only [length, sum_singleton, len_mk, hd, clusterDist]
      by_cases ht : t ∈ ({⟨s - 1, by omega⟩, ⟨N - 1, by omega⟩} : Finset (Fin N))
      · rw [ite_eq_left ht]; split_ifs <;> linarith
      · rw [ite_eq_right ht]
        simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or] at ht
        have hlt : t.val + 1 < N := by have := t.isLt; omega
        simp only [Nat.mod_eq_of_lt hlt]
        have : (t.val < s ↔ t.val + 1 < s) := by omega
        simp only [this, ite_true]
        split_ifs <;> linarith
    refine (sum_le_sum fun t _ => hstep t).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, mul_one]
    have : (#({⟨s - 1, by omega⟩, ⟨N - 1, by omega⟩} : Finset (Fin N)) : ℝ) ≤ 2 := by
      exact_mod_cast card_le_two
    linarith
  have hCpos : 0 < length C := by
    have hne : C.Nonempty := card_pos.1 (by rw [hC.card, hcard]; omega)
    refine sum_pos (fun x hx => ?_) hne
    have hdiag := hC.loopless x hx
    clear hx
    induction x using Sym2.ind with
    | _ a b =>
      rw [len_mk]
      exact dist_pos.2 fun h => hdiag (Sym2.mk_isDiag_iff.2 h)
  refine ⟨M, ⟨T₀, hT₀, fun a b ha hb h => ((hmem a b).1 (hT₀H h)).2 ⟨ha, hb⟩⟩, C, hC, hCpos,
    fun T hT hTS => ?_⟩
  have hlong : #{x ∈ T | isLong S x = true} = 2 * s := by
    rw [card_long, sum_congr rfl (g := fun _ => 2), sum_const, hSc, smul_eq_mul, mul_comm]
    intro u hu
    rw [← hT.deg_eq u, deg_eq_card]
    unfold longDeg
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hv hvS
    exact hTS u v (mem_filter.1 hu).2 (mem_filter.1 hvS).2 hv
  have hTlen : (2 * s : ℝ) ≤ length T := by
    have h1 : ∑ x ∈ T with isLong S x = true, (1 : ℝ) ≤ ∑ x ∈ T with isLong S x = true, len x := by
      refine sum_le_sum fun x hx => ?_
      have hx' := (mem_filter.1 hx).2
      clear hx
      induction x using Sym2.ind with
      | _ a b =>
        rw [isLong_mk] at hx'
        simp only [S, mem_filter, mem_univ, true_and] at hx'
        have hab : a ≠ b := by rintro rfl; exact hx' Iff.rfl
        rw [len_mk, hd, clusterDist, ite_eq_right hab, ite_eq_right hx']
    have h2 : ∑ x ∈ T with isLong S x = true, len x ≤ length T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => len_nonneg x
    rw [sum_const, hlong, nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    linarith
  by_cases hsη : (s : ℝ) - η ≤ 0
  · have : ((s : ℝ) - η) * length C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsη hCpos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hClen (not_le.1 hsη).le
    have h2 : 0 ≤ η * (N * ε) := by positivity
    nlinarith

/-- **Lower bound.** The factor `min (N / 2) (N - δ)` cannot be improved. -/
theorem min_degree_lower {N δ : ℕ} (hN : 3 ≤ N) (hδ : δ < N) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MetricSpace V)
      (H C : Finset (Sym2 V)), Fintype.card V = N ∧ (∀ x ∈ H, ¬ x.IsDiag) ∧
      (∀ v, δ ≤ deg H v) ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧ IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → ((min (N / 2) (N - δ) : ℕ) - η) * length C ≤ length T := by
  set s := min (N / 2) (N - δ) with hs
  have hs1 : 1 ≤ s := by omega
  have hs2 : 2 * s ≤ N := by omega
  obtain ⟨M, ⟨T₀, hT₀, hT₀S⟩, C, hC, hCpos, hlow⟩ := cluster_lower hN hs1 hs2 hη
  let adj : Fin N → Fin N → Prop := fun a b => a ≠ b ∧ ¬ (a.val < s ∧ b.val < s)
  have hadj : ∀ a b, adj a b ↔ adj b a := fun a b => by
    simp only [adj, ne_comm, and_comm]
  have hmem : ∀ a b, s(a, b) ∈ edgesOf adj hadj ↔ adj a b := fun a b => mem_edgesOf a b
  refine ⟨Fin N, inferInstance, inferInstance, M, edgesOf adj hadj, C, Fintype.card_fin N,
    fun x => ?_, fun v => ?_, ⟨T₀, hT₀, fun x hx => ?_⟩, hC, hCpos, fun T hT hTH => ?_⟩
  · induction x using Sym2.ind with
    | _ a b => exact fun hx hd => ((hmem a b).1 hx).1 (Sym2.mk_isDiag_iff.1 hd)
  · have hinj : N - s ≤ #{u | s(v, u) ∈ edgesOf adj hadj} := by
      have hS : #({u | u.val < s} : Finset (Fin N)) = s := card_low (by omega)
      by_cases hv : v.val < s
      · have e : (univ \ ({u | u.val < s} : Finset (Fin N))) ⊆
            ({u | s(v, u) ∈ edgesOf adj hadj} : Finset (Fin N)) := by
          intro u hu
          simp only [mem_sdiff, mem_univ, true_and, mem_filter] at hu
          refine mem_filter.2 ⟨mem_univ _, (hmem v u).2 ⟨?_, fun h => hu h.2⟩⟩
          rintro rfl
          exact hu hv
        have := card_le_card e
        rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS] at this
      · have e : univ.erase v ⊆ ({u | s(v, u) ∈ edgesOf adj hadj} : Finset (Fin N)) := by
          intro u hu
          exact mem_filter.2 ⟨mem_univ _, (hmem v u).2 ⟨(mem_erase.1 hu).1.symm, fun h => hv h.1⟩⟩
        have := card_le_card e
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
        omega
    rw [deg_eq_card]
    omega
  · have hd := hT₀.loopless x hx
    revert hx hd
    induction x using Sym2.ind with
    | _ a b =>
      exact fun hx hd => (hmem a b).2 ⟨fun h => hd (Sym2.mk_isDiag_iff.2 h),
        fun h => hT₀S a b h.1 h.2 hx⟩
  · exact hlow T hT fun a b ha hb h => ((hmem a b).1 (hTH h)).2 ⟨ha, hb⟩

end Lower

end TourSuperclass

#print axioms TourSuperclass.min_degree_upper
#print axioms TourSuperclass.min_degree_lower
