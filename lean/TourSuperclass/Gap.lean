import TourSuperclass.Weights

/-!
Linear upper bound of `open/gap_bound/GAP_BOUND.md`: for metric weights, every tour inside an
optimal `G'_k` costs at most `2k` times any tour.
-/

open Finset

namespace TourSuperclass

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]

omit [Fintype V] [DecidableEq V] in
/-- Length of an unordered pair. -/
noncomputable def len (x : Sym2 V) : ℝ := Sym2.lift ⟨fun a b => dist a b, dist_comm⟩ x

omit [Fintype V] [DecidableEq V] in
@[simp] lemma len_mk (a b : V) : len s(a, b) = dist a b := rfl

omit [Fintype V] [DecidableEq V] in
lemma len_nonneg (x : Sym2 V) : 0 ≤ len x := by
  induction x using Sym2.ind with
  | _ a b => exact dist_nonneg

/-- Total length of an edge set. -/
noncomputable def length (H : Finset (Sym2 V)) : ℝ := ∑ x ∈ H, len x

/-- `r u` is the distance from `u` to its `j`-th nearest other vertex. -/
structure IsRadius (j : ℕ) (r : V → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ r u
  lt : ∀ u, #{v | v ≠ u ∧ dist u v < r u} < j
  le : ∀ u, j ≤ #{v | v ≠ u ∧ dist u v ≤ r u}

lemma exists_radius {j : ℕ} (hj : 1 ≤ j) (hN : j < Fintype.card V) :
    ∃ r : V → ℝ, IsRadius j r := by
  have key : ∀ u : V, ∃ ρ : ℝ, 0 ≤ ρ ∧ #{v | v ≠ u ∧ dist u v < ρ} < j ∧
      j ≤ #{v | v ≠ u ∧ dist u v ≤ ρ} := by
    intro u
    let A : Finset V := {w | j ≤ #{v | v ≠ u ∧ dist u v ≤ dist u w}}
    have hne : (univ.erase u).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ u), card_univ]; omega
    have hA : A.Nonempty := by
      obtain ⟨w, _, hw⟩ := exists_max_image (univ.erase u) (fun v => dist u v) hne
      refine ⟨w, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have : ({v | v ≠ u ∧ dist u v ≤ dist u w} : Finset V) = univ.erase u := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, hw v (by simp [h])⟩⟩
      rw [this, card_erase_of_mem (mem_univ u), card_univ]; omega
    obtain ⟨w, hwA, hw⟩ := exists_min_image A (fun v => dist u v) hA
    refine ⟨dist u w, dist_nonneg, ?_, (mem_filter.1 hwA).2⟩
    by_contra hcon
    push Not at hcon
    have hB : ({v | v ≠ u ∧ dist u v < dist u w} : Finset V).Nonempty :=
      card_pos.1 (by omega)
    obtain ⟨z, hz, hmax⟩ := exists_max_image _ (fun v => dist u v) hB
    have hz' := (mem_filter.1 hz).2
    have hzA : z ∈ A := by
      refine mem_filter.2 ⟨mem_univ _, hcon.trans (card_le_card fun v hv => ?_)⟩
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1, hmax v hv⟩
    exact absurd (hw z hzA) (not_le.2 hz'.2)
  choose r h1 h2 h3 using key
  exact ⟨r, h1, h2, h3⟩

omit [Fintype V] [DecidableEq V] [PseudoMetricSpace V] in
lemma sum_zmod {n : ℕ} [NeZero n] (g : ZMod n → ℝ) :
    ∑ i, g i = ∑ l ∈ range n, g (l : ZMod n) := by
  symm
  refine sum_nbij (fun l => (l : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    have := (ZMod.natCast_eq_natCast_iff' a b n).1 h
    rwa [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
  · intro i _
    exact ⟨i.val, mem_coe.2 (mem_range.2 (ZMod.val_lt i)), ZMod.natCast_zmod_val i⟩

omit [Fintype V] [DecidableEq V] [PseudoMetricSpace V] in
/-- A cyclic sequence goes from one value to another and back. -/
lemma cyclic_variation {n : ℕ} [NeZero n] (g : ZMod n → ℝ) (a b : ZMod n) :
    2 * (g a - g b) ≤ ∑ i, dist (g i) (g (i + 1)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) (fun i => dist (g i) (g (i + 1))), sum_zmod]
  let h : ℕ → ℝ := fun l => g (a + (l : ZMod n))
  have hs : ∀ l ∈ range n, dist (g (Equiv.addLeft a (l : ZMod n)))
      (g (Equiv.addLeft a (l : ZMod n) + 1)) = dist (h l) (h (l + 1)) := by
    intro l _
    simp [h, add_assoc]
  rw [sum_congr rfl hs]
  set m := (b - a).val with hm
  have hmn : m ≤ n := (ZMod.val_lt _).le
  have h0 : h 0 = g a := by simp [h]
  have hb : h m = g b := by simp [h, hm]
  have hn : h n = g a := by simp [h]
  have p := dist_le_range_sum_dist h m
  have q := dist_le_Ico_sum_dist h hmn
  rw [h0, hb] at p
  rw [hb, hn] at q
  rw [← sum_range_add_sum_Ico _ hmn]
  have p' : g a - g b ≤ dist (g a) (g b) := by rw [Real.dist_eq]; exact le_abs_self _
  have q' : g a - g b ≤ dist (g b) (g a) := by rw [dist_comm]; exact p'
  linarith

/-- Moats: if `S` is separated and no ball of radius `r x` is everything, a tour pays `∑ r`. -/
lemma moat {r : V → ℝ} (hr : ∀ u, 0 ≤ r u) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (r x + r y) / 2 ≤ dist x y)
    (hfar : ∀ x, ∃ v, r x ≤ dist x v) {C : Finset (Sym2 V)} (hC : IsTour C) :
    ∑ x ∈ S, r x ≤ length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  let φ : V → V → ℝ := fun x v => max 0 (r x / 2 - dist x v)
  have hedge : ∀ a b : V, ∑ x ∈ S, dist (φ x a) (φ x b) ≤ dist a b := by
    intro a b
    have hlip : ∀ x, dist (φ x a) (φ x b) ≤ dist a b := by
      intro x
      have h1 := dist_triangle x a b
      have h2 := dist_triangle x b a
      rw [dist_comm b a] at h2
      rw [Real.dist_eq, abs_le]
      simp only [φ]
      have := dist_nonneg (x := a) (y := b)
      constructor <;> rcases max_cases 0 (r x / 2 - dist x a) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases max_cases 0 (r x / 2 - dist x b) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith
    -- at most one moat contains a given vertex
    have huniq : ∀ v, ∀ x ∈ S, ∀ y ∈ S, 0 < φ x v → 0 < φ y v → x = y := by
      intro v x hx y hy h1 h2
      by_contra hne
      have h1' : 0 < r x / 2 - dist x v := by simpa [φ] using h1
      have h2' : 0 < r y / 2 - dist y v := by simpa [φ] using h2
      have := hS x hx y hy hne
      have t := dist_triangle x v y
      rw [dist_comm v y] at t
      linarith
    have hnn : ∀ x v, 0 ≤ φ x v := fun x v => le_max_left _ _
    by_cases ha : ∃ x ∈ S, 0 < φ x a
    · obtain ⟨x, hx, hxa⟩ := ha
      have hza : ∀ y ∈ S, y ≠ x → φ y a = 0 := fun y hy hne =>
        le_antisymm (not_lt.1 fun h => hne (huniq a y hy x hx h hxa)) (hnn y a)
      by_cases hb : ∃ y ∈ S, y ≠ x ∧ 0 < φ y b
      · obtain ⟨y, hy, hyx, hyb⟩ := hb
        have hzb : ∀ z ∈ S, z ≠ y → φ z b = 0 := fun z hz hne =>
          le_antisymm (not_lt.1 fun h => hne (huniq b z hz y hy h hyb)) (hnn z b)
        have hsub : ∑ z ∈ S, dist (φ z a) (φ z b) =
            ∑ z ∈ ({x, y} : Finset V), dist (φ z a) (φ z b) := by
          symm
          refine sum_subset (fun z hz => ?_) (fun z hz hne => ?_)
          · rcases mem_insert.1 hz with rfl | h
            · exact hx
            · rw [mem_singleton.1 h]; exact hy
          · have h1 : z ≠ x := fun h => hne (by simp [h])
            have h2 : z ≠ y := fun h => hne (by simp [h])
            rw [hza z hz h1, hzb z hz h2, dist_self]
        rw [hsub, sum_pair (Ne.symm hyx), hza y hy hyx, hzb x hx (Ne.symm hyx),
          Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_of_pos hxa, abs_of_pos hyb]
        have e1 : φ x a = r x / 2 - dist x a := max_eq_right (by
          have : 0 < r x / 2 - dist x a := by simpa [φ] using hxa
          exact this.le)
        have e2 : φ y b = r y / 2 - dist y b := max_eq_right (by
          have : 0 < r y / 2 - dist y b := by simpa [φ] using hyb
          exact this.le)
        rw [e1, e2]
        have := hS x hx y hy (Ne.symm hyx)
        have t1 := dist_triangle x a y
        have t2 := dist_triangle a b y
        rw [dist_comm b y] at t2
        linarith
      · push Not at hb
        rw [sum_eq_single_of_mem x hx]
        · exact hlip x
        · intro y hy hne
          rw [hza y hy hne, le_antisymm (hb y hy hne) (hnn y b), dist_self]
    · push Not at ha
      by_cases hb : ∃ y ∈ S, 0 < φ y b
      · obtain ⟨y, hy, hyb⟩ := hb
        rw [sum_eq_single_of_mem y hy]
        · exact hlip y
        · intro z hz hne
          have : φ z b = 0 :=
            le_antisymm (not_lt.1 fun h => hne (huniq b z hz y hy h hyb)) (hnn z b)
          rw [le_antisymm (ha z hz) (hnn z a), this, dist_self]
      · push Not at hb
        rw [sum_eq_zero fun x hx => by
          rw [le_antisymm (ha x hx) (hnn x a), le_antisymm (hb x hx) (hnn x b), dist_self]]
        exact dist_nonneg
  have hlen : length (univ.image (fun i : ZMod n => s(f i, f (i + 1)))) =
      ∑ i, dist (f i) (f (i + 1)) := by
    unfold length
    rw [sum_image fun a _ b _ h => edge_inj hn f h]
    simp
  rw [hlen]
  calc ∑ x ∈ S, r x ≤ ∑ x ∈ S, ∑ i, dist (φ x (f i)) (φ x (f (i + 1))) := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨v, hv⟩ := hfar x
        have hvar := cyclic_variation (fun i => φ x (f i)) (f.symm x) (f.symm v)
        simp only [Equiv.apply_symm_apply] at hvar
        have e1 : φ x x = r x / 2 := by
          simp only [φ, dist_self, sub_zero]
          exact max_eq_right (by linarith [hr x])
        have e2 : φ x v = 0 := max_eq_left (by linarith [hr x])
        rw [e1, e2] at hvar
        linarith
    _ = ∑ i, ∑ x ∈ S, dist (φ x (f i)) (φ x (f (i + 1))) := sum_comm
    _ ≤ ∑ i, dist (f i) (f (i + 1)) := sum_le_sum fun i _ => hedge _ _

omit [Fintype V] in
/-- Greedy selection in decreasing order of `r`. -/
lemma greedy (r : V → ℝ) (U : Finset V) :
    ∃ (S : Finset V) (c : V → V), S ⊆ U ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (r x + r y) / 2 ≤ dist x y) ∧
      ∀ u ∈ U, c u ∈ S ∧ r u ≤ r (c u) ∧ (c u = u ∨ dist (c u) u < r (c u)) := by
  induction U using Finset.induction_on_min_value r with
  | empty => exact ⟨∅, id, by simp, by simp, by simp⟩
  | insert a U ha hmin ih =>
    obtain ⟨S, c, hSU, hsep, hc⟩ := ih
    have hne : ∀ u ∈ U, u ≠ a := fun u hu h => ha (h ▸ hu)
    by_cases h : ∃ x ∈ S, dist x a < (r x + r a) / 2
    · obtain ⟨x, hx, hxa⟩ := h
      refine ⟨S, Function.update c a x, hSU.trans (subset_insert _ _), hsep, fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · have := hmin x (hSU hx)
        rw [Function.update_self]
        exact ⟨hx, this, Or.inr (by linarith)⟩
      · rw [Function.update_of_ne (hne u hu)]
        exact hc u hu
    · push Not at h
      refine ⟨insert a S, Function.update c a a, insert_subset_insert _ hSU, ?_, fun u hu => ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.1 hx with rfl | hx2 <;> rcases mem_insert.1 hy with rfl | hy2
        · exact absurd rfl hxy
        · have := h y hy2
          rw [dist_comm, add_comm]; exact this
        · exact h x hx2
        · exact hsep x hx2 y hy2 hxy
      · rcases mem_insert.1 hu with rfl | hu
        · rw [Function.update_self]
          exact ⟨mem_insert_self _ _, le_rfl, Or.inl rfl⟩
        · rw [Function.update_of_ne (hne u hu)]
          exact ⟨mem_insert_of_mem (hc u hu).1, (hc u hu).2⟩

/-- **Nearest-neighbour lemma.** `∑ r_j ≤ j · w(C)` for every tour `C`. -/
theorem sum_radius_le {j : ℕ} (hN : j < Fintype.card V) {r : V → ℝ}
    (hr : IsRadius j r) {C : Finset (Sym2 V)} (hC : IsTour C) :
    ∑ u, r u ≤ j * length C := by
  obtain ⟨S, c, _, hsep, hc⟩ := greedy r univ
  have hfar : ∀ x, ∃ v, r x ≤ dist x v := by
    intro x
    by_contra h
    push Not at h
    have h1 := hr.lt x
    have : ({v | v ≠ x ∧ dist x v < r x} : Finset V) = univ.erase x := by
      ext v; simp [h v]
    rw [this, card_erase_of_mem (mem_univ x), card_univ] at h1
    omega
  calc ∑ u, r u = ∑ x ∈ S, ∑ u with c u = x, r u :=
        (sum_fiberwise_of_maps_to (fun u _ => (hc u (mem_univ u)).1) _).symm
    _ ≤ ∑ x ∈ S, j * r x := by
        refine sum_le_sum fun x _ => ?_
        have hcard : #{u | c u = x} ≤ j := by
          have hsub : ({u | c u = x} : Finset V) ⊆
              insert x ({v | v ≠ x ∧ dist x v < r x} : Finset V) := by
            intro u hu
            have hu' : c u = x := (mem_filter.1 hu).2
            obtain ⟨_, _, h⟩ := hc u (mem_univ u)
            rw [hu'] at h
            by_cases hux : u = x
            · simp [hux]
            · rcases h with h | h
              · exact absurd h.symm hux
              · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hux, h⟩)
          have h1 := card_le_card hsub
          have h2 := card_insert_le x ({v | v ≠ x ∧ dist x v < r x} : Finset V)
          have h3 := hr.lt x
          omega
        calc ∑ u with c u = x, r u ≤ ∑ u with c u = x, r x := by
              refine sum_le_sum fun u hu => ?_
              have := (hc u (mem_univ u)).2.1
              rwa [(mem_filter.1 hu).2] at this
          _ = #{u | c u = x} * r x := by rw [sum_const, nsmul_eq_mul]
          _ ≤ j * r x := by
              apply mul_le_mul_of_nonneg_right _ (hr.nonneg x)
              exact_mod_cast hcard
    _ = j * ∑ x ∈ S, r x := by rw [mul_sum]
    _ ≤ j * length C :=
        mul_le_mul_of_nonneg_left (moat hr.nonneg S hsep hfar hC) (Nat.cast_nonneg j)

/-- A vertex of degree `< j` has a non-neighbour within its `j`-th radius. -/
lemma exists_near {j : ℕ} {r : V → ℝ} (hr : IsRadius j r) {H : Finset (Sym2 V)} {u : V}
    (hd : deg H u < j) : ∃ v, v ≠ u ∧ dist u v ≤ r u ∧ s(u, v) ∉ H := by
  by_contra h
  push Not at h
  have : #{v | v ≠ u ∧ dist u v ≤ r u} ≤ deg H u := by
    unfold deg
    refine card_le_card_of_injOn (fun v => s(u, v)) (fun v hv => ?_) (fun a _ b _ hab => ?_)
    · have hv' := (mem_filter.1 hv).2
      exact mem_coe.2 (mem_filter.2 ⟨h v hv'.1 hv'.2, Sym2.mem_mk_left _ _⟩)
    · exact Sym2.congr_right.1 hab
  have := hr.le u
  omega

omit [Fintype V] [PseudoMetricSpace V] in
lemma deg_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) (u : V) : deg A u ≤ deg B u :=
  card_le_card (filter_subset_filter _ h)

/-- Edges at `u` that repair a degree deficit of at most two. -/
lemma repair {k : ℕ} (hk : 2 ≤ k) {r r' : V → ℝ} (hr : IsRadius k r)
    (hr' : IsRadius (k - 1) r') (H : Finset (Sym2 V)) (u : V) (hd : k ≤ deg H u + 2) :
    ∃ E : Finset (Sym2 V), (∀ x ∈ E, ¬ x.IsDiag) ∧ k ≤ deg (H ∪ E) u ∧
      length E ≤ r u + r' u := by
  have h0 := hr.nonneg u
  have h0' := hr'.nonneg u
  by_cases h1 : k ≤ deg H u
  · exact ⟨∅, by simp, by simpa using h1, by simpa [length] using add_nonneg h0 h0'⟩
  by_cases h2 : k ≤ deg H u + 1
  · obtain ⟨v, hv, hvr, hvH⟩ := exists_near hr (H := H) (u := u) (by omega)
    refine ⟨{s(u, v)}, ?_, ?_, ?_⟩
    · simpa using Ne.symm hv
    · rw [union_comm, ← insert_eq, deg_insert hvH]
      simpa using h2
    · simp only [length, sum_singleton, len_mk]; linarith
  · obtain ⟨v, hv, hvr, hvH⟩ := exists_near hr' (H := H) (u := u) (by omega)
    have hd1 : deg (insert s(u, v) H) u = deg H u + 1 := by rw [deg_insert hvH]; simp
    obtain ⟨z, hz, hzr, hzH⟩ := exists_near hr (H := insert s(u, v) H) (u := u) (by omega)
    have hne : s(u, z) ≠ s(u, v) := fun h => hzH (h ▸ mem_insert_self _ _)
    refine ⟨{s(u, z), s(u, v)}, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simpa using Ne.symm hz
      · rw [mem_singleton.1 hx]; simpa using Ne.symm hv
    · have : H ∪ {s(u, z), s(u, v)} = insert s(u, z) (insert s(u, v) H) := by
        ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
      rw [this, deg_insert hzH, hd1]
      simp only [Sym2.mem_iff, true_or, ite_true]
      omega
    · simp only [length, sum_pair hne, len_mk]; linarith

omit [Fintype V] in
lemma length_union_le (A B : Finset (Sym2 V)) : length (A ∪ B) ≤ length A + length B := by
  unfold length
  rw [← sum_union_inter]
  linarith [sum_nonneg fun x (_ : x ∈ A ∩ B) => len_nonneg x]

omit [Fintype V] in
lemma length_biUnion_le (S : Finset V) (E : V → Finset (Sym2 V)) :
    length (S.biUnion E) ≤ ∑ u ∈ S, length (E u) := by
  induction S using Finset.induction_on with
  | empty => simp [length]
  | insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (length_union_le _ _).trans (by linarith)

omit [PseudoMetricSpace V] in
lemma IsTour.loopless {C : Finset (Sym2 V)} (h : IsTour C) : ∀ x ∈ C, ¬ x.IsDiag := by
  obtain ⟨n, _, f, hn, rfl⟩ := h
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.1 hx
  intro hd
  have := f.injective (Sym2.mk_isDiag_iff.1 hd)
  exact one_ne hn (by simpa using this.symm)

/-- `F` is an optimal `G'_k`. -/
def IsOptimal (k : ℕ) (F : Finset (Sym2 V)) : Prop :=
  Feasible k F ∧ ∀ H : Finset (Sym2 V), Feasible k H → length F ≤ length H

/-- **Linear gap bound.** Every tour `T` in an optimal `G'_k` is at most `2k` times any tour. -/
theorem tour_le_two_k {k : ℕ} (hk : 2 ≤ k) (hN : k < Fintype.card V)
    {F T C : Finset (Sym2 V)} (hF : IsOptimal k F) (hT : IsTour T) (hTF : T ⊆ F)
    (hC : IsTour C) : length T ≤ 2 * k * length C := by
  obtain ⟨r, hr⟩ := exists_radius (V := V) (j := k) (by omega) hN
  obtain ⟨r', hr'⟩ := exists_radius (V := V) (j := k - 1) (by omega) (by omega)
  have hdeg : ∀ u, k ≤ deg (F \ T ∪ C) u + 2 := by
    intro u
    have h1 := hF.1.2.2 u
    have h2 : deg F u ≤ deg (F \ T) u + deg T u := by
      unfold deg
      rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
        sdiff_union_of_subset hTF]
    have h3 := hT.deg_eq u
    have h4 := deg_mono (subset_union_left (s₁ := F \ T) (s₂ := C)) u
    omega
  choose E hE1 hE2 hE3 using fun u => repair hk hr hr' (F \ T ∪ C) u (hdeg u)
  have hfeas : Feasible k (F \ T ∪ C ∪ univ.biUnion E) := by
    refine ⟨fun x hx => ?_, ⟨C, hC, ?_⟩, fun u => ?_⟩
    · rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · exact hF.1.1 x (mem_sdiff.1 hx).1
        · exact hC.loopless x hx
      · obtain ⟨u, _, hu⟩ := mem_biUnion.1 hx
        exact hE1 u x hu
    · exact subset_union_right.trans subset_union_left
    · exact (hE2 u).trans (deg_mono
        (union_subset_union_right (subset_biUnion_of_mem E (mem_univ u))) u)
  have hopt := hF.2 _ hfeas
  have b1 := length_union_le (F \ T ∪ C) (univ.biUnion E)
  have b2 := length_union_le (F \ T) C
  have b3 := length_biUnion_le univ E
  have b4 : ∑ u, length (E u) ≤ ∑ u, (r u + r' u) := sum_le_sum fun u _ => hE3 u
  rw [sum_add_distrib] at b4
  have c1 := sum_radius_le hN hr hC
  have c2 := sum_radius_le (by omega) hr' hC
  have hsplit : length (F \ T) + length T = length F := sum_sdiff hTF
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at c2
  nlinarith

end TourSuperclass

#print axioms TourSuperclass.sum_radius_le
#print axioms TourSuperclass.tour_le_two_k
