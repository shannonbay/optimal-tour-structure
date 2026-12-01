import TourSuperclass.OneEdge

/-!
Two remaining statements about adding an edge.

`one_edge_reduction` (`open/edge_addition/EDGE_ADDITION.md`, section 1): the largest ratio of one added
edge is attained by a path plus one Hamiltonian cycle, with the distances of a circle.

`exact_steps` (issue #29): an exact rule for adding one edge, applied to all missing edges of a
Hamiltonian cycle, finds an optimal tour of the complete graph.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

/-- Shorter-arc distance between points at positions `X` on a circle of circumference `W`. -/
@[instance_reducible] noncomputable def arcMetric {V : Type*} (X : V → ℝ) (W : ℝ)
    (h : ∀ a b, |X a - X b| ≤ W) : PseudoMetricSpace V where
  dist a b := min |X a - X b| (W - |X a - X b|)
  dist_self a := by
    have := h a a
    simp only [sub_self, abs_zero, sub_zero] at this ⊢
    exact min_eq_left this
  dist_comm a b := by rw [abs_sub_comm]
  dist_triangle a b c := by
    have h1 := h a b
    have h2 := h b c
    have h3 := h a c
    rcases min_choice |X a - X b| (W - |X a - X b|) with e1 | e1 <;>
      rcases min_choice |X b - X c| (W - |X b - X c|) with e2 | e2 <;> rw [e1, e2]
    · refine (min_le_left _ _).trans ?_
      have := abs_sub_le (X a) (X b) (X c)
      exact this
    · refine (min_le_right _ _).trans ?_
      have := abs_sub_le (X b) (X a) (X c)
      rw [abs_sub_comm (X b) (X a)] at this
      linarith
    · refine (min_le_right _ _).trans ?_
      have := abs_sub_le (X a) (X c) (X b)
      rw [abs_sub_comm (X c) (X b)] at this
      linarith
    · have k1 := abs_le.1 h1
      have k2 := abs_le.1 h2
      rcases abs_cases (X a - X b) with ⟨p, _⟩ | ⟨p, _⟩ <;>
        rcases abs_cases (X b - X c) with ⟨q, _⟩ | ⟨q, _⟩ <;>
        rcases abs_cases (X a - X c) with ⟨r, _⟩ | ⟨r, _⟩ <;>
        rw [p] at h1 ⊢ <;> rw [q] at h2 ⊢ <;> rw [r] at h3 ⊢ <;>
        first
        | exact (min_le_right _ _).trans (by linarith)
        | exact (min_le_left _ _).trans (by linarith)

/-- The distances are those of a circle on which `T` goes round once. -/
def IsArcMetric {V : Type*} [Fintype V] [DecidableEq V] (M : PseudoMetricSpace V)
    (T : Finset (Sym2 V)) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (f : ZMod n ≃ V) (X : V → ℝ),
    T = univ.image (fun i : ZMod n => s(f i, f (i + 1))) ∧
    (∀ i j : ZMod n, i.val ≤ j.val → X (f i) ≤ X (f j)) ∧
    (∀ a b, |X a - X b| ≤ @length V M T) ∧
    ∀ a b, M.dist a b = min |X a - X b| (@length V M T - |X a - X b|)

/-- Replacing the distances by those along a tour `T` keeps the length of `T` and shortens nothing. -/
theorem exists_arc {V : Type*} [Fintype V] [DecidableEq V] [inst : PseudoMetricSpace V]
    {T : Finset (Sym2 V)} (hT : IsTour T) :
    ∃ M : PseudoMetricSpace V, IsArcMetric M T ∧ @length V M T = @length V inst T ∧
      ∀ T' : Finset (Sym2 V), @length V inst T' ≤ @length V M T' := by
  obtain ⟨n, hn0, f, hn, rfl⟩ := hT
  obtain ⟨G, hG⟩ := step_le f
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set W := total f with hW
  let X : V → ℝ := fun x => (G x + W * (f.symm x).val) / n
  -- along the tour
  have up : ∀ x y, (f.symm x).val ≤ (f.symm y).val → dist x y ≤ X y - X x := fun x y hxy => by
    have h1 := hG x y
    have h2 := fwd_pos f x y
    rw [ite_eq_right (by omega), zero_mul, add_zero] at h2
    have h3 : (fwd f x y : ℝ) = (f.symm y).val - (f.symm x).val := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h2
    simp only [X]
    rw [← sub_div, le_div_iff₀ hnpos]
    rw [h3] at h1
    nlinarith
  have round : ∀ x y, (f.symm x).val ≤ (f.symm y).val → dist x y ≤ W - (X y - X x) := fun x y hxy => by
    by_cases he : (f.symm x).val = (f.symm y).val
    · have hxy' : x = y := f.symm.injective (ZMod.val_injective n he)
      subst hxy'
      have : 0 ≤ W := sum_nonneg fun _ _ => dist_nonneg
      simp [this]
    have h1 := hG y x
    have h2 := fwd_pos f y x
    rw [ite_eq_left (by omega), one_mul] at h2
    have h3 : (fwd f y x : ℝ) = (f.symm x).val + n - (f.symm y).val := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [dist_comm]
    have h4 : W - (X y - X x) = (n * W - (G y + W * (f.symm y).val - (G x + W * (f.symm x).val))) / n := by
      simp only [X]
      rw [← sub_div]
      field_simp
    rw [h4, le_div_iff₀ hnpos]
    rw [h3] at h1
    nlinarith
  have hbound : ∀ a b, |X a - X b| ≤ W := by
    intro a b
    rcases le_total (f.symm a).val (f.symm b).val with h | h
    · have h1 := up a b h
      have h2 := round a b h
      have := dist_nonneg (x := a) (y := b)
      rw [abs_le]; constructor <;> linarith
    · have h1 := up b a h
      have h2 := round b a h
      have := dist_nonneg (x := b) (y := a)
      rw [abs_le]; constructor <;> linarith
  have hM : ∀ a b, (arcMetric X W hbound).dist a b = min |X a - X b| (W - |X a - X b|) :=
    fun _ _ => rfl
  have hdom : ∀ a b : V, dist a b ≤ (arcMetric X W hbound).dist a b := by
    intro a b
    rw [hM]
    rcases le_total (f.symm a).val (f.symm b).val with h | h
    · have h1 := up a b h
      have h2 := round a b h
      have h0 := dist_nonneg (x := a) (y := b)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact le_min h1 h2
    · have h1 := up b a h
      have h2 := round b a h
      have h0 := dist_nonneg (x := b) (y := a)
      rw [abs_of_nonneg (by linarith), dist_comm]
      exact le_min h1 h2
  have hlen : ∀ T' : Finset (Sym2 V), length T' ≤ @length V (arcMetric X W hbound) T' := fun T' =>
    sum_le_sum fun x _ => by
      induction x using Sym2.ind with
      | _ a b => exact hdom a b
  -- the tour keeps its length
  have hTl : @length V (arcMetric X W hbound) (univ.image fun i : ZMod n => s(f i, f (i + 1))) = W := by
    refine le_antisymm ?_ ?_
    · rw [@length_tour V _ _ (arcMetric X W hbound) n hn0 hn f]
      have hstep : ∀ i : ZMod n, (arcMetric X W hbound).dist (f i) (f (i + 1)) ≤
          (G (f (i + 1)) - G (f i) + W * fwd f (f i) (f (i + 1))) / n := by
        intro i
        rw [hM]
        rcases le_or_gt (f.symm (f i)).val (f.symm (f (i + 1))).val with h | h
        · have h0 := (dist_nonneg).trans (up _ _ h)
          have h2 := fwd_pos f (f i) (f (i + 1))
          rw [ite_eq_right (by omega), zero_mul, add_zero] at h2
          have h3 : (fwd f (f i) (f (i + 1)) : ℝ) =
              (f.symm (f (i + 1))).val - (f.symm (f i)).val := by
            rw [eq_sub_iff_add_eq]; exact_mod_cast h2
          refine (min_le_left _ _).trans (le_of_eq ?_)
          rw [abs_sub_comm, abs_of_nonneg h0, h3]
          simp only [X]
          ring
        · have h0 := (dist_nonneg).trans (up _ _ h.le)
          have h2 := fwd_pos f (f i) (f (i + 1))
          rw [ite_eq_left h, one_mul] at h2
          have h3 : (fwd f (f i) (f (i + 1)) : ℝ) =
              (f.symm (f (i + 1))).val + n - (f.symm (f i)).val := by
            rw [eq_sub_iff_add_eq]; exact_mod_cast h2
          refine (min_le_right _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg h0, h3]
          simp only [X]
          field_simp
          ring
      have hfwd : ∀ i : ZMod n, fwd f (f i) (f (i + 1)) = 1 := fun i => by
        unfold fwd
        simp only [Equiv.symm_apply_apply, add_sub_cancel_left]
        exact ZMod.val_one'' (by omega)
      refine (sum_le_sum fun i (_ : i ∈ (univ : Finset (ZMod n))) => hstep i).trans (le_of_eq ?_)
      rw [← sum_div, sum_add_distrib, sum_sub_distrib]
      have hs : ∑ i, G (f (i + 1)) = ∑ i, G (f i) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i => G (f i)
      rw [hs, sub_self, zero_add]
      simp only [hfwd, Nat.cast_one, mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    · have := hlen (univ.image fun i : ZMod n => s(f i, f (i + 1)))
      rwa [length_tour hn f] at this
  refine ⟨arcMetric X W hbound, ⟨n, hn0, f, X, rfl, fun i j hij => ?_, ?_, ?_⟩, ?_, hlen⟩
  · have := up (f i) (f j) (by simpa using hij)
    have := dist_nonneg (x := f i) (y := f j)
    linarith
  · rw [hTl]; exact hbound
  · rw [hTl]; exact hM
  · rw [hTl, length_tour hn f]

/-- **Reduction.** If adding `e` to `H` shortens the best tour by a factor `K`, then so does adding `e`
to the path `T \ {e}` together with any one tour `C` of `H`, for the distances along `T`. -/
theorem one_edge_reduction {V : Type*} [Fintype V] [DecidableEq V] [inst : PseudoMetricSpace V]
    {H T C : Finset (Sym2 V)} {e : Sym2 V} {K : ℝ} (he : e ∉ H) (hT : IsTour T)
    (hTH : T ⊆ insert e H) (hC : IsTour C) (hCH : C ⊆ H)
    (h : ∀ T', IsTour T' → T' ⊆ H → K * @length V inst T ≤ @length V inst T') :
    ∃ M : PseudoMetricSpace V, IsArcMetric M T ∧ T.erase e ∪ C ⊆ H ∧ e ∉ T.erase e ∪ C ∧
      T ⊆ insert e (T.erase e ∪ C) ∧ IsTour C ∧
      ∀ T', IsTour T' → T' ⊆ T.erase e ∪ C → K * @length V M T ≤ @length V M T' := by
  obtain ⟨M, hM, hMT, hMl⟩ := exists_arc hT
  have hsub : T.erase e ∪ C ⊆ H := by
    refine union_subset (fun x hx => ?_) hCH
    obtain ⟨h1, h2⟩ := mem_erase.1 hx
    exact (mem_insert.1 (hTH h2)).resolve_left h1
  refine ⟨M, hM, hsub, fun h' => he (hsub h'), fun x hx => ?_, hC, fun T' hT' hT'H => ?_⟩
  · by_cases hxe : x = e
    · exact mem_insert.2 (Or.inl hxe)
    · exact mem_insert_of_mem (mem_union_left _ (mem_erase.2 ⟨hxe, hx⟩))
  · rw [hMT]
    exact (h T' hT' (hT'H.trans hsub)).trans (hMl T')

/-! ### Exact steps solve the problem -/

/-- `C` is an optimal tour of `G`. -/
def Opt {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] (G C : Finset (Sym2 V)) : Prop :=
  IsTour C ∧ C ⊆ G ∧ ∀ T, IsTour T → T ⊆ G → length C ≤ length T

/-- Apply a rule for adding one edge to a list of edges. -/
def addAll {V : Type*} [DecidableEq V]
    (step : Finset (Sym2 V) → Finset (Sym2 V) → Sym2 V → Finset (Sym2 V))
    (G C : Finset (Sym2 V)) (es : List (Sym2 V)) : Finset (Sym2 V) × Finset (Sym2 V) :=
  es.foldl (fun p e => (insert e p.1, step p.1 p.2 e)) (G, C)

/-- **Exact steps solve the problem.** Suppose `step` turns an optimal tour of any graph `G` into an
optimal tour of `G ∪ {e}`. Starting from any Hamiltonian cycle `C` and adding the other edges one at a
time, `N (N - 3) / 2` uses of `step` give an optimal tour of the complete graph. -/
theorem exact_steps {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    (step : Finset (Sym2 V) → Finset (Sym2 V) → Sym2 V → Finset (Sym2 V))
    (hstep : ∀ G C e, Opt G C → Opt (insert e G) (step G C e)) {C : Finset (Sym2 V)} (hC : IsTour C) :
    ∃ es : List (Sym2 V), es.length + Fintype.card V = (Fintype.card V).choose 2 ∧
      IsTour (addAll step C C es).2 ∧
      ∀ T : Finset (Sym2 V), IsTour T → length (addAll step C C es).2 ≤ length T := by
  -- the start: a cycle is its own only tour
  have hstart : Opt C C := by
    refine ⟨hC, subset_rfl, fun T hT hTC => ?_⟩
    rw [eq_of_subset_of_card_le hTC (by rw [hT.card, hC.card])]
  have hrun : ∀ (es : List (Sym2 V)) (G D : Finset (Sym2 V)), Opt G D →
      Opt (addAll step G D es).1 (addAll step G D es).2 ∧ (addAll step G D es).1 = G ∪ es.toFinset := by
    intro es
    induction es with
    | nil => intro G D h; exact ⟨h, by simp [addAll]⟩
    | cons e es ih =>
      intro G D h
      obtain ⟨h1, h2⟩ := ih _ _ (hstep G D e h)
      refine ⟨h1, ?_⟩
      have : (addAll step G D (e :: es)).1 = (addAll step (insert e G) (step G D e) es).1 := rfl
      rw [this, h2]
      ext x
      simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
  let E : Finset (Sym2 V) := {x | ¬ x.IsDiag}
  have hE : #E = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag]
  have hCE : C ⊆ E := fun x hx => mem_filter.2 ⟨mem_univ _, hC.loopless x hx⟩
  obtain ⟨⟨h1, _, h3⟩, h4⟩ := hrun (E \ C).toList C C hstart
  refine ⟨(E \ C).toList, ?_, h1, fun T hT => h3 T hT ?_⟩
  · rw [length_toList, ← hE, ← hC.card]
    exact card_sdiff_add_card_eq_card hCE
  · rw [h4]
    intro x hx
    have hxE : x ∈ E := mem_filter.2 ⟨mem_univ _, hT.loopless x hx⟩
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (by simp [hxE, hxC])

end TourSuperclass

#print axioms TourSuperclass.one_edge_reduction
#print axioms TourSuperclass.exact_steps
