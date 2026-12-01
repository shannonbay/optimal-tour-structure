import TourSuperclass.Blocking

/-!
Theorem 2 of `open/tour_blocking/TOUR_BLOCKING.md`: over graphs on `N ≥ 3m + 2` vertices with exactly
`m` missing edges, the worst metric ratio of the best tour in the graph to the best tour is exactly
the largest `s` with `s.choose 2 ≤ m`.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

namespace Winding

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]

/-- Insert a path into a step: at most one unit of winding per vertex. -/
lemma insert_path (hc : Circ N d) {t : List V} (h2 : 2 ≤ t.length) (htc : Cyc H t) {x x' : V}
    (hx : (x, x') ∈ carcs t) {mid : List V} (hH : ∀ p ∈ arcs x mid x', H p.1 p.2) :
    ∃ t' : List V, t'.Perm (mid ++ t) ∧ Cyc H t' ∧
      cost d (carcs t') ≤ cost d (carcs t) + mid.length * N := by
  obtain ⟨rest, hr⟩ := arc_rot h2 hx
  have hcyc := hr.cyc htc
  refine ⟨x :: (mid ++ x' :: rest), ?_, fun p hp => ?_, ?_⟩
  · refine List.Perm.trans ?_ (hr.perm.symm.append_left mid)
    refine List.perm_iff_count.2 fun z => ?_
    simp only [List.count_cons, List.count_append]
    ring
  · simp only [carcs, arcs_append, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hH p hp
    · exact hcyc p (by simp [carcs, arcs, hp])
  · have h1 := path_le hc x mid x'
    rw [cost_perm d hr.carcs]
    simp only [carcs, arcs_append, cost_append, arcs, cost_cons]
    omega

/-- A step whose ends are adjacent to `p` and to `q`. -/
lemma find_step [Fintype V] (hs : ∀ x y, H x y → H y x) {t : List V} (htn : t.Nodup) {p q : V}
    (hp : p ∉ t) (hq : q ∉ t) (h : #(nb H univ p) + #(nb H univ q) < t.length) :
    ∃ e ∈ carcs t, H e.1 p ∧ H q e.2 := by
  by_contra hno
  push Not at hno
  have hcount := count_carcs (t := t) (fun z => decide (H z p)) (fun z => decide (H q z))
    (fun e he => by simpa using hno e he)
  rw [countP_eq htn, countP_eq htn] at hcount
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcount
  have e1 : #{z ∈ t.toFinset | H z p} + #{z ∈ t.toFinset | ¬ H z p} = #t.toFinset :=
    card_filter_add_card_filter_not _
  rw [List.toFinset_card_of_nodup htn] at e1
  have e2 : #{z ∈ t.toFinset | ¬ H z p} ≤ #(nb H univ p) := by
    refine card_le_card fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    refine mem_filter.2 ⟨mem_univ _, ?_, fun h => h2 (hs _ _ h)⟩
    rintro rfl
    exact hp (List.mem_toFinset.1 h1)
  have e3 : #{z ∈ t.toFinset | ¬ H q z} ≤ #(nb H univ q) := by
    refine card_le_card fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    refine mem_filter.2 ⟨mem_univ _, ?_, h2⟩
    rintro rfl
    exact hq (List.mem_toFinset.1 h1)
  omega

/-- With `m` missing edges, `N ≥ 3m + 2` vertices and `2m < (a + 1)(a + 2)`, there is a Hamiltonian
cycle of winding number at most `a + 1`. -/
theorem exists_good_edges [Fintype V] (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x)
    (hi : ∀ x, ¬ H x x) {m a : ℕ} (hm : ∑ x, #(nb H univ x) = 2 * m)
    (hcard : 3 * m + 2 ≤ Fintype.card V) (ha : 2 * m < (a + 1) * (a + 2)) :
    ∃ t, Good H d N univ a t := by
  let B : Finset V := {x | #(nb H univ x) = 0}
  -- there are many vertices with no missing edge
  have hB : ∀ p : V, 2 * #(nb H univ p) + 1 ≤ #B := by
    intro p
    have e1 : #B + #{x : V | ¬ #(nb H univ x) = 0} = Fintype.card V := by
      rw [← card_univ]; exact card_filter_add_card_filter_not _
    have e2 : ∑ x ∈ univ.erase p, #(nb H univ x) + #(nb H univ p) = 2 * m := by
      rw [← hm]; exact sum_erase_add _ _ (mem_univ p)
    have e3 : #(({x : V | ¬ #(nb H univ x) = 0} : Finset V).erase p) ≤
        ∑ x ∈ univ.erase p, #(nb H univ x) := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun x hx => ?_).trans
        (sum_le_sum_of_subset (erase_subset_erase p (subset_univ _)))
      have := (mem_filter.1 (mem_erase.1 hx).2).2
      omega
    have e4 : #(nb H univ p) ≤ #(({x : V | ¬ #(nb H univ x) = 0} : Finset V).erase p) := by
      refine card_le_card fun x hx => ?_
      obtain ⟨_, hxp, hH⟩ := mem_filter.1 hx
      refine mem_erase.2 ⟨hxp, mem_filter.2 ⟨mem_univ _, fun h0 => ?_⟩⟩
      have : p ∈ nb H univ x := mem_filter.2 ⟨mem_univ _, hxp.symm, fun h => hH (hs _ _ h)⟩
      rw [card_eq_zero.1 h0] at this
      exact absurd this (notMem_empty p)
    have e5 := pred_card_le_card_erase (s := ({x : V | ¬ #(nb H univ x) = 0} : Finset V)) (a := p)
    omega
  have hBadj : ∀ b ∈ B, ∀ x, x ≠ b → H b x := by
    intro b hb x hx
    by_contra h
    have : x ∈ nb H univ b := mem_filter.2 ⟨mem_univ _, hx, h⟩
    rw [card_eq_zero.1 (mem_filter.1 hb).2] at this
    exact absurd this (notMem_empty x)
  have hB2 : 2 ≤ #B := by
    have e1 : #B + #{x : V | ¬ #(nb H univ x) = 0} = Fintype.card V := by
      rw [← card_univ]; exact card_filter_add_card_filter_not _
    have e3 : #({x : V | ¬ #(nb H univ x) = 0} : Finset V) ≤ ∑ x, #(nb H univ x) := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset (subset_univ _))
      have := (mem_filter.1 hx).2
      omega
    omega
  have key : ∀ (k : ℕ) (S : Finset V), B ⊆ S → #(S \ B) = k → ∃ t, Good H d N S a t := by
    intro k
    induction k with
    | zero =>
      intro S hBS hk
      obtain rfl : S = B :=
        Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)) hBS
      obtain ⟨t, h1, h2, h3, h4⟩ := exists_good hc hN hs hi _ B 0 rfl (by omega) fun x hx => by
        have := card_le_card (filter_subset_filter (fun y => y ≠ x ∧ ¬ H x y) (subset_univ B))
        have h0 := (mem_filter.1 hx).2
        unfold nb at h0 ⊢
        omega
      exact ⟨t, h1, h2, h3, h4.trans (Nat.mul_le_mul_right N (by omega))⟩
    | succ k ih =>
      intro S hBS hk
      -- a vertex with few non-neighbours in `S`
      obtain ⟨v, hv, hvmin⟩ := exists_min_image (S \ B) (fun x => #(nb H S x))
        (card_pos.1 (by omega))
      obtain ⟨hvS, hvB⟩ := mem_sdiff.1 hv
      have hq : #(nb H S v) ≤ a := by
        by_contra hlt
        push Not at hlt
        have hsub : insert v (nb H S v) ⊆ S \ B := by
          refine insert_subset hv fun x hx => ?_
          obtain ⟨hxS, hxv, hH⟩ := mem_filter.1 hx
          exact mem_sdiff.2 ⟨hxS, fun hxB => hH (hs _ _ (hBadj x hxB v hxv.symm))⟩
        have c1 := card_le_card hsub
        rw [card_insert_of_notMem (by simp [nb])] at c1
        have c2 : #(S \ B) * (a + 1) ≤ ∑ x ∈ S \ B, #(nb H S x) := by
          rw [← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun x hx => (Nat.succ_le_of_lt hlt).trans (hvmin x hx)
        have c3 : ∑ x ∈ S \ B, #(nb H S x) ≤ ∑ x, #(nb H univ x) :=
          (sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_univ S))).trans
            (sum_le_sum_of_subset (subset_univ _))
        have c4 : (a + 2) * (a + 1) ≤ #(S \ B) * (a + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hBe : B ⊆ S.erase v := fun x hx => mem_erase.2 ⟨fun h => hvB (h ▸ hx), hBS hx⟩
      obtain ⟨t, htn, htS, htc, htb⟩ := ih (S.erase v) hBe (by
        rw [erase_sdiff_comm, card_erase_of_mem hv, hk]; rfl)
      have htm : ∀ x, x ∈ t ↔ x ≠ v ∧ x ∈ S := fun x => by
        rw [← List.mem_toFinset, htS, mem_erase]
      have hvt : v ∉ t := fun h => ((htm v).1 h).1 rfl
      have htl : #B ≤ t.length := by
        rw [← List.toFinset_card_of_nodup htn, htS]; exact card_le_card hBe
      obtain ⟨j, hj⟩ := cycle_mod hc t
      have hja : j ≤ a + 1 := by
        rw [hj] at htb; exact Nat.le_of_mul_le_mul_right htb hN
      -- package a list that permutes `v :: t`
      have pack : ∀ t' : List V, t'.Perm (v :: t) → Cyc H t' →
          cost d (carcs t') ≤ (a + 1) * N → ∃ t, Good H d N S a t := by
        intro t' hp hcyc hb
        refine ⟨t', hp.nodup_iff.2 (List.nodup_cons.2 ⟨hvt, htn⟩), ?_, hcyc, hb⟩
        ext x
        rw [List.mem_toFinset, hp.mem_iff, List.mem_cons, htm]
        constructor
        · rintro (rfl | h)
          · exact hvS
          · exact h.2
        · intro h
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxv, h⟩
      by_cases hja' : j ≤ a
      · have hBv := hB v
        obtain ⟨⟨x, x'⟩, he, h1, h2⟩ := find_step hs htn hvt hvt (by omega)
        obtain ⟨t', hp, hcyc, hcost⟩ := insert_path hc (by omega) htc he (mid := [v])
          (by simpa [arcs] using ⟨h1, h2⟩)
        refine pack t' (by simpa using hp) hcyc (hcost.trans ?_)
        rw [hj, ← add_mul]
        exact Nat.mul_le_mul_right N (by simp; omega)
      obtain rfl : j = a + 1 := by omega
      have hbad : t.countP (fun z => !decide (H v z)) ≤ #(nb H S v) := by
        rw [countP_eq htn]
        refine card_le_card fun z hz => ?_
        simp only [mem_filter, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at hz
        exact mem_filter.2 ⟨((htm z).1 hz.1).2, ((htm z).1 hz.1).1, hz.2⟩
      have hnbS : #(nb H S v) ≤ #(nb H univ v) :=
        card_le_card (filter_subset_filter _ (subset_univ S))
      have hBv := hB v
      obtain ⟨c, mid, hp, hc2, hcc, hcost, hmid, hends⟩ :=
        replace_window hc hN hs htn htc hvt hj (by omega) (by omega)
      by_cases hm0 : mid = []
      · subst hm0
        refine pack c (by simpa using hp) hcc ?_
        simp only [List.length_nil, zero_mul, add_zero] at hcost
        rw [hcost]; exact htb
      obtain ⟨p, hpm, q, hqm, hpath⟩ := hends hm0
      have hnd : (mid ++ c).Nodup := hp.nodup_iff.2 (List.nodup_cons.2 ⟨hvt, htn⟩)
      obtain ⟨_, hcn, hdis⟩ := List.nodup_append.1 hnd
      have hmc : ∀ z ∈ mid, z ∉ c := fun z hz hz' => hdis z hz z hz' rfl
      have hcl : #B ≤ c.length := by
        rw [← List.toFinset_card_of_nodup hcn]
        refine card_le_card fun b hb => List.mem_toFinset.2 ?_
        have hbt : b ∈ mid ++ c := hp.mem_iff.2
          (List.mem_cons_of_mem _ ((htm b).2 ⟨fun h => hvB (h ▸ hb), hBS hb⟩))
        rcases List.mem_append.1 hbt with h | h
        · exact absurd (hs _ _ (hBadj b hb v fun h' => hvB (h' ▸ hb))) (hmid b h).2
        · exact h
      have hBp := hB p
      have hBq := hB q
      obtain ⟨⟨x, x'⟩, he, h1, h2⟩ := find_step hs hcn (hmc p hpm) (hmc q hqm) (by omega)
      obtain ⟨t', hp', hcyc, hcost'⟩ := insert_path hc hc2 hcc he (hpath x x' h1 h2)
      refine pack t' (hp'.trans hp) hcyc ?_
      rw [hcost] at hcost'
      exact hcost'.trans htb
  exact key _ univ (subset_univ _) rfl

end Winding

/-- **Upper bound.** If `H` misses exactly `m` edges, `N ≥ 3m + 2`, and `m < (s + 1).choose 2`, then
`H` contains a tour of length at most `s` times any tour. -/
theorem edges_upper {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] {m s : ℕ}
    {H C : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hm : #H + m = (Fintype.card V).choose 2) (hN : 3 * m + 2 ≤ Fintype.card V)
    (hs : m < (s + 1).choose 2) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ s * length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := by
    cases s with
    | zero => simp at hs
    | succ a => exact ⟨a, rfl⟩
  have hchoose : ∀ k : ℕ, (k + 1).choose 2 * 2 = (k + 1) * k := fun k => by
    have := Nat.triangle_succ k
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
  have hsum : ∑ x, #(nb (fun a b => s(a, b) ∈ H) univ x) = 2 * m := by
    have h1 : ∑ x, (#(nb (fun a b => s(a, b) ∈ H) univ x) + 1 + deg H x) = n * n := by
      rw [sum_congr rfl fun x _ => card_nb hl x, sum_const, card_univ, hcard, smul_eq_mul]
    rw [sum_add_distrib, sum_add_distrib, sum_deg hl, sum_const, card_univ, hcard, smul_eq_mul,
      mul_one] at h1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := hchoose k
    rw [hcard] at hm
    nlinarith
  obtain ⟨t, ht⟩ := exists_good_edges (circ_fwd f) (by omega)
    (H := fun a b => s(a, b) ∈ H) (fun x y h => by rwa [Sym2.eq_swap])
    (fun x h => hl _ h (Sym2.mk_isDiag_iff.2 rfl)) (a := a) hsum hN (by
      have := hchoose (a + 1)
      nlinarith)
  rw [length_tour hn]
  exact tour_of_good hn f ht

/-- A missing clique on `s ≤ N / 2` vertices: the factor `s` cannot be improved. -/
theorem clique_lower {N m s : ℕ} (hN : 3 ≤ N) (hm : N + m ≤ N.choose 2) (hs : s.choose 2 ≤ m)
    (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MetricSpace V)
      (H C : Finset (Sym2 V)), Fintype.card V = N ∧ (∀ x ∈ H, ¬ x.IsDiag) ∧
      #H + m = N.choose 2 ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧ IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → (s - η) * length C ≤ length T := by
  obtain ⟨M, ⟨T₀, hT₀, hT₀S⟩, C, hC, hCpos, hlow⟩ := cluster_lower (N := N) (by omega) hs1 hs2 hη
  let S : Finset (Fin N) := {a | a.val < s}
  have hS : #S = s := card_low (by omega)
  let E : Finset (Sym2 (Fin N)) := {x | ¬ x.IsDiag}
  have hE : #E = N.choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]
  let K : Finset (Sym2 (Fin N)) := S.offDiag.image Sym2.mk.uncurry
  have hK : #K = s.choose 2 := by
    rw [← hS]; exact Sym2.card_image_offDiag S
  have hKmem : ∀ x ∈ K, ∃ a b, a.val < s ∧ b.val < s ∧ a ≠ b ∧ x = s(a, b) := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hab
    exact ⟨a, b, (mem_filter.1 h1).2, (mem_filter.1 h2).2, h3, rfl⟩
  have hT₀E : T₀ ⊆ E := fun x hx => mem_filter.2 ⟨mem_univ _, hT₀.loopless x hx⟩
  have hKE : K ⊆ E \ T₀ := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hKmem x hx
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => hab (Sym2.mk_isDiag_iff.1 h)⟩,
      hT₀S a b ha hb⟩
  have hroom : m ≤ #(E \ T₀) := by
    rw [card_sdiff_of_subset hT₀E, hE, hT₀.card, Fintype.card_fin]
    omega
  obtain ⟨X, hKX, hXE, hXc⟩ := exists_subsuperset_card_eq hKE (hK ▸ hs) hroom
  refine ⟨Fin N, inferInstance, inferInstance, M, E \ X, C, Fintype.card_fin N,
    fun x hx => (mem_filter.1 (mem_sdiff.1 hx).1).2, ?_, ⟨T₀, hT₀, fun x hx => ?_⟩, hC, hCpos,
    fun T hT hTH => hlow T hT fun a b ha hb h => ?_⟩
  · have hXE' : X ⊆ E := hXE.trans sdiff_subset
    have := card_le_card hXE'
    rw [card_sdiff_of_subset hXE', hXc]
    omega
  · exact mem_sdiff.2 ⟨hT₀E hx, fun h => (mem_sdiff.1 (hXE h)).2 hx⟩
  · have hab : a ≠ b := fun hab => hT.loopless _ h (Sym2.mk_isDiag_iff.2 hab)
    refine (mem_sdiff.1 (hTH h)).2 (hKX (mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨?_, ?_, hab⟩, rfl⟩))
    · exact mem_filter.2 ⟨mem_univ _, ha⟩
    · exact mem_filter.2 ⟨mem_univ _, hb⟩

/-- **Lower bound.** If `s.choose 2 ≤ m` and `N ≥ 3m + 2`, the factor `s` cannot be improved. -/
theorem edges_lower {N m s : ℕ} (hm1 : 1 ≤ m) (hN : 3 * m + 2 ≤ N) (hs : s.choose 2 ≤ m)
    (hs1 : 1 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MetricSpace V)
      (H C : Finset (Sym2 V)), Fintype.card V = N ∧ (∀ x ∈ H, ¬ x.IsDiag) ∧
      #H + m = N.choose 2 ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧ IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → (s - η) * length C ≤ length T := by
  have hs2 : 2 * s ≤ N := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have h1 : (k + 1).choose 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  refine clique_lower (by omega) ?_ hs hs1 hs2 hη
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 5 := ⟨N - 5, by omega⟩
  have h1 : (k + 4 + 1).choose 2 * 2 = (k + 4 + 1) * (k + 4) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 4 + 1)).two_dvd
  have h2 : (k + 5) + m ≤ (k + 5).choose 2 := by
    show (k + 5) + m ≤ (k + 4 + 1).choose 2
    nlinarith
  exact h2

end TourSuperclass

#print axioms TourSuperclass.edges_upper
#print axioms TourSuperclass.edges_lower
