import TourSuperclass.Forest

/-!
Theorem 3 of `open/tour_blocking/TOUR_BLOCKING.md`: if the missing edges of a graph `H` on at least six
vertices form a forest and `H` contains a tour, then the worst metric ratio of the best tour in `H`
to the best tour is at most 2, unless the forest is a double star; and then it is at least 3.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

/-- The graph of missing edges. -/
def missing {V : Type*} [DecidableEq V] (H : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∉ H}

/-- The missing edges contain a double star: adjacent hubs `u`, `w`, each with at least three missing
edges, and every other vertex is missing an edge to `u` or `w`. If the missing edges form a forest,
they are then exactly a spanning tree with two non-leaves, each adjacent to at least two leaves. -/
def DoubleStar {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Sym2 V)) : Prop :=
  ∃ u w : V, u ≠ w ∧ s(u, w) ∉ H ∧ deg H u + 4 ≤ Fintype.card V ∧ deg H w + 4 ≤ Fintype.card V ∧
    ∀ x, x ≠ u → x ≠ w → s(u, x) ∉ H ∨ s(w, x) ∉ H

/-- An acyclic graph of missing edges, in terms of counting. -/
lemma fo_of_acyclic {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Sym2 V)}
    (hA : (missing H).IsAcyclic) : Fo (fun a b => s(a, b) ∈ H) univ := by
  classical
  intro T _ hT
  let G := (missing H).induce (T : Set V)
  have : Nonempty (T : Set V) := hT.to_subtype
  have h1 := (hA.induce (T : Set V)).ncard_edgeSet_add_one_le_card
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h4 : Nat.card (T : Set V) = #T := by simp
  have h5 : ∀ x : (T : Set V), G.degree x = #(nb (fun a b => s(a, b) ∈ H) T x.1) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun y hy => ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hy
      have hy' : (missing H).Adj x.1 y.1 := hy
      rw [missing, SimpleGraph.fromEdgeSet_adj] at hy'
      exact mem_nb.2 ⟨y.2, hy'.2.symm, hy'.1⟩
    · obtain ⟨y1, y2, y3⟩ := mem_nb.1 hy
      refine ⟨⟨y, y1⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      show (missing H).Adj x.1 y
      rw [missing, SimpleGraph.fromEdgeSet_adj]
      exact ⟨y3, y2.symm⟩
  have h6 : mis (fun a b => s(a, b) ∈ H) T = ∑ x : (T : Set V), G.degree x := by
    unfold mis
    rw [← sum_coe_sort T]
    exact sum_congr rfl fun x _ => (h5 x).symm
  rw [h3, h4] at h1
  omega

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] {n : ℕ} [NeZero n]

/-- The exceptional tour of a spider. -/
lemma spid_tour (hn : 3 ≤ n) (f : ZMod n ≃ V) {H : Finset (Sym2 V)} {u : V}
    (h : Spid (fun a b => s(a, b) ∈ H) (fwd f) n univ u) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ 2 * total f := by
  obtain ⟨x, m, v, z, z', mid, ⟨htn, htV, htc⟩, heq⟩ := h
  set t := u :: x :: z :: (mid ++ [z', m, v]) with ht
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hmem : ∀ x, x ∈ t := fun x => List.mem_toFinset.1 (htV ▸ mem_univ x)
  have hlen : t.length = n := by
    rw [← List.toFinset_card_of_nodup htn, htV, card_univ, hcard]
  refine ⟨edgeSet (carcs t), tour_of_list htn hmem (by omega), ?_, ?_⟩
  · intro x hx
    simp only [edgeSet, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact htc p hp
  refine (length_edgeSet _).trans ?_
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
  have hrev : cost (fun x y : V => dist x y) (arcs z' mid.reverse z) =
      cost (fun x y : V => dist x y) (arcs z mid z') := by
    rw [arcs_reverse, cost_perm _ (List.reverse_perm _)]
    simp only [cost, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => dist_comm _ _
  have hcost : cost (fun x y : V => dist x y) (carcs t) = dist u x + (dist x z +
      (cost (fun x y : V => dist x y) (arcs z mid z') + (dist z' m + (dist m v + dist v u)))) := by
    have e : t = u :: x :: z :: (mid ++ z' :: [m, v]) := by simp [ht]
    rw [e]
    simp only [carcs, arcs, arcs_append, cost_cons, cost_append, cost_nil, add_zero]
  have p1 := path mid.reverse z' z
  rw [hrev] at p1
  have p2 := hG v u
  have p3 := hG u x
  have p4 := hG z x
  have p5 := hG m z'
  have p6 := hG m v
  have p7 := hG x m
  rw [dist_comm z x] at p4
  rw [dist_comm m z'] at p5
  have heq' : (fwd f v u : ℝ) + fwd f u x + fwd f z x +
      (cost (fwd f) (arcs z' mid.reverse z) : ℕ) + fwd f m z' + fwd f m v + 2 * fwd f x m =
      2 * n := by exact_mod_cast heq
  have hxm := dist_nonneg (x := x) (y := m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : total f * ((fwd f v u : ℝ) + fwd f u x + fwd f z x +
      (cost (fwd f) (arcs z' mid.reverse z) : ℕ) + fwd f m z' + fwd f m v + 2 * fwd f x m) =
      total f * (2 * n) := by rw [heq']
  have h5 : n * cost (fun x y : V => dist x y) (carcs t) ≤ n * (2 * total f) := by
    rw [hcost]
    nlinarith [mul_nonneg hn0.le hxm]
  exact le_of_mul_le_mul_left h5 hn0

/-- **Upper bound.** If the missing edges of `H` form a forest that is not a double star, and `H`
contains a tour, then it contains a tour of length at most twice any tour. -/
theorem forest_upper {H C : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hA : (missing H).IsAcyclic) (hT : ∃ T, IsTour T ∧ T ⊆ H) (hN : 6 ≤ Fintype.card V)
    (hD : ¬ DoubleStar H) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ 2 * length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hF := fo_of_acyclic hA
  have hnb := card_nb hl
  have hs : ∀ x y : V, s(x, y) ∈ H → s(y, x) ∈ H := fun x y h => by rwa [Sym2.eq_swap]
  have hi : ∀ x : V, ¬ s(x, x) ∈ H := fun x h => hl _ h (Sym2.mk_isDiag_iff.2 rfl)
  have hpos : ∀ x y, x ≠ y → 0 < fwd f x y := fun x y hxy => by
    refine Nat.pos_of_ne_zero fun h0 => hxy ?_
    have := (ZMod.val_eq_zero _).1 h0
    exact (f.symm.injective (sub_eq_zero.1 this)).symm
  obtain ⟨T, hT, hTH⟩ := hT
  have hdeg : ∀ v, 2 ≤ deg H v := fun v => by
    rw [← hT.deg_eq v]
    exact card_le_card (filter_subset_filter _ hTH)
  have hlen := length_tour hn f
  have two : Two (fun a b => s(a, b) ∈ H) (fwd f) n univ →
      ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ 2 * total f := by
    rintro ⟨t, ⟨t1, t2, t3⟩, t4⟩
    have := tour_of_good hn f (H := H) (a := 1) ⟨t1, t2, t3, t4⟩
    simpa using this
  rw [hlen]
  rcases forest (circ_fwd f) hpos (by omega) (H := fun a b => s(a, b) ∈ H) hs hi _ univ rfl
    (by rw [card_univ]; omega) hF (fun x _ => by
      have := hnb x; have := hdeg x; rw [card_univ]; omega) with h | h | ⟨_, u, hu, hgu⟩
  · exact two h
  · exfalso
    obtain ⟨u, _, w, _, huw, hn, hu3, hw3, hcov⟩ := h
    have := hnb u
    have := hnb w
    exact hD ⟨u, w, huw, hn, by omega, by omega, fun x h1 h2 => hcov x (mem_univ x) h1 h2⟩
  · rcases case1 (circ_fwd f) hpos hs hF (by rw [card_univ]; omega) hu hgu with h | h | h
    · exact two h
    · exfalso
      obtain ⟨x, v, z, hx, hv, hz, hxv, hxu, hvu, hzx, hzv, hzu, h1, h2, h6, hall⟩ := h
      have hsub : ({x, v, u} : Finset V) ⊆ nb (fun a b => s(a, b) ∈ H) univ z := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mem_nb.2 ⟨hx, hzx.symm, fun h => h1 (hs _ _ h)⟩
        · exact mem_nb.2 ⟨hv, hzv.symm, fun h => h2 (hs _ _ h)⟩
        · exact mem_nb.2 ⟨hu, hzu.symm, fun h => h6 (hs _ _ h)⟩
      have h7 := card_le_card hsub
      have h8 : #({x, v, u} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hxv, hxu]), card_pair hvu]
      have h9 := hnb z
      have h10 := hnb u
      rw [card_univ] at hgu
      refine hD ⟨u, z, hzu.symm, h6, by omega, by omega, fun y hyu hyz => ?_⟩
      by_cases hyx : y = x
      · exact Or.inr fun h => h1 (hs _ _ (hyx ▸ h))
      by_cases hyv : y = v
      · exact Or.inr fun h => h2 (hs _ _ (hyv ▸ h))
      · exact Or.inl (hall y (mem_univ y) hyu hyx hyv)
    · exact spid_tour hn f h

end Upper

section Lower

/-- Two clusters `S` and its complement: distance `1` across, `ε` inside. -/
noncomputable def sideDist {V : Type*} [DecidableEq V] (S : Finset V) (ε : ℝ) (a b : V) : ℝ :=
  if a = b then 0 else if (a ∈ S ↔ b ∈ S) then ε else 1

/-- The two-cluster metric space. -/
@[instance_reducible] noncomputable def sideMetric {V : Type*} [DecidableEq V] (S : Finset V)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : MetricSpace V where
  dist := sideDist S ε
  dist_self a := by simp [sideDist]
  dist_comm a b := by simp only [sideDist, eq_comm, iff_comm]
  dist_triangle a b c := by
    simp only [sideDist]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hbc : b = c
      · subst hbc; simp
      · rw [ite_eq_right hab, ite_eq_right hbc]
        by_cases hac : a = c
        · rw [ite_eq_left hac]; split_ifs <;> linarith
        · rw [ite_eq_right hac]
          by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> by_cases h3 : c ∈ S <;>
            simp [h1, h2, h3] <;> linarith
  eq_of_dist_eq_zero {a b} h := by
    by_contra hab
    simp only [sideDist, hab, ite_false] at h
    split_ifs at h <;> linarith

/-- **Lower bound.** If the missing edges contain a double star, the ratio is at least 3. -/
theorem forest_lower {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Sym2 V)}
    (hl : ∀ x ∈ H, ¬ x.IsDiag) (hD : DoubleStar H) {η : ℝ} (hη : 0 < η) :
    ∃ (_ : MetricSpace V) (C : Finset (Sym2 V)), IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → (3 - η) * length C ≤ length T := by
  obtain ⟨u, w, huw, hn, hu, hw, hcov⟩ := hD
  let S : Finset V := {x | x = u ∨ (x ≠ w ∧ s(u, x) ∉ H)}
  have hS : ∀ x, x ∈ S ↔ x = u ∨ (x ≠ w ∧ s(u, x) ∉ H) := fun x => by simp [S]
  have huS : u ∈ S := (hS u).2 (Or.inl rfl)
  have hwS : w ∉ S := fun h => by
    rcases (hS w).1 h with h | h
    · exact huw h.symm
    · exact h.1 rfl
  set N := Fintype.card V with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ε : ℝ := min 1 (2 * η / (3 * N)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : 3 * (N * ε) ≤ 2 * η := by
    have : ε ≤ 2 * η / (3 * N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let M := sideMetric S ε hε0 hε1
  have hd : ∀ a b : V, dist a b = sideDist S ε a b := fun _ _ => rfl
  -- the tour that visits `S` first
  have side : ∀ (p : Prop) (l : List V) (x y : V), (∀ a ∈ x :: l, (a ∈ S ↔ p)) →
      cost (fun x y : V => dist x y) (arcs x l y) ≤ (l.length + 1) * ε + 1 := by
    intro p l
    induction l with
    | nil =>
      intro x y _
      simp only [arcs, cost_cons, cost_nil, hd, sideDist, List.length_nil]
      split_ifs <;> push_cast <;> linarith
    | cons z l ih =>
      intro x y h
      have h1 := ih z y fun a ha => h a (List.mem_cons_of_mem _ ha)
      have h2 : dist x z ≤ ε := by
        have := (h x (by simp)).trans (h z (by simp)).symm
        rw [hd, sideDist]
        split_ifs
        · exact hε0.le
        · exact le_rfl
      simp only [arcs, cost_cons, List.length_cons]
      push_cast
      linarith
  obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil
    (show S.toList ≠ [] by simpa using ne_empty_of_mem huS)
  obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil
    (show Sᶜ.toList ≠ [] by simpa using ne_empty_of_mem (mem_compl.2 hwS))
  have hmA : ∀ x, x ∈ a :: A ↔ x ∈ S := fun x => by rw [← hA, mem_toList]
  have hmB : ∀ x, x ∈ b :: B ↔ x ∉ S := fun x => by rw [← hB, mem_toList, mem_compl]
  have htn : ((a :: A) ++ (b :: B)).Nodup := by
    rw [← hA, ← hB, List.nodup_append]
    refine ⟨nodup_toList _, nodup_toList _, fun x hx y hy e => ?_⟩
    subst e
    exact (mem_compl.1 (mem_toList.1 hy)) (mem_toList.1 hx)
  have hmem : ∀ x, x ∈ (a :: A) ++ (b :: B) := fun x => by
    by_cases hx : x ∈ S
    · exact List.mem_append_left _ ((hmA x).2 hx)
    · exact List.mem_append_right _ ((hmB x).2 hx)
  have htl : ((a :: A) ++ (b :: B)).length = N := by
    rw [← List.toFinset_card_of_nodup htn, hN, ← card_univ]
    congr 1
    ext x
    simp only [List.mem_toFinset, hmem, mem_univ]
  have hC : IsTour (edgeSet (carcs ((a :: A) ++ (b :: B)))) :=
    tour_of_list htn hmem (by omega)
  have hClen : length (edgeSet (carcs ((a :: A) ++ (b :: B)))) ≤ 2 + N * ε := by
    refine (length_edgeSet _).trans ?_
    have s1 := side True A a b fun x hx => by simp [(hmA x).1 hx]
    have s2 := side False B b a fun x hx => by simp [(hmB x).1 hx]
    have hl' : (N : ℝ) = A.length + 1 + (B.length + 1) := by
      rw [← htl]; simp only [List.length_append, List.length_cons]; push_cast; ring
    simp only [List.cons_append, carcs, arcs_append, cost_append]
    rw [hl']
    linarith
  have hCpos : 0 < length (edgeSet (carcs ((a :: A) ++ (b :: B)))) := by
    have hne : (edgeSet (carcs ((a :: A) ++ (b :: B)))).Nonempty :=
      card_pos.1 (by rw [hC.card]; omega)
    refine sum_pos (fun x hx => ?_) hne
    have hdiag := hC.loopless x hx
    clear hx
    induction x using Sym2.ind with
    | _ a b =>
      rw [len_mk]
      exact dist_pos.2 fun h => hdiag (Sym2.mk_isDiag_iff.2 h)
  refine ⟨M, _, hC, hCpos, fun T hT hTH => ?_⟩
  -- every tour in `H` crosses at least six times
  have hTlen : (6 : ℝ) ≤ length T := by
    obtain ⟨n, _, f, hn3, rfl⟩ := hT
    rw [length_tour hn3]
    let g : V → ℝ := fun x => if x = u ∨ (x ∉ S ∧ x ≠ w) then 1 else 0
    let h : V → ℝ := fun x => (if x = u then 1 else 0) + if x = w then 1 else 0
    have hstep : ∀ a b : V, s(a, b) ∈ H → dist (g a) (g b) + (h a + h b) ≤ dist a b := by
      intro a b hab
      have hne : a ≠ b := fun e => hl _ hab (Sym2.mk_isDiag_iff.2 e)
      have hab' : s(b, a) ∈ H := by rwa [Sym2.eq_swap]
      have fu : ∀ x, s(u, x) ∈ H → x ∉ S ∧ x ≠ w ∧ x ≠ u := fun x hx => by
        have h1 : x ≠ w := fun e => hn (e ▸ hx)
        have h2 : x ≠ u := fun e => hl _ hx (Sym2.mk_isDiag_iff.2 e.symm)
        refine ⟨fun hxS => ?_, h1, h2⟩
        rcases (hS x).1 hxS with h | h
        · exact h2 h
        · exact h.2 hx
      have fw : ∀ x, s(w, x) ∈ H → x ∈ S ∧ x ≠ w ∧ x ≠ u := fun x hx => by
        have h1 : x ≠ w := fun e => hl _ hx (Sym2.mk_isDiag_iff.2 e.symm)
        have h2 : x ≠ u := fun e => hn (by rw [Sym2.eq_swap]; exact e ▸ hx)
        refine ⟨(hS x).2 (Or.inr ⟨h1, ?_⟩), h1, h2⟩
        rcases hcov x h2 h1 with h | h
        · exact h
        · exact absurd hx h
      rw [hd, sideDist, ite_eq_right hne, Real.dist_eq]
      by_cases hau : a = u
      · subst hau
        obtain ⟨b1, b2, b3⟩ := fu b hab
        simp [g, h, b1, b2, b3, huS, huw]
      by_cases hbu : b = u
      · subst hbu
        obtain ⟨a1, a2, a3⟩ := fu a hab'
        simp [g, h, a1, a2, a3, huS, huw]
      by_cases haw : a = w
      · subst haw
        obtain ⟨b1, b2, b3⟩ := fw b hab
        simp [g, h, b1, b2, b3, hwS, huw.symm]
      by_cases hbw : b = w
      · subst hbw
        obtain ⟨a1, a2, a3⟩ := fw a hab'
        simp [g, h, a1, a2, a3, hwS, huw.symm]
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
        simp [g, h, hau, hbu, haw, hbw, haS, hbS, hε0.le]
    have hH : ∀ i : ZMod n, s(f i, f (i + 1)) ∈ H := fun i =>
      hTH (mem_image_of_mem _ (mem_univ i))
    have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (ZMod n))) => hstep _ _ (hH i)
    have h2 := cyclic_variation (fun i => g (f i)) (f.symm u) (f.symm w)
    simp only [Equiv.apply_symm_apply] at h2
    have hgu : g u = 1 := by simp [g]
    have hgw : g w = 0 := by simp [g, huw.symm]
    rw [hgu, hgw] at h2
    have h3 : ∑ i, h (f i) = 2 := by
      rw [Equiv.sum_comp f h]
      simp only [h]
      rw [sum_add_distrib, sum_ite_eq' univ u, sum_ite_eq' univ w]
      simp; norm_num
    have h4 : ∑ i, h (f (i + 1)) = 2 := by
      exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => h (f i))).trans h3
    rw [sum_add_distrib, sum_add_distrib, h3, h4] at h1
    unfold total
    linarith
  by_cases h3η : (3 : ℝ) - η ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg h3η hCpos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hClen (not_le.1 h3η).le
    have h2 : 0 ≤ η * (N * ε) := by positivity
    nlinarith

end Lower

end TourSuperclass

#print axioms TourSuperclass.forest_upper
#print axioms TourSuperclass.forest_lower
