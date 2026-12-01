import TourSuperclass.OneEdge
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
Section 1 of `open/edge_addition/GOOD_START.md`: how many edges a graph needs to contain a tour within
a factor `c` of optimal for every metric.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

/-- An independent set of `s` vertices forces a ratio of `s`. -/
theorem indep_lower {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Sym2 V)} {S : Finset V}
    (hV : 3 ≤ Fintype.card V) (hS1 : S.Nonempty) (hS2 : Sᶜ.Nonempty)
    (hind : ∀ a ∈ S, ∀ b ∈ S, s(a, b) ∉ H) {η : ℝ} (hη : 0 < η) :
    ∃ (_ : MetricSpace V) (C : Finset (Sym2 V)), IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → ((#S : ℝ) - η) * length C ≤ length T := by
  set N := Fintype.card V with hN
  set r : ℝ := (#S : ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; exact_mod_cast card_pos.2 hS1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ε : ℝ := min 1 (2 * η / (r * N)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : r * (N * ε) ≤ 2 * η := by
    have : ε ≤ 2 * η / (r * N) := min_le_right _ _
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
    (show S.toList ≠ [] by simpa using hS1.ne_empty)
  obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil
    (show Sᶜ.toList ≠ [] by simpa using hS2.ne_empty)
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
  have hTlen : 2 * r ≤ length T := by
    have hedge : ∀ x ∈ T, (∑ a ∈ S, if a ∈ x then (1 : ℝ) else 0) ≤ len x := by
      intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := fun h => hT.loopless _ hx (Sym2.mk_isDiag_iff.2 h)
        have hsum : (∑ y ∈ S, if y ∈ s(a, b) then (1 : ℝ) else 0) =
            (if a ∈ S then 1 else 0) + if b ∈ S then 1 else 0 := by
          have : ∀ y, (if y ∈ s(a, b) then (1 : ℝ) else 0) =
              (if y = a then 1 else 0) + if y = b then 1 else 0 := fun y => by
            simp only [Sym2.mem_iff]
            by_cases h1 : y = a
            · subst h1; simp [hne]
            · simp [h1]
          simp only [this]
          rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        rw [hsum, len_mk, hd, sideDist, ite_eq_right hne]
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · exact absurd (hTH hx) (hind a ha b hb)
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb, hε0.le]
    have h1 := sum_le_sum hedge
    rw [sum_comm] at h1
    have h2 : ∑ a ∈ S, ∑ x ∈ T, (if a ∈ x then (1 : ℝ) else 0) = 2 * r := by
      rw [sum_congr rfl (g := fun _ => (2 : ℝ)) fun a _ => ?_, sum_const, nsmul_eq_mul]
      · rw [hr]; ring
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have := hT.deg_eq a
        unfold deg at this
        exact_mod_cast this
    rw [h2] at h1
    exact h1
  by_cases hrη : r - η ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg hrη hCpos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hClen (not_le.1 hrη).le
    have h2 : 0 ≤ η * (N * ε) := by positivity
    nlinarith

/-- **Edges needed.** If for every metric `H` contains a tour within a factor `c` of any tour, where
`2c + 2 ≤ N`, then `H` has at least `N (N - c) / (2c)` edges. -/
theorem guarantee_edges {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Sym2 V)} {c : ℕ}
    (hc : 1 ≤ c) (hV : 2 * c + 2 ≤ Fintype.card V)
    (hH : ∀ (_ : MetricSpace V) (C : Finset (Sym2 V)), IsTour C →
      ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ c * length C) :
    Fintype.card V * Fintype.card V ≤ 2 * c * #H + c * Fintype.card V := by
  classical
  -- no independent set of `c + 1` vertices
  have hfree : (missing H).CliqueFree (c + 1) := by
    intro S hS
    have hcard := hS.card_eq
    have hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a, b) ∉ H := fun a ha b hb hab => by
      have h1 : (missing H).Adj a b := hS.isClique ha hb hab
      rw [missing, SimpleGraph.fromEdgeSet_adj] at h1
      exact h1.1
    let H' := H.filter fun x => ¬ x.IsDiag
    obtain ⟨M, C, hC, hCpos, hlow⟩ := indep_lower (H := H') (S := S) (by omega)
      (card_pos.1 (by omega)) (card_pos.1 (by rw [card_compl]; omega))
      (fun a ha b hb h => by
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact hind a ha b hb (fun e => h2 (Sym2.mk_isDiag_iff.2 e)) h1) (η := 1 / 2) (by norm_num)
    obtain ⟨T, hT, hTH, hTl⟩ := hH M C hC
    have h1 := hlow T hT fun x hx => mem_filter.2 ⟨hTH hx, hT.loopless x hx⟩
    rw [hcard] at h1
    push_cast at h1
    nlinarith
  have h1 := hfree.card_edgeFinset_le
  have h2 := SimpleGraph.mul_turanNumber_le (n := Fintype.card V) (r := c)
  -- missing edges and edges
  have h3 : (Fintype.card V).choose 2 ≤ #(missing H).edgeFinset + #H := by
    have e : #({x : Sym2 V | ¬ x.IsDiag} : Finset (Sym2 V)) = (Fintype.card V).choose 2 := by
      rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag]
    rw [← e]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    have hx' := (mem_filter.1 hx).2
    by_cases hxH : x ∈ H
    · exact mem_union_right _ hxH
    · refine mem_union_left _ ?_
      rw [SimpleGraph.mem_edgeFinset, missing, SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨hxH, hx'⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  have h4 := choose_two_mul k
  rw [hk] at h1 h2 h3 ⊢
  simp only [Nat.add_sub_cancel] at h2
  have h5 : 2 * (b + 1) * ((k + 1).choose 2) ≤ b * (k + 1) ^ 2 + 2 * (b + 1) * #H := by
    have h6 := Nat.mul_le_mul_left (2 * (b + 1)) (h3.trans (Nat.add_le_add_right h1 _))
    rw [Nat.mul_add (2 * (b + 1))] at h6
    exact h6.trans (Nat.add_le_add_right h2 _)
  nlinarith

/-! ### Cliques joined through hubs -/

namespace Winding

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ}

/-- Visiting, after each hub, its block in circular order costs at most one lap per hub. -/
lemma hubs_cost (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    ∀ (it : List (V × List V)) (q : V × List V) (y : V),
      (∀ p ∈ q :: it, Srt d p.1 p.2 ∧ p.1 ∉ p.2) →
      cost d (arcs q.1 (q.2 ++ flat it) y) ≤
        cost d (arcs q.1 (it.map Prod.fst) y) + (it.length + 1) * N := by
  have one : ∀ (q : V × List V) (y : V), Srt d q.1 q.2 → q.1 ∉ q.2 →
      cost d (arcs q.1 q.2 y) ≤ d q.1 y + N := by
    intro q y h1 h2
    have h0 := hc.self q.1
    have := lap_to hc hpos (u := q.1) (b := y) q.2 q.1 (List.pairwise_cons.2 ⟨fun a ha => by
      have := hpos q.1 a (by rintro rfl; exact h2 ha); omega, h1⟩)
    omega
  intro it
  induction it with
  | nil =>
    intro q y h
    obtain ⟨h1, h2⟩ := h q (by simp)
    have := one q y h1 h2
    simpa [arcs] using this
  | cons r it ih =>
    intro q y h
    obtain ⟨h1, h2⟩ := h q (by simp)
    have h3 := ih r y fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h4 := one q r.1 h1 h2
    simp only [flat_cons, List.cons_append, arcs_append, cost_append, List.map_cons, arcs, cost_cons,
      List.length_cons]
    have e : (it.length + 1 + 1) * N = (it.length + 1) * N + N := by ring
    rw [e]
    omega

/-- Every step of the hub tour meets a hub or stays in a block. -/
lemma hubs_steps {hub : V → Prop} {α : Type*} {col : V → α} :
    ∀ (it : List (V × List V)) (q : V × List V) (y : V), hub y →
      (∀ p ∈ q :: it, hub p.1 ∧ ∀ a ∈ p.2, ∀ b ∈ p.2, col a = col b) →
      ∀ e ∈ arcs q.1 (q.2 ++ flat it) y, hub e.1 ∨ hub e.2 ∨ col e.1 = col e.2 := by
  have one : ∀ (l : List V) (x y : V), hub y → (hub x ∨ ∀ a ∈ l, col x = col a) →
      (∀ a ∈ l, ∀ b ∈ l, col a = col b) →
      ∀ e ∈ arcs x l y, hub e.1 ∨ hub e.2 ∨ col e.1 = col e.2 := by
    intro l
    induction l with
    | nil =>
      intro x y hy _ _ e he
      simp only [arcs, List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl hy)
    | cons z l ih =>
      intro x y hy hx hl e he
      simp only [arcs, List.mem_cons] at he
      rcases he with rfl | he
      · rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (h z (by simp)))
      · exact ih z y hy (Or.inr fun a ha => hl z (by simp) a (by simp [ha]))
          (fun a ha b hb => hl a (by simp [ha]) b (by simp [hb])) e he
  intro it
  induction it with
  | nil =>
    intro q y hy h e he
    obtain ⟨h1, h2⟩ := h q (by simp)
    exact one q.2 q.1 y hy (Or.inl h1) h2 e (by simpa using he)
  | cons r it ih =>
    intro q y hy h e he
    obtain ⟨h1, h2⟩ := h q (by simp)
    simp only [flat_cons, List.cons_append, arcs_append, List.mem_append] at he
    rcases he with he | he
    · exact one q.2 q.1 r.1 (h r (by simp)).1 (Or.inl h1) h2 e he
    · exact ih r y hy (fun p hp => h p (List.mem_cons_of_mem _ hp)) e he

end Winding

/-- **Upper bound.** If `c` hubs are joined to everything and the other vertices are split into `c`
cliques (by `col`), then for every metric `H` contains a tour within a factor `c + 1` of any tour. -/
theorem hubs_upper {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    {H C : Finset (Sym2 V)} {c : ℕ} (hc1 : 1 ≤ c) (hubs : Finset V) (hh : #hubs = c) (col : V → Fin c)
    (hH : ∀ a b, a ≠ b → (a ∈ hubs ∨ b ∈ hubs ∨ col a = col b) → s(a, b) ∈ H) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ (c + 1 : ℕ) * length C := by
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hcirc := circ_fwd f
  have hpos : ∀ x y, x ≠ y → 0 < fwd f x y := fun x y hxy => by
    refine Nat.pos_of_ne_zero fun h0 => hxy ?_
    have := (ZMod.val_eq_zero _).1 h0
    exact (f.symm.injective (sub_eq_zero.1 this)).symm
  -- the hubs in circular order
  obtain ⟨u, hu⟩ := card_pos.1 (show 0 < #hubs by omega)
  obtain ⟨L, hL, hLm⟩ := exists_sorted hcirc hpos u (hubs.erase u)
  have huL : u ∉ L := fun h => (mem_erase.1 ((hLm u).1 h)).1 rfl
  have hULn : (u :: L).Nodup := List.nodup_cons.2 ⟨huL, hL.nodup⟩
  have hULm : ∀ x, x ∈ u :: L ↔ x ∈ hubs := fun x => by
    rw [List.mem_cons, hLm, mem_erase]
    constructor
    · rintro (rfl | h)
      · exact hu
      · exact h.2
    · intro h
      by_cases hx : x = u
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩
  have hULl : (u :: L).length = c := by
    rw [← List.toFinset_card_of_nodup hULn, ← hh]
    congr 1
    ext x; rw [List.mem_toFinset, hULm]
  -- the blocks
  let h : Fin c → V := fun i => (u :: L)[i.1]'(by rw [hULl]; exact i.2)
  have hhub : ∀ i, h i ∈ hubs := fun i => (hULm _).1 (List.getElem_mem _)
  have hK : ∀ i : Fin c, ∃ K : List V, Srt (fwd f) (h i) K ∧
      ∀ x, x ∈ K ↔ x ∈ ({x | x ∉ hubs ∧ col x = i} : Finset V) := fun i =>
    exists_sorted hcirc hpos (h i) _
  choose K hK1 hK2 using hK
  have hKm : ∀ i x, x ∈ K i ↔ x ∉ hubs ∧ col x = i := fun i x => by rw [hK2]; simp
  let it : List (V × List V) := (List.finRange c).map fun i => (h i, K i)
  have hfst : it.map Prod.fst = u :: L := by
    apply List.ext_getElem
    · simp [it, hULl]
    · intro i h1 h2
      simp [it, h]
  have hitp : ∀ p ∈ it, p.1 ∈ hubs ∧ Srt (fwd f) p.1 p.2 ∧ p.1 ∉ p.2 ∧
      (∀ a ∈ p.2, ∀ b ∈ p.2, col a = col b) := fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact ⟨hhub i, hK1 i, fun hx => ((hKm i _).1 hx).1 (hhub i),
      fun a ha b hb => ((hKm i a).1 ha).2.trans ((hKm i b).1 hb).2.symm⟩
  have hmem : ∀ x, x ∈ flat it := fun x => by
    rw [mem_flat]
    by_cases hx : x ∈ hubs
    · have : x ∈ it.map Prod.fst := by rw [hfst, hULm]; exact hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
      exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨(h (col x), K (col x)), List.mem_map.2 ⟨col x, List.mem_finRange _, rfl⟩,
        Or.inr ((hKm _ x).2 ⟨hx, rfl⟩)⟩
  have hnd : (flat it).Nodup := by
    rw [(flat_perm it).nodup_iff, hfst, List.nodup_append]
    refine ⟨hULn, ?_, fun x hx y hy e => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun p hp => (hitp p hp).2.1.nodup, ?_⟩
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} hij => ?_) (List.nodup_finRange c)
      intro x hx hx'
      exact hij (((hKm i x).1 hx).2.symm.trans ((hKm j x).1 hx').2)
    · subst e
      obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
      exact ((hKm i x).1 hxp).1 ((hULm x).1 hx)
  obtain ⟨q, it', hit⟩ : ∃ q it', it = q :: it' := by
    cases hi : it with
    | nil => rw [hi] at hfst; simp at hfst
    | cons q it' => exact ⟨q, it', rfl⟩
  have hq : q.1 = u ∧ it'.map Prod.fst = L := by
    rw [hit, List.map_cons, List.cons.injEq] at hfst; exact hfst
  have hl : it'.length + 1 = c := by
    have := congrArg List.length hit
    simpa [it] using this.symm
  have hcyc : carcs (flat it) = arcs q.1 (q.2 ++ flat it') q.1 := by rw [hit]; rfl
  have hlen := length_tour hn f
  have hgood : Good (fun a b => s(a, b) ∈ H) (fwd f) n univ c (flat it) := by
    refine ⟨hnd, by ext x; simp [hmem x], fun e he => ?_, ?_⟩
    · have hne : e.1 ≠ e.2 := by
        have hfl : (flat it).length = n := by
          rw [← List.toFinset_card_of_nodup hnd, ← hcard, ← card_univ]
          congr 1; ext x; simp [hmem x]
        obtain ⟨rest, hrot⟩ := arc_rot (u := e.1) (u' := e.2) (by omega) he
        have := hrot.perm.nodup_iff.1 hnd
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact this.1.1
      rw [hcyc] at he
      refine hH _ _ hne (hubs_steps (hub := (· ∈ hubs)) (col := col) it' q q.1
        (hitp q (by rw [hit]; simp)).1 (fun p hp => ?_) e he)
      have := hitp p (by rw [hit]; exact hp)
      exact ⟨this.1, this.2.2.2⟩
    · rw [hcyc]
      have h1 := hubs_cost hcirc hpos it' q q.1 fun p hp => by
        have := hitp p (by rw [hit]; exact hp)
        exact ⟨this.2.1, this.2.2.1⟩
      rw [hq.1, hq.2, hl] at h1
      have h0 := hcirc.self u
      have h2 := lap_to hcirc hpos (u := u) (b := u) L u (List.pairwise_cons.2 ⟨fun a ha => by
        have := hpos u a (by rintro rfl; exact huL ha); omega, hL⟩)
      rw [hq.1]
      have e : (c + 1) * n = c * n + n := by ring
      rw [e]
      omega
  rw [hlen]
  exact tour_of_good hn f hgood

/-- **Lower bound.** If no edge of `H` joins two cliques, each with a vertex that is not a hub, the
factor is at least `c`. -/
theorem hubs_lower {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Sym2 V)} {c : ℕ}
    (hV : 3 ≤ Fintype.card V) (hc1 : 1 ≤ c) (hubs : Finset V) (hh : hubs.Nonempty) (col : V → Fin c)
    (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hH : ∀ a b, s(a, b) ∈ H → a ∈ hubs ∨ b ∈ hubs ∨ col a = col b)
    (hcol : ∀ i, ∃ x, x ∉ hubs ∧ col x = i) {η : ℝ} (hη : 0 < η) :
    ∃ (_ : MetricSpace V) (C : Finset (Sym2 V)), IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → ((c : ℝ) - η) * length C ≤ length T := by
  choose g hg1 hg2 using hcol
  have hinj : Function.Injective g := fun i j h => by rw [← hg2 i, ← hg2 j, h]
  have hS : #(univ.image g) = c := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  obtain ⟨u, hu⟩ := hh
  have := indep_lower (H := H) (S := univ.image g) hV (card_pos.1 (by omega)) ⟨u, by
      rw [mem_compl, mem_image]
      rintro ⟨i, _, h⟩
      exact hg1 i (h ▸ hu)⟩ (fun a ha b hb hab => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    rcases hH _ _ hab with h | h | h
    · exact hg1 i h
    · exact hg1 j h
    · rw [hg2, hg2] at h
      exact hl _ hab (Sym2.mk_isDiag_iff.2 (by rw [h]))) hη
  rwa [hS] at this

end TourSuperclass

#print axioms TourSuperclass.indep_lower
#print axioms TourSuperclass.guarantee_edges
#print axioms TourSuperclass.hubs_upper
#print axioms TourSuperclass.hubs_lower
