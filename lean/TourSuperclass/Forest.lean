import TourSuperclass.SevenVertices

/-!
The proposition behind Theorem 3 (forests) of `open/tour_blocking/TOUR_BLOCKING.md`: if the missing
edges form a forest, there is a tour that goes round at most twice, apart from two exceptions.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]
  {S : Finset V}

/-! ### Counting -/

/-- Removing a set with no missing edges inside. -/
lemma mis_indep (hs : ∀ x y, H x y → H y x) {S : Finset V} (I : Finset V) (hI : I ⊆ S)
    (h : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → H x y) :
    mis H (S \ I) + 2 * ∑ x ∈ I, #(nb H S x) = mis H S := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have h1 := ih (fun x hx => hI (mem_insert_of_mem hx))
      fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have haS : a ∈ S \ I := mem_sdiff.2 ⟨hI (mem_insert_self a I), ha⟩
    have h2 := mis_erase hs haS
    have e : S \ insert a I = (S \ I).erase a := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have e2 : nb H (S \ I) a = nb H S a := by
      ext z
      simp only [mem_nb, mem_sdiff]
      constructor
      · rintro ⟨⟨z1, _⟩, z2, z3⟩; exact ⟨z1, z2, z3⟩
      · rintro ⟨z1, z2, z3⟩
        exact ⟨⟨z1, fun hz => z3 (h a (mem_insert_self a I) z (mem_insert_of_mem hz)
          (Ne.symm z2))⟩, z2, z3⟩
    rw [e, sum_insert ha]
    rw [e2] at h2
    omega

/-- Two vertices of a forest. -/
lemma Fo.pair (hF : Fo H S) (hs : ∀ x y, H x y → H y x) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (huw : u ≠ w) : #(nb H S u) + #(nb H S w) ≤ #S ∧
      (#(nb H S u) + #(nb H S w) = #S → ¬ H u w ∧
        (∀ x ∈ S, x ≠ u → x ≠ w → ¬ H u x ∨ ¬ H w x) ∧ mis H ((S.erase u).erase w) = 0) := by
  have hw' : w ∈ S.erase u := mem_erase.2 ⟨huw.symm, hw⟩
  have e1 := mis_erase hs hu
  have e2 := mis_erase hs hw'
  have e3 := nb_erase (H := H) S w u
  have e4 := hF S subset_rfl ⟨u, hu⟩
  refine ⟨by omega, fun heq => ?_⟩
  have hn : ¬ H u w := by
    intro h
    have : nb H (S.erase u) w = nb H S w := by
      ext z
      simp only [mem_nb, mem_erase]
      constructor
      · rintro ⟨⟨_, z1⟩, z2, z3⟩; exact ⟨z1, z2, z3⟩
      · rintro ⟨z1, z2, z3⟩; exact ⟨⟨fun e => z3 (e ▸ hs _ _ h), z1⟩, z2, z3⟩
    rw [this] at e2
    omega
  refine ⟨hn, ?_, by omega⟩
  have hdis : Disjoint (nb H S u) (nb H S w) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
    obtain ⟨_, x4, x5⟩ := mem_nb.1 hx'
    exact x5 (hF.tri hs hu hw x1 huw x2.symm x4.symm hn x3)
  have hun : nb H S u ∪ nb H S w = S := by
    refine eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    rw [card_union_of_disjoint hdis]; omega
  intro x hx _ _
  rw [← hun] at hx
  rcases mem_union.1 hx with h | h
  · exact Or.inl (mem_nb.1 h).2.2
  · exact Or.inr (mem_nb.1 h).2.2

/-- The structure of a double star. -/
lemma DSt.struct (hF : Fo H S) (hs : ∀ x y, H x y → H y x) (h : DSt H S) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ¬ H u w ∧ 3 ≤ #(nb H S u) ∧ 3 ≤ #(nb H S w) ∧
      #(nb H S u) + #(nb H S w) = #S ∧
      (∀ x ∈ S, x ≠ u → x ≠ w → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → H x y) ∧
      ∀ x ∈ S, x ≠ u → x ≠ w → #(nb H S x) ≤ 1 := by
  obtain ⟨u, hu, w, hw, huw, hn, hu3, hw3, hcov⟩ := h
  obtain ⟨p1, p2⟩ := hF.pair hs hu hw huw
  have heq : #(nb H S u) + #(nb H S w) = #S :=
    le_antisymm p1 (dst_of_cover hu hw huw hn hs hcov)
  have hm := (p2 heq).2.2
  have hex : ∀ x ∈ S, x ≠ u → x ≠ w → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x) := by
    intro x hx h1 h2
    rcases hcov x hx h1 h2 with h | h
    · exact Or.inl ⟨h, hF.tri hs hu hw hx huw h1.symm h2.symm hn h⟩
    · exact Or.inr ⟨hF.tri hs hw hu hx huw.symm h2.symm h1.symm (fun h' => hn (hs _ _ h')) h, h⟩
  have hord : ∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → H x y := by
    intro x hx y hy h1 h2 h3 h4 h5
    by_contra hxy
    have hx' : x ∈ (S.erase u).erase w := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩
    have hy' : y ∈ (S.erase u).erase w := mem_erase.2 ⟨h4, mem_erase.2 ⟨h3, hy⟩⟩
    have : #(nb H ((S.erase u).erase w) x) = 0 := (sum_eq_zero_iff.1 hm) x hx'
    rw [card_eq_zero] at this
    have h6 : y ∈ nb H ((S.erase u).erase w) x := mem_nb.2 ⟨hy', h5.symm, hxy⟩
    rw [this] at h6
    exact absurd h6 (notMem_empty _)
  refine ⟨u, hu, w, hw, huw, hn, hu3, hw3, heq, hex, hord, fun x hx h1 h2 => ?_⟩
  refine card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2, a3⟩ := mem_nb.1 ha
  obtain ⟨b1, b2, b3⟩ := mem_nb.1 hb
  have key : ∀ a ∈ S, a ≠ x → ¬ H x a → a = u ∨ a = w := fun a ha hax hh => by
    by_contra hno
    push Not at hno
    exact hh (hord x hx a ha h1 h2 hno.1 hno.2 hax.symm)
  rcases key a a1 a2 a3 with rfl | rfl <;> rcases key b b1 b2 b3 with rfl | rfl
  · rfl
  · rcases hex x hx h1 h2 with h | h
    · exact absurd (hs _ _ h.2) b3
    · exact absurd (hs _ _ h.1) a3
  · rcases hex x hx h1 h2 with h | h
    · exact absurd (hs _ _ h.2) a3
    · exact absurd (hs _ _ h.1) b3
  · rfl

/-! ### Two stuck hubs -/

lemma no_zero {p : V → Bool} : ∀ L : List (V × V), (∀ e ∈ L, ¬ (p e.1 = true ∧ p e.2 = true)) →
    L.countP (fun e => p e.1) + L.countP (fun e => p e.2) +
      L.countP (fun e => !p e.1 && !p e.2) ≤ L.length := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons e L ih =>
    intro h
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h e List.mem_cons_self
    simp only [List.countP_cons, List.length_cons]
    cases h3 : p e.1 <;> cases h4 : p e.2 <;> simp [h3, h4] at h2 ⊢ <;> omega

/-- If exactly half of the vertices are neighbours of a stuck vertex, neighbours and non-neighbours
alternate. -/
lemma alternate (hs : ∀ x y, H x y → H y x) {u : V} (hu : u ∈ S) {L : List V}
    (hL : HamC H (S.erase u) L) (hno : ∀ e ∈ carcs L, ¬ (H u e.1 ∧ H u e.2))
    (hg : 2 * #(nb H S u) + 1 = #S) : ∀ e ∈ carcs L, H u e.1 ∨ H u e.2 := by
  intro e he
  by_contra hcon
  push Not at hcon
  have h1 := no_zero (p := fun x => decide (H u x)) (carcs L)
    (fun e he => by simpa using hno e he)
  have hfst : ((carcs L).map Prod.fst).Perm L := by
    cases L with
    | nil => simp [carcs]
    | cons a l => rw [carcs, map_fst_arcs]
  have hsnd : ((carcs L).map Prod.snd).Perm L := by
    cases L with
    | nil => simp [carcs]
    | cons a l => rw [carcs, map_snd_arcs]; exact List.perm_append_singleton a l
  have c1 : (carcs L).countP (fun e => decide (H u e.1)) = L.countP fun x => decide (H u x) := by
    rw [← hfst.countP_eq, List.countP_map]; rfl
  have c2 : (carcs L).countP (fun e => decide (H u e.2)) = L.countP fun x => decide (H u x) := by
    rw [← hsnd.countP_eq, List.countP_map]; rfl
  have c3 : 0 < (carcs L).countP (fun e => !decide (H u e.1) && !decide (H u e.2)) :=
    List.countP_pos_iff.2 ⟨e, he, by simp [hcon.1, hcon.2]⟩
  have hm : ∀ x, x ∈ L ↔ x ≠ u ∧ x ∈ S := fun x => by
    rw [← List.mem_toFinset, hL.2.1, mem_erase]
  have c4 : L.countP (fun x => !decide (H u x)) = #(nb H S u) := by
    rw [countP_eq hL.1]
    congr 1
    ext x
    simp only [mem_filter, List.mem_toFinset, hm, Bool.not_eq_true', decide_eq_false_iff_not, mem_nb]
    tauto
  have c5 : L.length = L.countP (fun x => decide (H u x)) +
      L.countP (fun x => !decide (H u x)) := by
    have := List.length_eq_countP_add_countP (fun x => decide (H u x)) (l := L)
    rw [this]; congr 1
  have c6 : L.length + 1 = #S := by
    rw [← List.toFinset_card_of_nodup hL.1, hL.2.1, card_erase_add_one hu]
  rw [length_carcs] at h1
  omega

/-- `c` lies between `u` and `w` on the circle. -/
def Betw (d : V → V → ℕ) (S : Finset V) (u c w : V) : Prop :=
  (∀ x ∈ S, x ≠ u → d u c ≤ d u x) ∧ ∀ x ∈ S, x ≠ c → d c w ≤ d c x

/-- A vertex that cannot be next to any ordinary vertex lies between the two hubs. -/
lemma locate (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u w c : V} (hu : u ∈ S)
    (hw : w ∈ S) (hcS : c ∈ S) (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w) {Lu Lw : List V}
    (hLu : HamC H (S.erase u) Lu) (hLw : HamC H (S.erase w) Lw) (cu : cost d (carcs Lu) = N)
    (cw : cost d (carcs Lw) = N)
    (hno : ∀ r ∈ S, r ≠ u → r ≠ w → r ≠ c → ((c, r) ∈ carcs Lu → (c, r) ∈ carcs Lw → False) ∧
      ((r, c) ∈ carcs Lu → (r, c) ∈ carcs Lw → False)) :
    Betw d S u c w ∨ Betw d S w c u := by
  have hmu : ∀ x, x ∈ Lu ↔ x ≠ u ∧ x ∈ S := fun x => by
    rw [← List.mem_toFinset, hLu.2.1, mem_erase]
  have hmw : ∀ x, x ∈ Lw ↔ x ≠ w ∧ x ∈ S := fun x => by
    rw [← List.mem_toFinset, hLw.2.1, mem_erase]
  have hne : (S.erase c).Nonempty := ⟨u, mem_erase.2 ⟨hcu.symm, hu⟩⟩
  obtain ⟨n, hn, hnmin⟩ := exists_min_image (S.erase c) (fun x => d c x) hne
  obtain ⟨p, hp, hpmin⟩ := exists_min_image (S.erase c) (fun x => d x c) hne
  obtain ⟨hnc, hnS⟩ := mem_erase.1 hn
  obtain ⟨hpc, hpS⟩ := mem_erase.1 hp
  have hN' : ∀ x ∈ S, x ≠ c → d c n ≤ d c x := fun x hx hxc => hnmin x (mem_erase.2 ⟨hxc, hx⟩)
  have hP' : ∀ x ∈ S, x ≠ p → d p c ≤ d p x := fun x hx hxp => by
    by_cases hxc : x = c
    · rw [hxc]
    have h1 := hpmin x (mem_erase.2 ⟨hxc, hx⟩)
    have h2 := hc.tri p x c
    have h3 := hpos p x hxp.symm
    have h4 := hc.add x c hxc
    omega
  have hnuw : n = u ∨ n = w := by
    by_contra hcon
    push Not at hcon
    refine (hno n hnS hcon.1 hcon.2 hnc).1 ?_ ?_
    · exact next_arc hc hpos hLu.1 cu ((hmu c).2 ⟨hcu, hcS⟩) ((hmu n).2 ⟨hcon.1, hnS⟩) hnc.symm
        fun x hx hxc => hN' x ((hmu x).1 hx).2 hxc
    · exact next_arc hc hpos hLw.1 cw ((hmw c).2 ⟨hcw, hcS⟩) ((hmw n).2 ⟨hcon.2, hnS⟩) hnc.symm
        fun x hx hxc => hN' x ((hmw x).1 hx).2 hxc
  have hpuw : p = u ∨ p = w := by
    by_contra hcon
    push Not at hcon
    refine (hno p hpS hcon.1 hcon.2 hpc).2 ?_ ?_
    · exact next_arc hc hpos hLu.1 cu ((hmu p).2 ⟨hcon.1, hpS⟩) ((hmu c).2 ⟨hcu, hcS⟩) hpc
        fun x hx hxc => hP' x ((hmu x).1 hx).2 hxc
    · exact next_arc hc hpos hLw.1 cw ((hmw p).2 ⟨hcon.2, hpS⟩) ((hmw c).2 ⟨hcw, hcS⟩) hpc
        fun x hx hxc => hP' x ((hmw x).1 hx).2 hxc
  have hnp : n ≠ p := by
    rintro rfl
    have key : ∀ x ∈ S, x ≠ c → x = n := fun x hx hxc => by
      by_contra hxn
      have h1 := hN' x hx hxc
      have h2 := hpmin x (mem_erase.2 ⟨hxc, hx⟩)
      have h3 := hc.add c x hxc.symm
      have h4 := hc.add c n hnc.symm
      have h5 := hc.tri c n x
      have h6 := hpos n x (Ne.symm hxn)
      have h7 := hc.add n x (Ne.symm hxn)
      have h8 := hpos x n hxn
      omega
    exact huw ((key u hu hcu.symm).trans (key w hw hcw.symm).symm)
  rcases hnuw with rfl | rfl <;> rcases hpuw with rfl | rfl
  · exact absurd rfl hnp
  · exact Or.inr ⟨hP', hN'⟩
  · exact Or.inl ⟨hP', hN'⟩
  · exact absurd rfl hnp

/-- The circular order from `u` starts with `c, w`. -/
lemma first_two (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u w c : V}
    (hw : w ∈ S) (hcS : c ∈ S) (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w)
    (hb : Betw d S u c w) {L : List V} (hL : Srt d u L) (hLm : ∀ x, x ∈ L ↔ x ∈ S.erase u) :
    ∃ K, L = c :: w :: K := by
  have hcL : c ∈ L := (hLm c).2 (mem_erase.2 ⟨hcu, hcS⟩)
  have hwL : w ∈ L := (hLm w).2 (mem_erase.2 ⟨huw.symm, hw⟩)
  cases L with
  | nil => simp at hcL
  | cons a L =>
    have ha : a = c := by
      rcases List.mem_cons.1 hcL with h | h
      · exact h.symm
      · have h1 := (List.pairwise_cons.1 hL).1 c h
        have h2 := (mem_erase.1 ((hLm a).1 (by simp)))
        have := hb.1 a h2.2 h2.1
        omega
    subst ha
    have hwL' : w ∈ L := (List.mem_cons.1 hwL).resolve_left hcw.symm
    cases L with
    | nil => simp at hwL'
    | cons b K =>
      have hb' : b = w := by
        rcases List.mem_cons.1 hwL' with h | h
        · exact h.symm
        · have h1 := (List.pairwise_cons.1 (List.pairwise_cons.1 hL).2).1 w h
          have h2 := (List.pairwise_cons.1 hL).1 b (by simp)
          have h3 := (List.pairwise_cons.1 hL).1 w (by simp [h])
          have e2 := step_of_lt hc hpos h2
          have e3 := step_of_lt hc hpos h3
          have hbS := mem_erase.1 ((hLm b).1 (by simp))
          have := hb.2 b hbS.2 (by rintro rfl; omega)
          omega
      exact ⟨K, by rw [hb']⟩

/-- The balanced double broom: hubs `u`, `w` joined through `c`. -/
lemma broom (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hS : 6 ≤ #S) {u w c : V} (hu : u ∈ S) (hw : w ∈ S) (hcS : c ∈ S) (hcu : c ≠ u) (hcw : c ≠ w)
    (huw : u ≠ w) (hH : H u w) (huc : ¬ H u c) (hwc : ¬ H w c)
    (hex : ∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x))
    (hord : ∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → H x y)
    (hgu : 2 * #(nb H S u) + 1 = #S) (hgw : 2 * #(nb H S w) + 1 = #S)
    (hsu : Stuck H d N S u) (hsw : Stuck H d N S w) : Two H d N S := by
  -- one side
  have main : ∀ u w, u ∈ S → w ∈ S → c ≠ u → c ≠ w → u ≠ w → H u w → ¬ H u c → ¬ H w c →
      (∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → H x y) →
      Stuck H d N S u → Stuck H d N S w → Betw d S u c w → Two H d N S := by
    intro u w hu hw hcu hcw huw hH huc hwc hex hord hsu hsw hb
    obtain ⟨Lu, hLu, cu, nu⟩ := hsu
    obtain ⟨Lw, hLw, cw, nw⟩ := hsw
    have hmu : ∀ x, x ∈ Lu ↔ x ∈ S.erase u := fun x => by rw [← List.mem_toFinset, hLu.2.1]
    have hmw : ∀ x, x ∈ Lw ↔ x ∈ S.erase w := fun x => by rw [← List.mem_toFinset, hLw.2.1]
    obtain ⟨L, hL, hLp, hLa⟩ := one_lap hc hpos hLu.1 cu
      (fun h => (mem_erase.1 ((hmu u).1 h)).1 rfl)
      (List.ne_nil_of_mem ((hmu c).2 (mem_erase.2 ⟨hcu, hcS⟩)))
    have hLm : ∀ x, x ∈ L ↔ x ∈ S.erase u := fun x => by rw [← hLp.mem_iff, hmu]
    have hLn := hL.nodup
    have hLl : L.length + 1 = #S := by
      rw [← hLp.length_eq, ← List.toFinset_card_of_nodup hLu.1, hLu.2.1, card_erase_add_one hu]
    obtain ⟨K, rfl⟩ := first_two hc hpos hw hcS hcu hcw huw hb hL hLm
    have hK : ∀ x ∈ K, x ∈ S ∧ x ≠ u ∧ x ≠ w ∧ x ≠ c := fun x hx => by
      have h1 := mem_erase.1 ((hLm x).1 (by simp [hx]))
      simp only [List.nodup_cons, List.mem_cons, not_or] at hLn
      exact ⟨h1.2, h1.1, fun e => hLn.2.1 (e ▸ hx), fun e => hLn.1.2 (e ▸ hx)⟩
    rcases List.eq_nil_or_concat K with rfl | ⟨K', b, rfl⟩
    · simp at hLl; omega
    rw [List.concat_eq_append] at *
    cases K' with
    | nil => simp at hLl; omega
    | cons a K' =>
      obtain ⟨a1, a2, a3, a4⟩ := hK a (by simp)
      obtain ⟨b1, b2, b3, b4⟩ := hK b (by simp)
      -- `a` is not a neighbour of `u`
      have hua : ¬ H u a := fun h =>
        nu (w, a) (hLa.mem_iff.2 (by simp [carcs, arcs])) ⟨hH, h⟩
      have hwa : H w a := by
        rcases hex a a1 a2 a3 a4 with h | h
        · exact h.2
        · exact absurd h.1 hua
      -- `b` is the last vertex before `u`
      have hbw : ¬ H w b := by
        intro h
        refine nw (b, u) ?_ ⟨h, hs _ _ hH⟩
        refine next_arc hc hpos hLw.1 cw ((hmw b).2 (mem_erase.2 ⟨b3, b1⟩))
          ((hmw u).2 (mem_erase.2 ⟨huw, hu⟩)) b2 fun x hx hxb => ?_
        obtain ⟨x1, x2⟩ := mem_erase.1 ((hmw x).1 hx)
        by_cases hxu : x = u
        · rw [hxu]
        have hxL := (hLm x).2 (mem_erase.2 ⟨hxu, x2⟩)
        have hlt : d u x < d u b := by
          have e : c :: w :: (a :: K' ++ [b]) = (c :: w :: a :: K') ++ [b] := by simp
          rw [e] at hL hxL
          rcases List.mem_append.1 hxL with h' | h'
          · exact (List.pairwise_append.1 hL).2.2 x h' b (by simp)
          · exact absurd (List.mem_singleton.1 h') hxb
        have h1 := hc.add b u b2
        have h2 := hc.add x b hxb
        have h3 := step_of_lt hc hpos hlt
        omega
      have hub : H u b := by
        rcases hex b b1 b2 b3 b4 with h | h
        · exact absurd h.2 hbw
        · exact h.1
      refine mk2 hc hpos hu hLn hLm (A := w :: a :: K') (B := [c, b]) ?_ ?_ ?_ ?_
      · refine srt_sub hL ((List.Sublist.cons_cons w ?_).cons c)
        exact List.sublist_append_left _ _
      · refine srt_sub hL (List.Sublist.cons_cons c (List.Sublist.cons w ?_))
        exact List.sublist_append_right _ _
      · refine List.perm_iff_count.2 fun y => ?_
        simp only [List.count_append, List.count_cons, List.count_nil]
        ring
      · have hpw : ((a :: K') ++ [c]).Pairwise H := by
          have hn2 : ((a :: K') ++ [c]).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hLn
            rw [(List.perm_append_singleton c _).nodup_iff]
            simp only [List.nodup_cons, List.mem_cons, not_or]
            have h5 := hLn.2.2
            rw [List.cons_append, List.nodup_cons, List.nodup_append] at h5
            exact ⟨⟨fun e => a4 e.symm, fun h => (hK c (by simp [h])).2.2.2 rfl⟩,
              fun h => h5.1 (by simp [h]), h5.2.1⟩
          refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) hn2
          have hm : ∀ z ∈ (a :: K') ++ [c], z ∈ S ∧ z ≠ u ∧ z ≠ w := fun z hz => by
            rcases List.mem_append.1 hz with h | h
            · have := hK z (List.mem_append_left _ h); exact ⟨this.1, this.2.1, this.2.2.1⟩
            · rw [List.mem_singleton.1 h]; exact ⟨hcS, hcu, hcw⟩
          exact hord x (hm x hx).1 y (hm y hy).1 (hm x hx).2.1 (hm x hx).2.2 (hm y hy).2.1
            (hm y hy).2.2 hxy
        have h1 := chainK (x := w) (v := b) hpw (h := a) (l := c) rfl (gl _) hwa
          (hord c hcS b b1 hcu hcw b2 b3 b4.symm)
        have e : u :: (w :: a :: K' ++ [c, b]) ++ [u] =
            u :: ((w :: ((a :: K') ++ [c]) ++ [b]) ++ [u]) := by simp
        rw [e, List.isChain_cons, List.isChain_append]
        refine ⟨by simpa using hH, h1, by simp, fun y hy z hz => ?_⟩
        rw [gl] at hy
        simp at hy hz
        subst hy hz; exact hs _ _ hub
  obtain ⟨Lu, hLu, cu, nu⟩ := hsu
  obtain ⟨Lw, hLw, cw, nw⟩ := hsw
  have au := alternate hs hu hLu nu hgu
  have aw := alternate hs hw hLw nw hgw
  rcases locate hc hpos hu hw hcS hcu hcw huw hLu hLw cu cw (fun r hr h1 h2 h3 => by
    rcases hex r hr h1 h2 h3 with h | h
    · refine ⟨fun e1 _ => ?_, fun e1 _ => ?_⟩
      · rcases au _ e1 with h' | h'
        · exact huc h'
        · exact h.1 h'
      · rcases au _ e1 with h' | h'
        · exact h.1 h'
        · exact huc h'
    · refine ⟨fun _ e1 => ?_, fun _ e1 => ?_⟩
      · rcases aw _ e1 with h' | h'
        · exact hwc h'
        · exact h.2 h'
      · rcases aw _ e1 with h' | h'
        · exact h.2 h'
        · exact hwc h') with hb | hb
  · exact main u w hu hw hcu hcw huw hH huc hwc hex hord ⟨Lu, hLu, cu, nu⟩ ⟨Lw, hLw, cw, nw⟩ hb
  · exact main w u hw hu hcw hcu huw.symm (hs _ _ hH) hwc huc
      (fun x hx h1 h2 h3 => (hex x hx h2 h1 h3).symm.imp And.symm And.symm)
      (fun x hx y hy h1 h2 h3 h4 h5 => hord x hx y hy h2 h1 h4 h3 h5)
      ⟨Lw, hLw, cw, nw⟩ ⟨Lu, hLu, cu, nu⟩ hb

/-- The balanced double star with an extra vertex `z` that is a neighbour of both hubs. -/
lemma extra (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hS : 7 ≤ #S) {u w z : V} (hu : u ∈ S) (hw : w ∈ S) (hzS : z ∈ S) (hzu : z ≠ u) (hzw : z ≠ w)
    (huw : u ≠ w) (hH : ¬ H u w) (huz : H u z) (hwz : H w z)
    (hex : ∀ x ∈ S, x ≠ u → x ≠ w → x ≠ z → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x))
    (hord : ∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → x ≠ z → y ≠ u → y ≠ w → y ≠ z → x ≠ y → H x y)
    (hgu : 2 * #(nb H S u) + 1 = #S) (hgw : 2 * #(nb H S w) + 1 = #S)
    (hsu : Stuck H d N S u) (hsw : Stuck H d N S w) : Two H d N S := by
  have main : ∀ u w, u ∈ S → w ∈ S → z ≠ u → z ≠ w → u ≠ w → ¬ H u w → H u z → H w z →
      (∀ x ∈ S, x ≠ u → x ≠ w → x ≠ z → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → x ≠ z → y ≠ u → y ≠ w → y ≠ z → x ≠ y → H x y) →
      2 * #(nb H S u) + 1 = #S →
      Stuck H d N S u → Betw d S u z w → Two H d N S := by
    intro u w hu hw hzu hzw huw hH huz hwz hex hord hgu hsu hb
    obtain ⟨Lu, hLu, cu, nu⟩ := hsu
    have au := alternate hs hu hLu nu hgu
    have hmu : ∀ x, x ∈ Lu ↔ x ∈ S.erase u := fun x => by rw [← List.mem_toFinset, hLu.2.1]
    obtain ⟨L, hL, hLp, hLa⟩ := one_lap hc hpos hLu.1 cu
      (fun h => (mem_erase.1 ((hmu u).1 h)).1 rfl)
      (List.ne_nil_of_mem ((hmu z).2 (mem_erase.2 ⟨hzu, hzS⟩)))
    have hLm : ∀ x, x ∈ L ↔ x ∈ S.erase u := fun x => by rw [← hLp.mem_iff, hmu]
    have hLn := hL.nodup
    have hLl : L.length + 1 = #S := by
      rw [← hLp.length_eq, ← List.toFinset_card_of_nodup hLu.1, hLu.2.1, card_erase_add_one hu]
    obtain ⟨K, rfl⟩ := first_two hc hpos hw hzS hzu hzw huw hb hL hLm
    have hn3 := hLn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn3
    have hK : ∀ x ∈ K, x ∈ S ∧ x ≠ u ∧ x ≠ w ∧ x ≠ z := fun x hx => by
      have h1 := mem_erase.1 ((hLm x).1 (by simp [hx]))
      exact ⟨h1.2, h1.1, fun e => hn3.2.1 (e ▸ hx), fun e => hn3.1.2 (e ▸ hx)⟩
    match K with
    | [] => simp at hLl; omega
    | [_] => simp at hLl; omega
    | b :: a :: X =>
      obtain ⟨b1, b2, b3, b4⟩ := hK b (by simp)
      obtain ⟨a1, a2, a3, a4⟩ := hK a (by simp)
      have hub : H u b := by
        rcases au (w, b) (hLa.mem_iff.2 (by simp [carcs, arcs])) with h | h
        · exact absurd h hH
        · exact h
      have hua : ¬ H u a := fun h =>
        nu (b, a) (hLa.mem_iff.2 (by simp [carcs, arcs])) ⟨hub, h⟩
      have hwa : H w a := by
        rcases hex a a1 a2 a3 a4 with h | h
        · exact h.2
        · exact absurd h.1 hua
      -- another neighbour of `u`
      obtain ⟨y, hyX, huy⟩ : ∃ y ∈ X, H u y := by
        by_contra hno
        push Not at hno
        have : (S.erase u) \ nb H S u ⊆ {z, b} := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          have hux : H u x := by
            by_contra h
            exact hx2 (mem_nb.2 ⟨(mem_erase.1 hx1).2, (mem_erase.1 hx1).1, h⟩)
          have hxL := (hLm x).2 hx1
          simp only [List.mem_cons] at hxL
          rcases hxL with rfl | rfl | rfl | rfl | h
          · simp
          · exact absurd hux hH
          · simp
          · exact absurd hux hua
          · exact absurd hux (hno x h)
        have h1 := card_le_card this
        have h2 : #(({z, b} : Finset V)) ≤ 2 := card_le_two
        have h3 : nb H S u ⊆ S.erase u := fun x hx =>
          mem_erase.2 ⟨(mem_nb.1 hx).2.1, (mem_nb.1 hx).1⟩
        rw [card_sdiff_of_subset h3] at h1
        have := card_erase_add_one hu
        omega
      obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hyX
      obtain ⟨y1, y2, y3, y4⟩ := hK y (by simp)
      refine mk2 hc hpos hu hLn hLm (A := z :: w :: a :: (X₁ ++ X₂)) (B := [b, y]) ?_ ?_ ?_ ?_
      · refine srt_sub hL (List.Sublist.cons_cons z (List.Sublist.cons_cons w
          (List.Sublist.cons b (List.Sublist.cons_cons a ?_))))
        exact (List.Sublist.refl X₁).append (List.sublist_cons_self y X₂)
      · refine srt_sub hL (List.Sublist.cons z (List.Sublist.cons w (List.Sublist.cons_cons b
          (List.Sublist.cons a ?_))))
        simp
      · refine List.perm_iff_count.2 fun x => ?_
        simp only [List.count_append, List.count_cons, List.count_nil]
        ring
      · have hpp : ((a :: (X₁ ++ X₂)) ++ [b, y]).Perm (b :: a :: (X₁ ++ y :: X₂)) := by
          refine List.perm_iff_count.2 fun x => ?_
          simp only [List.count_append, List.count_cons, List.count_nil]
          ring
        have hpw : ((a :: (X₁ ++ X₂)) ++ [b, y]).Pairwise H := by
          refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq => ?_)
            (hpp.nodup_iff.2 (List.nodup_cons.1 (List.nodup_cons.1 hLn).2).2)
          obtain ⟨p1, p2, p3, p4⟩ := hK p (hpp.mem_iff.1 hp)
          obtain ⟨q1, q2, q3, q4⟩ := hK q (hpp.mem_iff.1 hq)
          exact hord p p1 q q1 p2 p3 p4 q2 q3 q4 hpq
        have h1 := chainK (x := w) (v := u) hpw (h := a) (l := y) rfl
          (by rw [show (a :: (X₁ ++ X₂)) ++ [b, y] = (a :: (X₁ ++ X₂)) ++ [b] ++ [y] by simp]
              exact gl _) hwa (hs _ _ huy)
        have e : u :: (z :: w :: a :: (X₁ ++ X₂) ++ [b, y]) ++ [u] =
            u :: z :: (w :: ((a :: (X₁ ++ X₂)) ++ [b, y]) ++ [u]) := by simp
        rw [e, List.isChain_cons, List.isChain_cons]
        exact ⟨by simpa using huz, by simpa using hs _ _ hwz, h1⟩
  obtain ⟨Lu, hLu, cu, nu⟩ := hsu
  obtain ⟨Lw, hLw, cw, nw⟩ := hsw
  rcases locate hc hpos hu hw hzS hzu hzw huw hLu hLw cu cw (fun r hr h1 h2 h3 => by
    rcases hex r hr h1 h2 h3 with h | h
    · exact ⟨fun _ e1 => nw _ e1 ⟨hwz, h.2⟩, fun _ e1 => nw _ e1 ⟨h.2, hwz⟩⟩
    · exact ⟨fun e1 _ => nu _ e1 ⟨huz, h.1⟩, fun e1 _ => nu _ e1 ⟨h.1, huz⟩⟩) with hb | hb
  · exact main u w hu hw hzu hzw huw hH huz hwz hex hord hgu ⟨Lu, hLu, cu, nu⟩ hb
  · exact main w u hw hu hzw hzu huw.symm (fun h => hH (hs _ _ h)) hwz huz
      (fun x hx h1 h2 h3 => (hex x hx h2 h1 h3).symm.imp And.symm And.symm)
      (fun x hx y hy h1 h2 h3 h4 h5 h6 h7 => hord x hx y hy h2 h1 h3 h5 h4 h6 h7) hgw
      ⟨Lw, hLw, cw, nw⟩ hb

/-! ### Case 3 -/

/-- A free leaf `z` whose deletion leaves a double star. -/
lemma free_star (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hi : ∀ x, ¬ H x x) (hF : Fo H S) (hS : 6 ≤ #S)
    (hdel : ∀ z ∈ S, #(nb H S z) ≤ 1 → Two H d N S ∨
      (∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ Stuck H d N S q) ∨ DSt H (S.erase z))
    {z : V} (hz : z ∈ S) (hzl : #(nb H S z) ≤ 1) (hD : DSt H (S.erase z)) :
    Two H d N S ∨ DSt H S := by
  by_cases h2 : Two H d N S
  · exact Or.inl h2
  by_cases hDS : DSt H S
  · exact Or.inr hDS
  left
  have hSz := card_erase_add_one hz
  obtain ⟨u, hu, w, hw, huw, hn, hu3, hw3, hsum, hex, hord, _⟩ :=
    hD.struct (hF.mono (erase_subset z S)) hs
  obtain ⟨huz, huS⟩ := mem_erase.1 hu
  obtain ⟨hwz, hwS⟩ := mem_erase.1 hw
  have hmono : ∀ x, #(nb H (S.erase z) x) ≤ #(nb H S x) := nb_mono (erase_subset z S)
  have hH : ∀ q, (q = u ∨ q = w) → H q z := by
    rintro q hq
    by_contra hqz
    refine hDS ⟨u, huS, w, hwS, huw, hn, hu3.trans (hmono u), hw3.trans (hmono w),
      fun x hx h3 h4 => ?_⟩
    by_cases hxz : x = z
    · subst hxz
      rcases hq with rfl | rfl
      · exact Or.inl hqz
      · exact Or.inr hqz
    · rcases hex x (mem_erase.2 ⟨hxz, hx⟩) h3 h4 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
  have huH := hH u (Or.inl rfl)
  have hwH := hH w (Or.inr rfl)
  have hsame : ∀ q, H q z → nb H S q = nb H (S.erase z) q := fun q hq => by
    ext x
    simp only [mem_nb, mem_erase]
    constructor
    · rintro ⟨x1, x2, x3⟩; exact ⟨⟨fun e => x3 (e ▸ hq), x1⟩, x2, x3⟩
    · rintro ⟨⟨_, x1⟩, x2, x3⟩; exact ⟨x1, x2, x3⟩
  have hex' : ∀ x ∈ S, x ≠ u → x ≠ w → x ≠ z → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x) :=
    fun x hx h3 h4 h5 => hex x (mem_erase.2 ⟨h5, hx⟩) h3 h4
  have hord' : ∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → x ≠ z → y ≠ u → y ≠ w → y ≠ z → x ≠ y → H x y :=
    fun x hx y hy h3 h4 h5 h6 h7 h8 h9 =>
      hord x (mem_erase.2 ⟨h5, hx⟩) y (mem_erase.2 ⟨h8, hy⟩) h3 h4 h6 h7 h9
  -- deleting a leaf of a hub makes the hub stuck
  have stuck : ∀ u w, u ∈ S → w ∈ S → u ≠ w → u ≠ z → w ≠ z → ¬ H u w → H u z → H w z →
      3 ≤ #(nb H S u) →
      (∀ x ∈ S, x ≠ u → x ≠ w → x ≠ z → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → x ≠ z → y ≠ u → y ≠ w → y ≠ z → x ≠ y → H x y) →
      Stuck H d N S u := by
    intro u w hu hw huw huz hwz hn huH hwH hu3 hex hord
    -- a leaf of `u` that is not joined to `z`
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ (nb H S u).erase w, H z y := by
      by_contra hno
      push Not at hno
      have h1 : (nb H S u).erase w ⊆ nb H S z := fun y hy => by
        obtain ⟨_, hy'⟩ := mem_erase.1 hy
        obtain ⟨y1, y2, y3⟩ := mem_nb.1 hy'
        exact mem_nb.2 ⟨y1, fun e => y3 (e ▸ huH), hno y hy⟩
      have h2 := card_le_card h1
      have h3 := pred_card_le_card_erase (s := nb H S u) (a := w)
      omega
    obtain ⟨hyw, hy'⟩ := mem_erase.1 hy
    obtain ⟨hyS, hyu, huy⟩ := mem_nb.1 hy'
    have hyz' : y ≠ z := fun e => huy (e ▸ huH)
    have hwy : H w y := by
      rcases hex y hyS hyu hyw hyz' with h | h
      · exact h.2
      · exact absurd h.1 huy
    have hynb : ∀ x ∈ nb H S y, x = u := fun x hx => by
      obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
      by_contra hxu
      by_cases hxw : x = w
      · exact x3 (hxw ▸ hs _ _ hwy)
      by_cases hxz : x = z
      · exact x3 (hxz ▸ hs _ _ hyz)
      exact x3 (hord y hyS x x1 hyu hyw hyz' hxu hxw hxz x2.symm)
    have hyl : #(nb H S y) ≤ 1 := card_le_one.2 fun a ha b hb => by rw [hynb a ha, hynb b hb]
    rcases hdel y hyS hyl with h | ⟨q, hq, hqy, hHq, hst⟩ | h
    · exact absurd h h2
    · rw [hynb q (mem_nb.2 ⟨hq, hqy, hHq⟩)] at hst
      exact hst
    · exfalso
      -- `z` would have to be a leaf of a hub
      obtain ⟨s, hsS, t, htS, hst, _, hs3, ht3, hcov⟩ := h
      have hmono' : ∀ x, #(nb H (S.erase y) x) ≤ #(nb H S x) := nb_mono (erase_subset y S)
      have hzs : z ≠ s := fun e => by rw [← e] at hs3; have := hmono' z; omega
      have hzt : z ≠ t := fun e => by rw [← e] at ht3; have := hmono' z; omega
      have key : ∀ s ∈ S, 3 ≤ #(nb H S s) → ¬ H s z → False := fun s hsS hs3 hsz => by
        by_cases hsu : s = u
        · exact hsz (hsu ▸ huH)
        by_cases hsw : s = w
        · exact hsz (hsw ▸ hwH)
        by_cases hsz' : s = z
        · rw [hsz'] at hs3; omega
        have hsub : nb H S s ⊆ if H u s then {w, z} else {u, z} := fun x hx => by
          obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
          by_cases hxz : x = z
          · split_ifs <;> simp [hxz]
          by_cases hxu : x = u
          · have : ¬ H u s := fun h => x3 (hxu ▸ hs _ _ h)
            rw [ite_eq_right this]; simp [hxu]
          by_cases hxw : x = w
          · have h1 : ¬ H w s := fun h => x3 (hxw ▸ hs _ _ h)
            have : H u s := by
              rcases hex s hsS hsu hsw hsz' with h | h
              · exact absurd h.2 h1
              · exact h.1
            rw [ite_eq_left this]; simp [hxw]
          exact absurd (hord s hsS x x1 hsu hsw hsz' hxu hxw hxz x2.symm) x3
        have h1 := card_le_card hsub
        have h2 : #(if H u s then ({w, z} : Finset V) else {u, z}) ≤ 2 := by
          split_ifs <;> exact card_le_two
        omega
      rcases hcov z (mem_erase.2 ⟨hyz'.symm, hz⟩) hzs hzt with h | h
      · exact key s (mem_erase.1 hsS).2 (hs3.trans (hmono' s)) h
      · exact key t (mem_erase.1 htS).2 (ht3.trans (hmono' t)) h
  have hgu : #(nb H S u) = #(nb H (S.erase z) u) := by rw [hsame u huH]
  have hgw : #(nb H S w) = #(nb H (S.erase z) w) := by rw [hsame w hwH]
  have su := stuck u w huS hwS huw huz hwz hn huH hwH (by omega) hex' hord'
  have sw := stuck w u hwS huS huw.symm hwz huz (fun h => hn (hs _ _ h)) hwH huH (by omega)
    (fun x hx h3 h4 h5 => (hex' x hx h4 h3 h5).symm.imp And.symm And.symm)
    (fun x hx y hy h3 h4 h5 h6 h7 h8 h9 => hord' x hx y hy h4 h3 h5 h7 h6 h8 h9)
  have eu := su.half hs huS
  have ew := sw.half hs hwS
  exact extra hc hpos hs (by omega) huS hwS hz huz.symm hwz.symm huw hn huH hwH hex' hord'
    (by omega) (by omega) su sw

/-- No free leaf: every leaf of the forest hangs on a hub. -/
lemma no_free (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hF : Fo H S) (hS : 6 ≤ #S)
    (hg : ∀ x ∈ S, #(nb H S x) + 5 ≤ #S ∨ #S = 6 ∧ #(nb H S x) ≤ 2)
    (hdel : ∀ z ∈ S, #(nb H S z) ≤ 1 → Two H d N S ∨
      (∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ Stuck H d N S q) ∨ DSt H (S.erase z))
    (hno : ∀ z ∈ S, #(nb H S z) ≤ 1 →
      ∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ #S ≤ 2 * #(nb H S q) + 1) :
    Two H d N S ∨ DSt H S := by
  -- the first hub
  obtain ⟨l, hl, hl1⟩ := hF.low subset_rfl (card_pos.1 (by omega))
  obtain ⟨u, hu, hul, hlu, hub⟩ := hno l hl hl1
  have hS8 : 8 ≤ #S := by
    rcases hg u hu with h | h
    · omega
    · omega
  -- a second one, or any other vertex
  obtain ⟨w, hw, hwu, hwmax⟩ : ∃ w ∈ S, w ≠ u ∧ ∀ q ∈ S, q ≠ u → #(nb H S q) ≤ #(nb H S w) := by
    obtain ⟨w, hw, hm⟩ := exists_max_image (S.erase u) (fun x => #(nb H S x))
      (card_pos.1 (by have := card_erase_add_one hu; omega))
    exact ⟨w, (mem_erase.1 hw).2, (mem_erase.1 hw).1, fun q hq hqu => hm q (mem_erase.2 ⟨hqu, hq⟩)⟩
  -- no third hub
  have third : ∀ q ∈ S, q ≠ u → q ≠ w → ¬ (#S ≤ 2 * #(nb H S q) + 1) := by
    intro q hq hqu hqw hqh
    have h1 := hwmax q hq hqu
    have e1 := mis_erase hs hu
    have e2 := mis_erase hs (mem_erase.2 ⟨hwu, hw⟩ : w ∈ S.erase u)
    have e3 := mis_erase hs (mem_erase.2 ⟨hqw, mem_erase.2 ⟨hqu, hq⟩⟩ : q ∈ (S.erase u).erase w)
    have f1 := nb_erase (H := H) S w u
    have f2 := nb_erase (H := H) S q u
    have f3 := nb_erase (H := H) (S.erase u) q w
    have e4 := hF S subset_rfl ⟨u, hu⟩
    omega
  -- leaves, and the rest
  let Lo : Finset V := {x ∈ S | #(nb H S x) ≤ 1}
  have hLo : ∀ x, x ∈ Lo ↔ x ∈ S ∧ #(nb H S x) ≤ 1 := fun x => by simp [Lo]
  have huLo : u ∉ Lo := fun h => by have := ((hLo u).1 h).2; omega
  have hLou : ∀ x ∈ Lo, ¬ H u x ∨ (¬ H w x ∧ #S ≤ 2 * #(nb H S w) + 1) := fun x hx => by
    obtain ⟨x1, x2⟩ := (hLo x).1 hx
    obtain ⟨q, q1, q2, q3, q4⟩ := hno x x1 x2
    by_cases hqu : q = u
    · exact Or.inl fun h => q3 (hqu ▸ hs _ _ h)
    by_cases hqw : q = w
    · subst hqw; exact Or.inr ⟨fun h => q3 (hs _ _ h), q4⟩
    · exact absurd q4 (third q q1 hqu hqw)
  -- a leaf has no other missing edge
  have hLo1 : ∀ x ∈ Lo, ∀ y ∈ S, y ≠ x → ¬ H x y → y = u ∨ (y = w ∧ #S ≤ 2 * #(nb H S w) + 1) := by
    intro x hx y hy hyx hxy
    obtain ⟨x1, x2⟩ := (hLo x).1 hx
    obtain ⟨q, q1, q2, q3, q4⟩ := hno x x1 x2
    have : y = q := card_le_one.1 x2 y (mem_nb.2 ⟨hy, hyx, hxy⟩) q (mem_nb.2 ⟨q1, q2, q3⟩)
    subst this
    by_cases hyu : y = u
    · exact Or.inl hyu
    by_cases hyw : y = w
    · subst hyw; exact Or.inr ⟨rfl, q4⟩
    · exact absurd q4 (third y q1 hyu hyw)
  by_cases hwh : #S ≤ 2 * #(nb H S w) + 1
  · -- two hubs
    have hwLo : w ∉ Lo := fun h => by have := ((hLo w).1 h).2; omega
    let O : Finset V := ((S \ Lo).erase u).erase w
    have hO : ∀ x, x ∈ O ↔ x ≠ w ∧ x ≠ u ∧ x ∈ S ∧ x ∉ Lo := fun x => by
      simp only [O, mem_erase, mem_sdiff]
    have hT : insert u (insert w O) = S \ Lo := by
      ext x
      simp only [mem_insert, hO, mem_sdiff]
      constructor
      · rintro (rfl | rfl | h)
        · exact ⟨hu, huLo⟩
        · exact ⟨hw, hwLo⟩
        · exact h.2.2
      · intro h
        by_cases h1 : x = u
        · exact Or.inl h1
        by_cases h2 : x = w
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, h⟩)
    have huO : u ∉ O := fun h => ((hO u).1 h).2.1 rfl
    have hwO : w ∉ O := fun h => ((hO w).1 h).1 rfl
    have hcT : #(S \ Lo) = #O + 2 := by
      rw [← hT, card_insert_of_notMem (by simp [huO, hwu.symm]), card_insert_of_notMem hwO]
    have hcL : #Lo + #(S \ Lo) = #S := by
      have : Lo ⊆ S := filter_subset _ _
      rw [card_sdiff_of_subset this]
      have := card_le_card this
      omega
    have hOdeg : ∀ x ∈ O, nb H (S \ Lo) x = nb H S x := by
      intro x hx
      obtain ⟨x1, x2, x3, x4⟩ := (hO x).1 hx
      ext y
      simp only [mem_nb, mem_sdiff]
      constructor
      · rintro ⟨⟨y1, _⟩, y2, y3⟩; exact ⟨y1, y2, y3⟩
      · rintro ⟨y1, y2, y3⟩
        refine ⟨⟨y1, fun hy => ?_⟩, y2, y3⟩
        rcases hLo1 y hy x x3 y2.symm (fun h => y3 (hs _ _ h)) with h | h
        · exact x2 h
        · exact x1 h.1
    have hO2 : ∀ x ∈ O, 2 ≤ #(nb H (S \ Lo) x) := by
      intro x hx
      rw [hOdeg x hx]
      obtain ⟨_, _, x3, x4⟩ := (hO x).1 hx
      by_contra h
      exact x4 ((hLo x).2 ⟨x3, by omega⟩)
    have hmT : mis H (S \ Lo) = #(nb H (S \ Lo) u) + (#(nb H (S \ Lo) w) +
        ∑ x ∈ O, #(nb H (S \ Lo) x)) := by
      unfold mis
      conv_lhs => rw [← hT]
      rw [sum_insert (by simp [huO, hwu.symm]), sum_insert hwO, hT]
    have hsO : 2 * #O ≤ ∑ x ∈ O, #(nb H (S \ Lo) x) := by
      rw [mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ hO2
    have hfT := hF (S \ Lo) sdiff_subset ⟨u, mem_sdiff.2 ⟨hu, huLo⟩⟩
    have hsplit : ∀ q, #(nb H S q) ≤ #(nb H (S \ Lo) q) + #(nb H Lo q) := fun q => by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
      by_cases hxL : x ∈ Lo
      · exact mem_union_right _ (mem_nb.2 ⟨hxL, x2, x3⟩)
      · exact mem_union_left _ (mem_nb.2 ⟨mem_sdiff.2 ⟨x1, hxL⟩, x2, x3⟩)
    have hLd : #(nb H Lo u) + #(nb H Lo w) ≤ #Lo := by
      have hdis : Disjoint (nb H Lo u) (nb H Lo w) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
        obtain ⟨_, x4, x5⟩ := mem_nb.1 hx'
        obtain ⟨_, x6⟩ := (hLo x).1 x1
        exact hwu (card_le_one.1 x6 w (mem_nb.2 ⟨hw, x4.symm, fun h => x5 (hs _ _ h)⟩) u
          (mem_nb.2 ⟨hu, x2.symm, fun h => x3 (hs _ _ h)⟩))
      rw [← card_union_of_disjoint hdis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have su := hsplit u
    have sw := hsplit w
    have hO1 : #O ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos #O with hO0 | hOpos
    · -- a double star
      right
      have hOe : O = ∅ := card_eq_zero.1 hO0
      have hn : ¬ H u w := by
        intro h
        have h1 : nb H (S \ Lo) u = ∅ := by
          rw [← hT, hOe]
          ext x
          simp only [mem_nb, mem_insert, notMem_empty, or_false, iff_false, not_and, not_not]
          rintro (rfl | rfl) h2
          · exact absurd rfl h2
          · exact h
        have h2 : nb H (S \ Lo) w = ∅ := by
          rw [← hT, hOe]
          ext x
          simp only [mem_nb, mem_insert, notMem_empty, or_false, iff_false, not_and, not_not]
          rintro (rfl | rfl) h2
          · exact hs _ _ h
          · exact absurd rfl h2
        rw [h1, card_empty] at su
        rw [h2, card_empty] at sw
        omega
      refine ⟨u, hu, w, hw, hwu.symm, hn, by omega, by omega, fun x hx h1 h2 => ?_⟩
      have hxL : x ∈ Lo := by
        by_contra hxL
        have : x ∈ O := (hO x).2 ⟨h2, h1, hx, hxL⟩
        rw [hOe] at this
        exact absurd this (notMem_empty _)
      exact (hLou x hxL).imp id And.left
    · -- a double broom
      obtain ⟨c, hOc⟩ := card_eq_one.1 (le_antisymm hO1 hOpos)
      have hcO : c ∈ O := by rw [hOc]; simp
      obtain ⟨hcw, hcu, hcS, hcL'⟩ := (hO c).1 hcO
      have hc2 := hO2 c hcO
      have hcnb : nb H (S \ Lo) c ⊆ {u, w} := by
        rw [← hT, hOc]
        intro x hx
        obtain ⟨x1, x2, _⟩ := mem_nb.1 hx
        simp only [mem_insert, mem_singleton] at x1 ⊢
        tauto
      have hceq : nb H (S \ Lo) c = {u, w} :=
        eq_of_subset_of_card_le hcnb (by rw [card_pair hwu.symm]; exact hc2)
      have huc : ¬ H u c := by
        have : u ∈ nb H (S \ Lo) c := by rw [hceq]; simp
        exact fun h => (mem_nb.1 this).2.2 (hs _ _ h)
      have hwc : ¬ H w c := by
        have : w ∈ nb H (S \ Lo) c := by rw [hceq]; simp
        exact fun h => (mem_nb.1 this).2.2 (hs _ _ h)
      have hH : H u w := hF.tri hs hcS hu hw hcu hcw hwu.symm (fun h => huc (hs _ _ h))
        (fun h => hwc (hs _ _ h))
      have hrest : ∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → x ∈ Lo := fun x hx h1 h2 h3 => by
        by_contra hxL
        have : x ∈ O := (hO x).2 ⟨h2, h1, hx, hxL⟩
        rw [hOc] at this
        exact h3 (mem_singleton.1 this)
      have hex : ∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x) := by
        intro x hx h1 h2 h3
        have hxL := hrest x hx h1 h2 h3
        have hone := ((hLo x).1 hxL).2
        rcases hLou x hxL with h | h
        · refine Or.inl ⟨h, ?_⟩
          by_contra h'
          exact hwu (card_le_one.1 hone w (mem_nb.2 ⟨hw, h2.symm, fun e => h' (hs _ _ e)⟩) u
            (mem_nb.2 ⟨hu, h1.symm, fun e => h (hs _ _ e)⟩))
        · refine Or.inr ⟨?_, h.1⟩
          by_contra h'
          exact hwu (card_le_one.1 hone w (mem_nb.2 ⟨hw, h2.symm, fun e => h.1 (hs _ _ e)⟩) u
            (mem_nb.2 ⟨hu, h1.symm, fun e => h' (hs _ _ e)⟩))
      have hord : ∀ x ∈ S, ∀ y ∈ S, x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → H x y := by
        intro x hx y hy h1 h2 h3 h4 h5
        by_contra hxy
        by_cases hxc : x = c
        · have hyL := hrest y hy h3 h4 (fun e => h5 (hxc.trans e.symm))
          rcases hLo1 y hyL x hx h5 (fun h => hxy (hs _ _ h)) with h | h
          · exact h1 h
          · exact h2 h.1
        · have hxL := hrest x hx h1 h2 hxc
          rcases hLo1 x hxL y hy h5.symm hxy with h | h
          · exact h3 h
          · exact h4 h.1
      by_cases h2 : Two H d N S
      · exact Or.inl h2
      -- deleting a leaf of either hub
      have stuck : ∀ u w, u ∈ S → w ∈ S → u ≠ w → c ≠ u → c ≠ w → ¬ H u c → ¬ H w c → H u w →
          4 ≤ #(nb H S u) → 4 ≤ #(nb H S w) →
          (∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → #(nb H S x) ≤ 1) → #(nb H S c) ≤ 2 →
          (∀ x ∈ S, x ≠ u → x ≠ w → x ≠ c → (¬ H u x ∧ H w x) ∨ (H u x ∧ ¬ H w x)) →
          Stuck H d N S u := by
        intro u w hu hw huw hcu hcw huc hwc hH hu4 hw4 hlow hc2 hex
        obtain ⟨y, hy⟩ : ((nb H S u).erase c).Nonempty := card_pos.1 (by
          have := pred_card_le_card_erase (s := nb H S u) (a := c); omega)
        obtain ⟨hyc, hy'⟩ := mem_erase.1 hy
        obtain ⟨hyS, hyu, huy⟩ := mem_nb.1 hy'
        have hyw : y ≠ w := fun e => huy (e ▸ hH)
        have hyl := hlow y hyS hyu hyw hyc
        rcases hdel y hyS hyl with h | ⟨q, hq, hqy, hHq, hst⟩ | h
        · exact absurd h h2
        · have : q = u := card_le_one.1 hyl q (mem_nb.2 ⟨hq, hqy, hHq⟩) u
            (mem_nb.2 ⟨hu, hyu.symm, fun e => huy (hs _ _ e)⟩)
          rw [this] at hst; exact hst
        · exfalso
          obtain ⟨s, hsS, t, htS, hst, hnst, hs3, ht3, _⟩ := h
          have hm' : ∀ x, #(nb H (S.erase y) x) ≤ #(nb H S x) := nb_mono (erase_subset y S)
          have key : ∀ s ∈ S, 3 ≤ #(nb H S s) → s = u ∨ s = w := fun s hs' hs3 => by
            by_contra hcon
            push Not at hcon
            by_cases hsc : s = c
            · rw [hsc] at hs3; omega
            · have := hlow s hs' hcon.1 hcon.2 hsc; omega
          rcases key s (mem_erase.1 hsS).2 (hs3.trans (hm' s)) with rfl | rfl <;>
            rcases key t (mem_erase.1 htS).2 (ht3.trans (hm' t)) with rfl | rfl
          · exact hst rfl
          · exact hnst hH
          · exact hnst (hs _ _ hH)
          · exact hst rfl
      have hcdeg : #(nb H S c) ≤ 2 := by
        rw [← hOdeg c hcO, hceq]; exact card_le_two
      have hsu := stuck u w hu hw hwu.symm hcu hcw huc hwc hH (by omega) (by omega)
        (fun x hx h1 h2 h3 => ((hLo x).1 (hrest x hx h1 h2 h3)).2) hcdeg hex
      have hsw := stuck w u hw hu hwu hcw hcu hwc huc (hs _ _ hH) (by omega) (by omega)
        (fun x hx h1 h2 h3 => ((hLo x).1 (hrest x hx h2 h1 h3)).2) hcdeg
        (fun x hx h1 h2 h3 => (hex x hx h2 h1 h3).symm.imp And.symm And.symm)
      exact Or.inl (broom hc hpos hs hS hu hw hcS hcu hcw hwu.symm hH huc hwc hex hord
        (by omega) (by omega) hsu hsw)
  · -- one hub: a star
    exfalso
    have hLu : ∀ x ∈ Lo, ¬ H u x := fun x hx => (hLou x hx).resolve_right fun h => hwh h.2
    have hLo2 : ∀ x ∈ Lo, ∀ y ∈ S, y ≠ x → ¬ H x y → y = u := fun x hx y hy h1 h2 =>
      (hLo1 x hx y hy h1 h2).resolve_right fun h => hwh h.2
    have hLn : Lo ⊆ nb H S u := fun x hx =>
      mem_nb.2 ⟨((hLo x).1 hx).1, fun e => huLo (e ▸ hx), hLu x hx⟩
    let O : Finset V := (S \ Lo).erase u
    have hO : ∀ x, x ∈ O ↔ x ≠ u ∧ x ∈ S ∧ x ∉ Lo := fun x => by
      simp only [O, mem_erase, mem_sdiff]
    have huT : u ∈ S \ Lo := mem_sdiff.2 ⟨hu, huLo⟩
    have hcT : #O + 1 = #(S \ Lo) := card_erase_add_one huT
    have hcL : #Lo + #(S \ Lo) = #S := by
      have : Lo ⊆ S := filter_subset _ _
      rw [card_sdiff_of_subset this]
      have := card_le_card this
      omega
    have hOdeg : ∀ x ∈ O, nb H (S \ Lo) x = nb H S x := by
      intro x hx
      obtain ⟨x2, x3, x4⟩ := (hO x).1 hx
      ext y
      simp only [mem_nb, mem_sdiff]
      constructor
      · rintro ⟨⟨y1, _⟩, y2, y3⟩; exact ⟨y1, y2, y3⟩
      · rintro ⟨y1, y2, y3⟩
        exact ⟨⟨y1, fun hy => x2 (hLo2 y hy x x3 y2.symm fun h => y3 (hs _ _ h))⟩, y2, y3⟩
    have hO2 : ∀ x ∈ O, 2 ≤ #(nb H (S \ Lo) x) := by
      intro x hx
      rw [hOdeg x hx]
      obtain ⟨_, x3, x4⟩ := (hO x).1 hx
      by_contra h
      exact x4 ((hLo x).2 ⟨x3, by omega⟩)
    have hOne : O.Nonempty := by
      refine card_pos.1 ?_
      have := card_le_card hLn
      rcases hg u hu with h | h
      · omega
      · omega
    -- `u` has no missing edge into `O`
    have hmT : mis H (S \ Lo) = #(nb H (S \ Lo) u) + ∑ x ∈ O, #(nb H (S \ Lo) x) :=
      (add_sum_erase (S \ Lo) _ huT).symm
    have hsO : 2 * #O ≤ ∑ x ∈ O, #(nb H (S \ Lo) x) := by
      rw [mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ hO2
    have hfT := hF (S \ Lo) sdiff_subset ⟨u, huT⟩
    have hu0 : #(nb H (S \ Lo) u) = 0 := by omega
    obtain ⟨x, hx, hx1⟩ := hF.low (T := O) ((erase_subset u _).trans sdiff_subset) hOne
    have h2 := hO2 x hx
    have hsub : nb H (S \ Lo) x ⊆ nb H O x := fun y hy => by
      obtain ⟨y1, y2, y3⟩ := mem_nb.1 hy
      refine mem_nb.2 ⟨mem_erase.2 ⟨fun e => ?_, y1⟩, y2, y3⟩
      have : x ∈ nb H (S \ Lo) u :=
        mem_nb.2 ⟨(mem_erase.1 hx).2, (mem_erase.1 hx).1, fun h => y3 (e ▸ hs _ _ h)⟩
      rw [card_eq_zero.1 hu0] at this
      exact absurd this (notMem_empty _)
    have := card_le_card hsub
    omega

/-! ### The induction -/

/-- **Proposition.** If the missing edges form a forest and every vertex has at least two neighbours,
some tour goes round at most twice, unless the forest is a double star or some vertex has exactly two
neighbours. -/
theorem forest (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hN : 0 < N)
    (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x) :
    ∀ (n : ℕ) (S : Finset V), #S = n → 3 ≤ #S → Fo H S → (∀ x ∈ S, #(nb H S x) + 3 ≤ #S) →
      Two H d N S ∨ DSt H S ∨ (6 ≤ #S ∧ ∃ u ∈ S, #(nb H S u) + 3 = #S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn h3 hF hg
  have good : ∀ a, 2 * a + 2 ≤ #S → a ≤ 1 → (∀ x ∈ S, #(nb H S x) ≤ a) → Two H d N S := by
    intro a h1 h2 h4
    obtain ⟨t, t1, t2, t3, t4⟩ := exists_good hc hN hs hi _ S a rfl h1 h4
    exact ⟨t, ⟨t1, t2, t3⟩, t4.trans (Nat.mul_le_mul_right N (by omega))⟩
  by_cases h4 : #S ≤ 4
  · exact Or.inl (good (#S - 3) (by omega) (by omega) fun x hx => by have := hg x hx; omega)
  by_cases h5 : #S = 5
  · by_cases hall : ∀ x ∈ S, #(nb H S x) ≤ 1
    · exact Or.inl (good 1 (by omega) le_rfl hall)
    push Not at hall
    obtain ⟨u, hu, hu2⟩ := hall
    have hgu := hg u hu
    rcases case1 hc hpos hs hF (by omega) hu (by omega) with h | h | h
    · exact Or.inl h
    · exfalso
      obtain ⟨x, v, z, hx, hv, hz, hxv, hxu, hvu, hzx, hzv, hzu, h1, h2, h6, _⟩ := h
      have : ({x, v, u} : Finset V) ⊆ nb H S z := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mem_nb.2 ⟨hx, hzx.symm, fun h => h1 (hs _ _ h)⟩
        · exact mem_nb.2 ⟨hv, hzv.symm, fun h => h2 (hs _ _ h)⟩
        · exact mem_nb.2 ⟨hu, hzu.symm, fun h => h6 (hs _ _ h)⟩
      have h7 := card_le_card this
      have h8 : #({x, v, u} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hxv, hxu]), card_pair hvu]
      have := hg z hz
      omega
    · obtain ⟨x, m, v, z, z', mid, hH, _⟩ := h
      obtain ⟨t, ht, htc⟩ := half hc hN hs hi ⟨_, hH⟩
      refine Or.inl ⟨t, ht, htc.trans (Nat.mul_le_mul_right N (by omega))⟩
  have h6 : 6 ≤ #S := by omega
  by_cases hex3 : ∃ u ∈ S, #(nb H S u) + 3 = #S
  · exact Or.inr (Or.inr ⟨h6, hex3⟩)
  push Not at hex3
  have hg4 : ∀ x ∈ S, #(nb H S x) + 4 ≤ #S := fun x hx => by
    have := hg x hx; have := hex3 x hx; omega
  -- deletion
  have del0 : ∀ z ∈ S, #(nb H S z) ≤ 1 → Two H d N S ∨
      (∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ Stuck H d N S q) ∨ DSt H (S.erase z) ∨
      (7 ≤ #S ∧ ∃ w ∈ S.erase z, #(nb H (S.erase z) w) + 4 = #S) := by
    intro z hz hzl
    have hSz := card_erase_add_one hz
    rcases ih _ (by omega) (S.erase z) rfl (by omega) (hF.mono (erase_subset z S)) (fun x hx => by
      have := hg4 x (mem_erase.1 hx).2
      have := nb_mono (H := H) (erase_subset z S) x
      omega) with ⟨T, hT, hTc⟩ | h | ⟨h1, w, hw, h2⟩
    · rcases del hc hN hs hz hzl h6 hT hTc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, w, hw, by omega⟩))
  by_cases hcase2 : 7 ≤ #S ∧ ∃ u ∈ S, #(nb H S u) + 4 = #S
  · obtain ⟨h7, u, hu, hgu⟩ := hcase2
    by_cases h7' : #S = 7
    · rcases seven hc hpos hs hF h7' hu (by omega) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    -- a leaf of `u`
    obtain ⟨z, hzn, hzl⟩ : ∃ z ∈ nb H S u, #(nb H S z) ≤ 1 := by
      by_contra hno
      push Not at hno
      have hsub : nb H S u ⊆ S.erase u := fun x hx =>
        mem_erase.2 ⟨(mem_nb.1 hx).2.1, (mem_nb.1 hx).1⟩
      have k := mis_indep hs (S := S.erase u) (nb H S u) hsub fun x hx y hy hxy => by
        obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
        obtain ⟨y1, y2, y3⟩ := mem_nb.1 hy
        exact hF.tri hs hu x1 y1 x2.symm y2.symm hxy x3 y3
      have k2 : #(nb H S u) * 1 ≤ ∑ x ∈ nb H S u, #(nb H (S.erase u) x) := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun x hx => ?_
        have := hno x hx
        have := nb_erase (H := H) S x u
        omega
      have k3 := mis_erase hs hu
      have k4 := hF S subset_rfl ⟨u, hu⟩
      omega
    obtain ⟨hzS, hzu, huz⟩ := mem_nb.1 hzn
    have hSz := card_erase_add_one hzS
    have hue : #(nb H S u) ≤ #(nb H (S.erase z) u) + 1 := nb_erase S u z
    have hue' : #(nb H (S.erase z) u) + 1 ≤ #(nb H S u) := by
      have : nb H (S.erase z) u ⊆ (nb H S u).erase z := fun x hx => by
        obtain ⟨x1, x2, x3⟩ := mem_nb.1 hx
        exact mem_erase.2 ⟨(mem_erase.1 x1).1, mem_nb.2 ⟨(mem_erase.1 x1).2, x2, x3⟩⟩
      have h1 := card_le_card this
      have h2 := card_erase_add_one hzn
      omega
    rcases del0 z hzS hzl with h | ⟨q, hq, hqz, hHq, hst⟩ | h | ⟨_, w, hw, hgw⟩
    · exact Or.inl h
    · have : q = u := card_le_one.1 hzl q (mem_nb.2 ⟨hq, hqz, hHq⟩) u
        (mem_nb.2 ⟨hu, hzu.symm, fun e => huz (hs _ _ e)⟩)
      rw [this] at hst
      exact Or.inl (case2 hc hpos hs hF hu hgu hst)
    · right; left
      obtain ⟨a, ha, b, hb, hab, hn, ha3, hb3, _, hcov, _, hlow⟩ :=
        h.struct (hF.mono (erase_subset z S)) hs
      have hm' : ∀ x, #(nb H (S.erase z) x) ≤ #(nb H S x) := nb_mono (erase_subset z S)
      have huab : u = a ∨ u = b := by
        by_contra hcon
        push Not at hcon
        have := hlow u (mem_erase.2 ⟨hzu.symm, hu⟩) hcon.1 hcon.2
        omega
      refine ⟨a, (mem_erase.1 ha).2, b, (mem_erase.1 hb).2, hab, hn, ha3.trans (hm' a),
        hb3.trans (hm' b), fun x hx hxa hxb => ?_⟩
      by_cases hxz : x = z
      · subst hxz
        rcases huab with rfl | rfl
        · exact Or.inl huz
        · exact Or.inr huz
      · rcases hcov x (mem_erase.2 ⟨hxz, hx⟩) hxa hxb with h | h
        · exact Or.inl h.1
        · exact Or.inr h.2
    · obtain ⟨hwz, hwS⟩ := mem_erase.1 hw
      have huw : u ≠ w := by rintro rfl; omega
      have hm' := nb_mono (H := H) (erase_subset z S) w
      obtain ⟨p1, p2⟩ := hF.pair hs hu hwS huw
      obtain ⟨p3, p4, _⟩ := p2 (by omega)
      exact Or.inr (Or.inl ⟨u, hu, w, hwS, huw, p3, by omega, by omega, p4⟩)
  -- case 3
  have hg5 : ∀ x ∈ S, #(nb H S x) + 5 ≤ #S ∨ #S = 6 ∧ #(nb H S x) ≤ 2 := fun x hx => by
    have := hg4 x hx
    by_cases h : #S = 6
    · exact Or.inr ⟨h, by omega⟩
    · left
      by_contra hcon
      exact hcase2 ⟨by omega, x, hx, by omega⟩
  have hdel : ∀ z ∈ S, #(nb H S z) ≤ 1 → Two H d N S ∨
      (∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ Stuck H d N S q) ∨ DSt H (S.erase z) := by
    intro z hz hzl
    rcases del0 z hz hzl with h | h | h | ⟨h7, w, hw, hgw⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      have := nb_mono (H := H) (erase_subset z S) w
      rcases hg5 w (mem_erase.1 hw).2 with h | h <;> omega
  by_cases hfree : ∃ z ∈ S, #(nb H S z) ≤ 1 ∧
      ∀ q ∈ S, q ≠ z → ¬ H z q → ¬ (#S ≤ 2 * #(nb H S q) + 1)
  · obtain ⟨z, hz, hzl, hzq⟩ := hfree
    rcases hdel z hz hzl with h | ⟨q, hq, hqz, hHq, hst⟩ | h
    · exact Or.inl h
    · exact absurd (hst.half hs hq) (hzq q hq hqz hHq)
    · rcases free_star hc hpos hs hi hF h6 hdel hz hzl h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · push Not at hfree
    rcases no_free hc hpos hs hF h6 hg5 hdel hfree with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end TourSuperclass.Winding
