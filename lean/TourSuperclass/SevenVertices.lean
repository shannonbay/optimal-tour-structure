import TourSuperclass.Seven

/-!
The finite check of `Seven.lean`, stated for graphs.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

open Seven

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]
  {S : Finset V}

/-- Number of missing pairs in a list. -/
def pcount (H : V → V → Prop) [DecidableRel H] : List V → ℕ
  | [] => 0
  | x :: l => l.countP (fun y => !decide (H x y)) + pcount H l

lemma mis_list (hs : ∀ x y, H x y → H y x) : ∀ l : List V, l.Nodup →
    mis H l.toFinset = 2 * pcount H l := by
  intro l
  induction l with
  | nil => intro _; simp [mis, pcount]
  | cons x l ih =>
    intro hn
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hn
    have h1 := mis_erase hs (S := (x :: l).toFinset) (x := x) (by simp)
    have e : (x :: l).toFinset.erase x = l.toFinset := by
      rw [List.toFinset_cons, erase_insert (by simpa using hx)]
    have h2 : #(nb H (x :: l).toFinset x) = l.countP (fun y => !decide (H x y)) := by
      rw [countP_eq hl]
      congr 1
      ext y
      simp only [nb, mem_filter, List.toFinset_cons, mem_insert, List.mem_toFinset,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨rfl | h, h2, h3⟩
        · exact absurd rfl h2
        · exact ⟨h, h3⟩
      · rintro ⟨h, h3⟩
        exact ⟨Or.inr h, fun e => hx (e ▸ h), h3⟩
    rw [e, ih hl, h2] at h1
    simp only [pcount]
    omega

lemma arcs_map {α : Type*} (f : α → V) (x : α) (l : List α) (y : α) :
    arcs (f x) (l.map f) (f y) = (arcs x l y).map (Prod.map f f) := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih => simp [arcs, ih]

/-- Enough hubs. -/
lemma dst_of_cover {u w : V} (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) (h : ¬ H u w)
    (hs : ∀ x y, H x y → H y x) (hcov : ∀ x ∈ S, x ≠ u → x ≠ w → ¬ H u x ∨ ¬ H w x) :
    #S ≤ #(nb H S u) + #(nb H S w) := by
  have : S ⊆ nb H S u ∪ nb H S w := by
    intro x hx
    by_cases h1 : x = u
    · subst h1; exact mem_union_right _ (mem_nb.2 ⟨hx, huw, fun h' => h (hs _ _ h')⟩)
    by_cases h2 : x = w
    · subst h2; exact mem_union_left _ (mem_nb.2 ⟨hx, h1, h⟩)
    rcases hcov x hx h1 h2 with h3 | h3
    · exact mem_union_left _ (mem_nb.2 ⟨hx, h1, h3⟩)
    · exact mem_union_right _ (mem_nb.2 ⟨hx, h2, h3⟩)
  exact (card_le_card this).trans (card_union_le _ _)

lemma subs_sublist {α : Type*} : ∀ (k : ℕ) (l T : List α), T ∈ subs k l → T.Sublist l := by
  intro k l
  induction l generalizing k with
  | nil =>
    intro T hT
    cases k <;> simp [subs] at hT <;> subst hT <;> simp
  | cons a l ih =>
    intro T hT
    cases k with
    | zero => simp [subs] at hT; subst hT; simp
    | succ k =>
      simp only [subs, List.mem_append, List.mem_map] at hT
      rcases hT with h | ⟨T', h, rfl⟩
      · exact (ih _ _ h).cons a
      · exact (ih _ _ h).cons_cons a

/-- Seven vertices, one with exactly three missing edges. -/
lemma seven (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hF : Fo H S) (hS : #S = 7) {u : V} (hu : u ∈ S) (hg : #(nb H S u) = 3) :
    Two H d N S ∨ DSt H S := by
  obtain ⟨L, hL, hLm⟩ := exists_sorted hc hpos u (S.erase u)
  have hLS : L.toFinset = S.erase u := by ext x; rw [List.mem_toFinset, hLm]
  have hLn := hL.nodup
  have hLl : L.length = 6 := by
    have := card_erase_add_one hu
    rw [← List.toFinset_card_of_nodup hLn, hLS]; omega
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, rfl⟩ : ∃ x₁ x₂ x₃ x₄ x₅ x₆, L = [x₁, x₂, x₃, x₄, x₅, x₆] := by
    match L, hLl with
    | [a, b, c, e, f, g], _ => exact ⟨a, b, c, e, f, g, rfl⟩
  let f : ℕ → V := fun i => [u, x₁, x₂, x₃, x₄, x₅, x₆].getD i u
  have hLf : [x₁, x₂, x₃, x₄, x₅, x₆] = r6.map f := rfl
  have huL : u ∉ [x₁, x₂, x₃, x₄, x₅, x₆] := fun h => (mem_erase.1 ((hLm u).1 h)).1 rfl
  have hfn : ([0, 1, 2, 3, 4, 5, 6].map f).Nodup := List.nodup_cons.2 ⟨huL, hLn⟩
  have hinj : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6], a ≠ b → f a ≠ f b :=
    fun a ha b hb hab e => hab (List.inj_on_of_nodup_map hfn ha hb e)
  have hfS : ∀ a ∈ r6, f a ∈ S ∧ f a ≠ u := fun a ha => by
    have := (hLm (f a)).1 (by rw [hLf]; exact List.mem_map_of_mem ha)
    exact ⟨(mem_erase.1 this).2, (mem_erase.1 this).1⟩
  have hfS' : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6], f a ∈ S := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | h
    · exact hu
    · exact (hfS a h).1
  let A := r6.filter fun i => !decide (H u (f i))
  let E := (cand A).filter fun p => !decide (H (f p.1) (f p.2))
  have hAm : ∀ a, a ∈ A ↔ a ∈ r6 ∧ ¬ H u (f a) := fun a => by
    simp only [A, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have hEm : ∀ p, p ∈ E ↔ p ∈ cand A ∧ ¬ H (f p.1) (f p.2) := fun p => by
    simp only [E, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have hAl : A.length = 3 := by
    have h1 : A.length = [x₁, x₂, x₃, x₄, x₅, x₆].countP (fun x => !decide (H u x)) := by
      rw [hLf, List.countP_map, List.countP_eq_length_filter]; rfl
    rw [h1, countP_eq hLn, ← hg]
    congr 1
    ext x
    rw [mem_filter, hLS, mem_erase, mem_nb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    tauto
  have hEl : E.length ≤ 3 := by
    have h1 : E.length ≤ (prs.filter fun p => !decide (H (f p.1) (f p.2))).length :=
      (List.Sublist.filter _ List.filter_sublist).length_le
    have h2 : (prs.filter fun p => !decide (H (f p.1) (f p.2))).length =
        pcount H [x₁, x₂, x₃, x₄, x₅, x₆] := by
      rw [← List.countP_eq_length_filter]
      simp only [prs, List.countP_cons, List.countP_nil, pcount, f, List.getD_cons_succ,
        List.getD_cons_zero]
      ring
    have h3 := mis_list hs _ hLn
    have h4 := mis_erase hs hu
    have h5 := hF S subset_rfl ⟨u, hu⟩
    rw [hLS] at h3
    omega
  have hok : ok A E = true := by
    have h1 := List.all_eq_true.1 all_ok A (mem_subs List.filter_sublist 3 hAl.le)
    rw [hAl] at h1
    exact List.all_eq_true.1 h1 E (mem_subs List.filter_sublist 3 hEl)
  -- missing pairs and the list
  have hin : ∀ p ∈ miss0 A E, ¬ H (f p.1) (f p.2) := by
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact ((hAm a).1 ha).2
    · exact ((hEm p).1 h).2
  have hr6 : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6], a ≠ 0 → a ∈ r6 := by decide
  have hout : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6], a < b →
      ¬ H (f a) (f b) → (a, b) ∈ miss0 A E := by
    intro a ha b hb hab hH
    have hb' : b ∈ r6 := hr6 b hb (by omega)
    by_cases ha0 : a = 0
    · subst ha0
      exact List.mem_append_left _ (List.mem_map.2 ⟨b, (hAm b).2 ⟨hb', hH⟩, rfl⟩)
    · have ha' : a ∈ r6 := hr6 a ha ha0
      refine List.mem_append_right _ ((hEm _).2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, hH⟩)
      · have : ∀ a ∈ r6, ∀ b ∈ r6, a < b → (a, b) ∈ prs := by decide
        exact this a ha' b hb' hab
      · rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true]
        rintro ⟨h1, h2⟩
        have h1 : a ∈ A := List.contains_iff_mem.1 h1
        have h2 : b ∈ A := List.contains_iff_mem.1 h2
        exact hH (hF.tri hs hu (hfS a ha').1 (hfS b hb').1 (hfS a ha').2.symm (hfS b hb').2.symm
          (hinj a ha b hb (by omega)) ((hAm a).1 h1).2 ((hAm b).1 h2).2)
  have hout2 : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6], a ≠ b →
      ¬ H (f a) (f b) → sort2 (a, b) ∈ miss0 A E := by
    intro a ha b hb hab hH
    rcases lt_or_gt_of_ne hab with h | h
    · have e : sort2 (a, b) = (a, b) := by simp [sort2, h.le]
      rw [e]; exact hout a ha b hb h hH
    · have e : sort2 (a, b) = (b, a) := by simp [sort2, h.le]
      rw [e]; exact hout b hb a ha h fun h' => hH (hs _ _ h')
  have hin2 : ∀ a b, sort2 (a, b) ∈ miss0 A E → ¬ H (f a) (f b) := by
    intro a b hab hH
    rcases le_total a b with h | h
    · have e : sort2 (a, b) = (a, b) := by simp [sort2, h]
      rw [e] at hab; exact hin _ hab hH
    · have e : sort2 (a, b) = (b, a) := by simp [sort2, h]
      rw [e] at hab; exact hin _ hab (hs _ _ hH)
  unfold ok at hok
  rw [Bool.or_eq_true, Bool.or_eq_true] at hok
  rcases hok with (hok | hok) | hok
  · -- a tour
    left
    obtain ⟨⟨m, b⟩, htab, hland⟩ := List.any_eq_true.1 hok
    have hb : tourMask m = b := Nat.eq_of_beq_eq_true (List.all_eq_true.1 tab_ok _ htab)
    have hland' : b &&& mask (miss0 A E) = 0 := Nat.eq_of_beq_eq_true hland
    have hperm : (order m).Perm r6 := List.filter_append_perm _ _
    have hsub : ∀ p : ℕ → Bool, ((r6.filter p).map f).Sublist [x₁, x₂, x₃, x₄, x₅, x₆] :=
      fun p => by rw [hLf]; exact List.Sublist.map f List.filter_sublist
    refine mk2 hc hpos hu hLn hLm (srt_sub hL (hsub fun i => m.testBit i))
      (srt_sub hL (hsub fun i => !m.testBit i)) ?_ ?_
    · rw [← List.map_append, hLf]
      exact hperm.map f
    · rw [← List.map_append]
      refine cyc_iff.1 ?_
      show ∀ p ∈ arcs (f 0) ((order m).map f) (f 0), H p.1 p.2
      rw [arcs_map]
      intro p hp
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := List.mem_map.1 hp
      have hn : (0 :: order m).Nodup := by
        rw [(hperm.cons 0).nodup_iff]; decide
      have hmem : ∀ i ∈ 0 :: order m, i ∈ [0, 1, 2, 3, 4, 5, 6] := fun i hi =>
        (hperm.cons 0).mem_iff.1 hi
      have hol : (order m).length = 6 := by rw [hperm.length_eq]; rfl
      obtain ⟨rest, hrot⟩ := arc_rot (t := 0 :: order m) (by simp [hol]) (u := a) (u' := c) hac
      have hn' := hrot.perm.nodup_iff.1 hn
      have hne : a ≠ c := by
        rintro rfl; simp at hn'
      show H (f a) (f c)
      by_contra hH
      have h1 := testBit_mask (hout2 a (hmem a (hrot.perm.mem_iff.2 (by simp))) c
        (hmem c (hrot.perm.mem_iff.2 (by simp))) hne hH)
      have h2 : (tourMask m).testBit (code (sort2 (a, c))) = true :=
        testBit_mask (List.mem_map.2 ⟨(a, c), hac, rfl⟩)
      have h3 := congrArg (fun k => k.testBit (code (sort2 (a, c)))) hland'
      simp only [Nat.testBit_and, Nat.zero_testBit] at h3
      rw [← hb, h1, h2] at h3
      simp at h3
  · -- a double star
    right
    obtain ⟨w, hw, hcov⟩ := List.any_eq_true.1 hok
    rw [Bool.and_eq_true] at hcov
    obtain ⟨hwA, hall⟩ := hcov
    have hwA' : w ∈ A := List.contains_iff_mem.1 hwA
    have hwH := ((hAm w).1 hwA').2
    have hcov : ∀ x ∈ S, x ≠ u → x ≠ f w → ¬ H u x ∨ ¬ H (f w) x := by
      intro x hx hxu hxw
      have hxL := (hLm x).2 (mem_erase.2 ⟨hxu, hx⟩)
      rw [hLf] at hxL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hxL
      have h1 := List.all_eq_true.1 hall i hi
      rw [Bool.or_eq_true, Bool.or_eq_true] at h1
      rcases h1 with (h1 | h1) | h1
      · exact absurd (by rw [eq_of_beq h1]) hxw
      · exact Or.inl ((hAm i).1 (List.contains_iff_mem.1 h1)).2
      · exact Or.inr fun hH =>
          hin2 i w (List.mem_append_right _ (List.contains_iff_mem.1 h1)) (hs _ _ hH)
    have hfw := hfS w hw
    have := dst_of_cover hu hfw.1 hfw.2.symm hwH hs hcov
    exact ⟨u, hu, f w, hfw.1, hfw.2.symm, hwH, by omega, by omega, hcov⟩
  · -- a cycle of missing edges
    exfalso
    obtain ⟨T, hTmem, hT⟩ := List.any_eq_true.1 hok
    rw [Bool.and_eq_true] at hT
    obtain ⟨hT1, hT2⟩ := hT
    have hTsub := subs_sublist 7 _ T hTmem
    have hTm : ∀ i ∈ T, i ∈ [0, 1, 2, 3, 4, 5, 6] := fun i hi => hTsub.subset hi
    have hTn : T.Nodup := hTsub.nodup (by decide)
    obtain ⟨y, hy, hlow⟩ := hF.low (T := (T.map f).toFinset) (fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
        exact hfS' i (hTm i hi)) (by
        cases T with
        | nil => simp at hT1
        | cons a l => exact ⟨f a, by simp⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.1 hT2 i hi)
    have hFn := hTn.filter fun j => i != j && (miss0 A E).contains (sort2 (i, j))
    have ex : ∀ j, j ∈ T.filter (fun j => i != j && (miss0 A E).contains (sort2 (i, j))) →
        j ∈ T ∧ i ≠ j ∧ ¬ H (f i) (f j) := fun j hj => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
      rw [Bool.and_eq_true] at h2
      exact ⟨h1, by simpa using h2.1, hin2 i j (List.contains_iff_mem.1 h2.2)⟩
    generalize T.filter (fun j => i != j && (miss0 A E).contains (sort2 (i, j))) = M at *
    match M, hFn, h2, ex with
    | a :: b :: l, hn, _, ex =>
      have hab : a ≠ b := by
        rintro rfl
        simp at hn
      obtain ⟨j1, j2, j3⟩ := ex a (by simp)
      obtain ⟨k1, k2, k3⟩ := ex b (by simp)
      have : 2 ≤ #(nb H (T.map f).toFinset (f i)) :=
        two_nb (b := f a) (c := f b) (List.mem_toFinset.2 (List.mem_map_of_mem j1))
          (List.mem_toFinset.2 (List.mem_map_of_mem k1)) (hinj a (hTm a j1) b (hTm b k1) hab)
          (hinj a (hTm a j1) i (hTm i hi) j2.symm) (hinj b (hTm b k1) i (hTm i hi) k2.symm) j3 k3
      omega

end TourSuperclass.Winding
