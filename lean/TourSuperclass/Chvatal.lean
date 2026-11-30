import TourSuperclass.Insertion

/-!
Counting missing edges, and Chvátal's theorem (with and without a prescribed edge), for
section 3 of `open/tour_blocking/TOUR_BLOCKING.md`.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]

/-- Twice the number of missing edges inside `S`. -/
def mis (H : V → V → Prop) [DecidableRel H] (S : Finset V) : ℕ := ∑ x ∈ S, #(nb H S x)

lemma nb_mono {S T : Finset V} (h : S ⊆ T) (x : V) : #(nb H S x) ≤ #(nb H T x) :=
  card_le_card (filter_subset_filter _ h)

lemma mis_mono {S T : Finset V} (h : S ⊆ T) : mis H S ≤ mis H T :=
  (sum_le_sum fun x _ => nb_mono h x).trans (sum_le_sum_of_subset h)

lemma nb_erase (S : Finset V) (x y : V) :
    #(nb H S x) ≤ #(nb H (S.erase y) x) + 1 := by
  have : nb H (S.erase y) x = (nb H S x).erase y := by
    ext z; simp only [nb, mem_filter, mem_erase]; tauto
  rw [this]
  have := pred_card_le_card_erase (s := nb H S x) (a := y)
  omega

lemma mis_erase (hs : ∀ x y, H x y → H y x) {S : Finset V} {x : V} (hx : x ∈ S) :
    mis H (S.erase x) + 2 * #(nb H S x) = mis H S := by
  have h1 : mis H S = #(nb H S x) + ∑ y ∈ S.erase x, #(nb H S y) :=
    (add_sum_erase S _ hx).symm
  have h2 : ∀ y ∈ S.erase x, #(nb H S y) = #(nb H (S.erase x) y) + if H x y then 0 else 1 := by
    intro y hy
    have he : nb H (S.erase x) y = (nb H S y).erase x := by
      ext z; simp only [nb, mem_filter, mem_erase]; tauto
    rw [he]
    split_ifs with h
    · rw [erase_eq_of_notMem, add_zero]
      exact fun hm => (mem_filter.1 hm).2.2 (hs _ _ h)
    · exact (card_erase_add_one
        (mem_filter.2 ⟨hx, (ne_of_mem_erase hy).symm, fun h' => h (hs _ _ h')⟩)).symm
  have h3 : ∑ y ∈ S.erase x, (if H x y then 0 else 1) = #(nb H S x) := by
    rw [nb, card_filter, ← add_sum_erase S _ hx]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
    refine sum_congr rfl fun y hy => ?_
    have := ne_of_mem_erase hy
    by_cases h : H x y <;> simp [h, this]
  rw [h1, sum_congr rfl h2, sum_add_distrib, h3, mis]
  ring

/-- Removing `I`, each of whose vertices has at least `c` non-neighbours. -/
lemma mis_sdiff (hs : ∀ x y, H x y → H y x) {S : Finset V} {c : ℕ} (I : Finset V) (hI : I ⊆ S)
    (h : ∀ x ∈ I, c ≤ #(nb H S x)) :
    (mis H (S \ I) : ℤ) + 2 * #I * c ≤ mis H S + #I * (#I - 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have h1 := ih (fun x hx => hI (mem_insert_of_mem hx)) fun x hx => h x (mem_insert_of_mem hx)
    have haS : a ∈ S \ I := mem_sdiff.2 ⟨hI (mem_insert_self a I), ha⟩
    have h2 := mis_erase hs haS
    have e : S \ insert a I = (S \ I).erase a := by ext z; simp; tauto
    have h3 : #(nb H S a) ≤ #(nb H (S \ I) a) + #I := by
      have : nb H S a ⊆ nb H (S \ I) a ∪ I := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        by_cases hzI : z ∈ I
        · exact mem_union_right _ hzI
        · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hz1, hzI⟩, hz2⟩)
      exact (card_le_card this).trans (card_union_le _ _)
    have h4 := h a (mem_insert_self a I)
    rw [e, card_insert_of_notMem ha]
    push_cast
    have h2' : (mis H ((S \ I).erase a) : ℤ) + 2 * #(nb H (S \ I) a) = mis H (S \ I) := by
      exact_mod_cast h2
    have h5 : (c : ℤ) ≤ #(nb H (S \ I) a) + #I := by exact_mod_cast h4.trans h3
    nlinarith

/-- Reversal of a cyclic list. -/
lemma reverse_cycle (hs : ∀ x y, H x y → H y x) (t : List V) (hc : Cyc H t) :
    ∃ t' : List V, t.Perm t' ∧ Cyc H t' ∧ (carcs t').Perm ((carcs t).map Prod.swap) := by
  cases t with
  | nil => exact ⟨[], .refl _, hc, by simp [carcs]⟩
  | cons x l =>
    have e : (carcs (x :: l.reverse)).Perm ((carcs (x :: l)).map Prod.swap) := by
      simp only [carcs, arcs_reverse]
      exact List.reverse_perm _
    refine ⟨x :: l.reverse, (List.reverse_perm l).symm.cons x, fun p hp => ?_, e⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (e.mem_iff.1 hp)
    exact hs _ _ (hc q hq)

/-- Exchange the steps `u → u'` and `p → q`, reversing what lies between. -/
lemma crossover {u u' : V} {rest : List V} (hs : ∀ x y, H x y → H y x)
    (hin : ∀ e ∈ arcs u' rest u, H e.1 e.2) (hbad : ¬ H u u')
    {p q : V} (hpq : (p, q) ∈ arcs u' rest u) (hp : H p u) (hq : H q u') :
    ∃ t : List V, (u :: u' :: rest).Perm t ∧ Cyc H t ∧
      ∀ e ∈ arcs u' rest u, e ≠ (p, q) → e ∈ carcs t ∨ e.swap ∈ carcs t := by
  obtain ⟨A, B, e⟩ := mem_arcs_split hpq
  obtain ⟨A', rfl⟩ : ∃ A', A = u' :: A' := by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact absurd (hs _ _ (e.1 ▸ hp)) hbad
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ⟨A, by rw [e.1]⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = B' ++ [u] := by
    rcases List.eq_nil_or_concat B with rfl | ⟨B', b, rfl⟩
    · have e' : u' :: rest ++ [u] = (u' :: A' ++ [p]) ++ [q] := by simpa using e
      have := (List.append_inj' e' rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact absurd (this ▸ hq) hbad
    · have e' : u' :: rest ++ [u] = (u' :: A' ++ p :: q :: B') ++ [b] := by simpa using e
      have := (List.append_inj' e' rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨B', by rw [this]; simp⟩
  obtain rfl : rest = A' ++ p :: q :: B' := by
    have e' : u' :: rest ++ [u] = (u' :: (A' ++ p :: q :: B')) ++ [u] := by simpa using e
    simpa using (List.append_inj' e' rfl).1
  have hrev : arcs p A'.reverse u' = ((arcs u' A' p).map Prod.swap).reverse := arcs_reverse _ _ _
  have harcs : ∀ e, e ∈ carcs (p :: (A'.reverse ++ u' :: (q :: (B' ++ [u])))) ↔
      (e ∈ (arcs u' A' p).map Prod.swap ∨ e = (u', q) ∨ e ∈ arcs q B' u ∨ e = (u, p)) := by
    intro e
    simp only [carcs, arcs_append, arcs, hrev, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false]
  have hold : ∀ e, e ∈ arcs u' (A' ++ p :: q :: B') u ↔
      (e ∈ arcs u' A' p ∨ e = (p, q) ∨ e ∈ arcs q B' u) := by
    intro e
    simp only [arcs_append, arcs, List.mem_append, List.mem_cons]
  refine ⟨p :: (A'.reverse ++ u' :: (q :: (B' ++ [u]))), ?_, fun e he => ?_, fun e he hne => ?_⟩
  · refine List.perm_iff_count.2 fun z => ?_
    simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]
    ring
  · rcases (harcs e).1 he with h | rfl | h | rfl
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      exact hs _ _ (hin f ((hold f).2 (Or.inl hf)))
    · exact hs _ _ hq
    · exact hin e ((hold e).2 (Or.inr (Or.inr h)))
    · exact hs _ _ hp
  · rcases (hold e).1 he with h | h | h
    · exact Or.inr ((harcs _).2 (Or.inl (List.mem_map_of_mem h)))
    · exact absurd h hne
    · exact Or.inl ((harcs _).2 (Or.inr (Or.inr (Or.inl h))))

/-- A Hamiltonian cycle of `H[S]`, using the pair `a, z` unless `r = 0`. -/
def Ham (H : V → V → Prop) (S : Finset V) (r : ℕ) (a z : V) : Prop :=
  ∃ t : List V, t.Nodup ∧ t.toFinset = S ∧ Cyc H t ∧ (r = 0 ∨ (a, z) ∈ carcs t ∨ (z, a) ∈ carcs t)

lemma countP_le_nb {S : Finset V} {l : List V} (hl : l.Nodup) (hS : ∀ z ∈ l, z ∈ S) {x : V}
    (hx : x ∉ l) (hs : ∀ x y, H x y → H y x) :
    l.countP (fun z => !decide (H z x)) ≤ #(nb H S x) := by
  rw [countP_eq hl]
  refine card_le_card fun z hz => ?_
  simp only [mem_filter, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at hz
  refine mem_filter.2 ⟨hS z hz.1, ?_, fun h => hz.2 (hs _ _ h)⟩
  rintro rfl
  exact hx hz.1

/-- Bondy–Chvátal: joining a pair with large degree sum creates no new Hamiltonian cycle. -/
lemma unjoin (hs : ∀ x y, H x y → H y x) {S : Finset V} {r : ℕ} {a z u w : V}
    (haz : r = 0 ∨ H a z) (hS : 3 ≤ #S) (huw : u ≠ w) (hn : ¬ H u w)
    (hsum : #(nb H S u) + #(nb H S w) + r + 1 < #S)
    (h : Ham (fun x y => H x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)) S r a z) : Ham H S r a z := by
  obtain ⟨t, htn, htS, htc, htf⟩ := h
  have hlen : t.length = #S := by rw [← htS, List.toFinset_card_of_nodup htn]
  by_cases hcyc : Cyc H t
  · exact ⟨t, htn, htS, hcyc, htf⟩
  -- orient the cycle so that it contains the step `u → w`
  obtain ⟨t, htn, htS, htc, htf, hstep, hlen⟩ : ∃ t : List V, t.Nodup ∧ t.toFinset = S ∧
      Cyc (fun x y => H x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)) t ∧
      (r = 0 ∨ (a, z) ∈ carcs t ∨ (z, a) ∈ carcs t) ∧ (u, w) ∈ carcs t ∧ t.length = #S := by
    unfold Cyc at hcyc
    push Not at hcyc
    obtain ⟨⟨x, y⟩, hp, hbad⟩ := hcyc
    rcases htc _ hp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hbad
    · simp only at h1 h2; subst h1 h2
      exact ⟨t, htn, htS, htc, htf, hp, hlen⟩
    · simp only at h1 h2; subst h1 h2
      obtain ⟨t', p1, p2, p3⟩ := reverse_cycle
        (H := fun a b => H a b ∨ (a = y ∧ b = x) ∨ (a = x ∧ b = y))
        (fun a b h => by rcases h with h | h | h
                         · exact Or.inl (hs _ _ h)
                         · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
                         · exact Or.inr (Or.inl ⟨h.2, h.1⟩)) t htc
      have hm : ∀ a b, (a, b) ∈ carcs t → (b, a) ∈ carcs t' := fun a b h =>
        p3.mem_iff.2 (List.mem_map.2 ⟨(a, b), h, rfl⟩)
      refine ⟨t', p1.nodup_iff.1 htn, ?_, p2, ?_, hm _ _ hp, by rw [← p1.length_eq, hlen]⟩
      · rw [← htS]; exact (List.toFinset_eq_of_perm _ _ p1).symm
      · rcases htf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (hm _ _ h))
        · exact Or.inr (Or.inl (hm _ _ h))
  obtain ⟨rest, hrot⟩ := arc_rot (by omega) hstep
  have hn' := hrot.perm.nodup_iff.1 htn
  have hmem : ∀ x, x ∈ u :: w :: rest ↔ x ∈ S := fun x => by
    rw [← hrot.perm.mem_iff, ← htS, List.mem_toFinset]
  have hl' : rest.length + 2 = #S := by
    rw [← hlen, hrot.perm.length_eq]; simp
  have hn2 := hn'
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn2
  obtain ⟨⟨_, hur⟩, hwr, hrn⟩ := hn2
  have hwn : (w :: rest).Nodup := List.nodup_cons.2 ⟨hwr, hrn⟩
  have hun : (rest ++ [u]).Nodup := by
    rw [(List.perm_append_singleton u rest).nodup_iff]
    exact List.nodup_cons.2 ⟨hur, hrn⟩
  have hin : ∀ e ∈ arcs w rest u, H e.1 e.2 := by
    rintro ⟨x, y⟩ he
    have hx : x ∈ w :: rest := by
      rw [← map_fst_arcs w rest u]; exact List.mem_map.2 ⟨_, he, rfl⟩
    rcases (hrot.cyc htc) (x, y) (by simp [carcs, arcs, he]) with h | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h
    · simp only at h1
      rw [h1] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact absurd h huw
      · exact absurd h hur
    · simp only at h1 h2
      rw [h1, h2] at he
      -- the step `w → u` would close the cycle at once
      exfalso
      cases rest with
      | nil => simp at hl'; omega
      | cons c rest =>
        have : u ≠ c := fun h => hur (by simp [h])
        simp only [arcs, List.mem_cons, Prod.mk.injEq] at he
        rcases he with ⟨_, h⟩ | he
        · exact this h
        · have : w ∈ c :: rest := by
            rw [← map_fst_arcs c rest u]; exact List.mem_map.2 ⟨_, he, rfl⟩
          exact hwr this
  -- the forced step
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : V × V, r = 0 ∨
      (e₀ ∈ arcs w rest u ∧ (e₀ = (a, z) ∨ e₀ = (z, a))) := by
    rcases haz with h | haz
    · exact ⟨(u, u), Or.inl h⟩
    rcases htf with h | h | h
    · exact ⟨(u, u), Or.inl h⟩
    · have : (a, z) ∈ carcs (u :: w :: rest) := hrot.carcs.mem_iff.1 h
      simp only [carcs, arcs, List.mem_cons, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | h
      · exact absurd haz hn
      · exact ⟨(a, z), Or.inr ⟨h, Or.inl rfl⟩⟩
    · have : (z, a) ∈ carcs (u :: w :: rest) := hrot.carcs.mem_iff.1 h
      simp only [carcs, arcs, List.mem_cons, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | h
      · exact absurd (hs _ _ haz) hn
      · exact ⟨(z, a), Or.inr ⟨h, Or.inr rfl⟩⟩
  have hex : ∃ e ∈ arcs w rest u, H e.1 u ∧ (r = 0 ∨ e.1 ≠ e₀.1) ∧ H e.2 w := by
    by_contra hno
    have hcount := count_arcs (x := w) (l := rest) (y := u)
      (fun x => decide (H x u) && decide (r = 0 ∨ x ≠ e₀.1)) (fun x => decide (H x w))
      (fun p hp h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hno ⟨p, hp, h.1.1, h.1.2, h.2⟩)
    have b1 : (w :: rest).countP (fun x => !decide (H x u)) ≤ #(nb H S u) :=
      countP_le_nb hwn (fun x hx => (hmem x).1 (List.mem_cons_of_mem _ hx))
        (by simp only [List.mem_cons, not_or]; exact ⟨huw, hur⟩) hs
    have b2 : (rest ++ [u]).countP (fun x => !decide (H x w)) ≤ #(nb H S w) :=
      countP_le_nb hun (fun x hx => (hmem x).1 (by
        rcases List.mem_append.1 hx with h | h
        · simp [h]
        · simp [List.mem_singleton.1 h]))
        (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hwr, huw.symm⟩) hs
    have b3 : (w :: rest).countP (fun x => !decide (r = 0 ∨ x ≠ e₀.1)) ≤ r := by
      by_cases h0 : r = 0
      · rw [h0]; simp
      · refine le_trans ?_ (Nat.one_le_iff_ne_zero.2 h0)
        refine le_trans (List.countP_mono_left (q := fun x => x == e₀.1) fun x _ hx => ?_)
          (List.nodup_iff_count_le_one.1 hwn e₀.1)
        simp only [h0, false_or, ne_eq, not_not, Bool.not_eq_true', decide_eq_false_iff_not] at hx
        simp [hx]
    have e1 : ∀ (A B : V → Bool) (l : List V), l.length ≤
        l.countP (fun x => A x && B x) + l.countP (fun x => !A x) + l.countP (fun x => !B x) := by
      intro A B l
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.countP_cons, List.length_cons]
        cases A c <;> cases B c <;> simp only [Bool.and_true, Bool.and_false, Bool.not_true,
          Bool.not_false, ite_true, Bool.false_eq_true, ite_false] <;> omega
    have e2 := e1 (fun x => decide (H x u)) (fun x => decide (r = 0 ∨ x ≠ e₀.1)) (w :: rest)
    rw [List.length_cons] at e2
    omega
  obtain ⟨⟨p, q⟩, hpq, h1, h2, h3⟩ := hex
  obtain ⟨t', p1, p2, p3⟩ := crossover hs hin hn hpq h1 h3
  refine ⟨t', p1.nodup_iff.1 hn', ?_, p2, ?_⟩
  · rw [← htS]; exact (List.toFinset_eq_of_perm _ _ (hrot.perm.trans p1)).symm
  · rcases he₀ with h | ⟨he, hor⟩
    · exact Or.inl h
    rcases h2 with h | h2
    · exact Or.inl h
    have := p3 e₀ he (fun h => h2 (by rw [h]))
    rcases hor with rfl | rfl
    · exact Or.inr this
    · exact Or.inr this.symm

/-- Chvátal's theorem (`r = 0`) and its version with a prescribed edge (`r = 1`). -/
theorem chvatal (r : ℕ) (a z : V) (S : Finset V) (hS : r + 3 ≤ #S)
    (haS : a ∈ S) (hzS : z ∈ S) (haz : a ≠ z) :
    ∀ (k : ℕ) (H : V → V → Prop) [DecidableRel H], (∀ x y, H x y → H y x) → mis H S = k →
      (r = 0 ∨ H a z) → ¬ Ham H S r a z →
      ∃ I ⊆ S, 1 ≤ #I ∧ 2 * #I + r < #S ∧ ∀ x ∈ I, #S ≤ #(nb H S x) + #I + r + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro H _ hs hk hf hno
  -- a non-adjacent pair with the largest degree sum
  let P : Finset (V × V) := {e ∈ S ×ˢ S | e.1 ≠ e.2 ∧ ¬ H e.1 e.2}
  by_cases hP : P = ∅
  · exfalso
    apply hno
    have hall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H x y := fun x hx y hy hxy => by
      by_contra h
      have : (x, y) ∈ P := mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy, h⟩
      rw [hP] at this
      exact absurd this (notMem_empty _)
    let l := ((S.erase a).erase z).toList
    have hl : ∀ x, x ∈ l ↔ x ≠ z ∧ x ≠ a ∧ x ∈ S := fun x => by simp [l]
    have hln : l.Nodup := nodup_toList _
    have hnd : (a :: z :: l).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or, hl]
      exact ⟨⟨haz, fun h => h.2.1 rfl⟩, fun h => h.1 rfl, hln⟩
    have hm : ∀ x, x ∈ a :: z :: l ↔ x ∈ S := by
      intro x
      simp only [List.mem_cons, hl]
      constructor
      · rintro (rfl | rfl | h)
        · exact haS
        · exact hzS
        · exact h.2.2
      · intro h
        by_cases h1 : x = a
        · exact Or.inl h1
        by_cases h2 : x = z
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, h⟩)
    refine ⟨a :: z :: l, hnd, ?_, ?_, Or.inr (Or.inl (by simp [carcs, arcs]))⟩
    · ext x; rw [List.mem_toFinset, hm]
    · rintro ⟨x, y⟩ he
      obtain ⟨rest, hrot⟩ := arc_rot (by simp) he
      have hn' := hrot.perm.nodup_iff.1 hnd
      have hm' : ∀ v, v ∈ x :: y :: rest → v ∈ S := fun v hv =>
        (hm v).1 (hrot.perm.mem_iff.2 hv)
      refine hall x (hm' x (by simp)) y (hm' y (by simp)) ?_
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
      exact hn'.1.1
  obtain ⟨⟨u, w⟩, hmem, hmin⟩ := exists_min_image P (fun e => #(nb H S e.1) + #(nb H S e.2))
    (nonempty_iff_ne_empty.2 hP)
  obtain ⟨⟨hu, hw⟩, huw, hn⟩ : (u ∈ S ∧ w ∈ S) ∧ u ≠ w ∧ ¬ H u w := by
    simpa [P] using hmem
  -- order them
  obtain ⟨u, w, hu, hw, huw, hn, hmin, hle⟩ : ∃ u w, u ∈ S ∧ w ∈ S ∧ u ≠ w ∧ ¬ H u w ∧
      (∀ e ∈ P, #(nb H S u) + #(nb H S w) ≤ #(nb H S e.1) + #(nb H S e.2)) ∧
      #(nb H S w) ≤ #(nb H S u) := by
    rcases le_total #(nb H S w) #(nb H S u) with h | h
    · exact ⟨u, w, hu, hw, huw, hn, hmin, h⟩
    · exact ⟨w, u, hw, hu, huw.symm, fun h => hn (hs _ _ h),
        fun e he => by have := hmin e he; simp only at this; omega, h⟩
  by_cases hsum : #(nb H S u) + #(nb H S w) + r + 1 < #S
  · -- join them
    have hsub : ∀ x, nb (fun x y => H x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)) S x ⊆ nb H S x :=
      fun x y hy => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨h1, h2, fun h => h3 (Or.inl h)⟩
    have hlt : mis (fun x y => H x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)) S < mis H S := by
      refine sum_lt_sum (fun x _ => card_le_card (hsub x)) ⟨u, hu, card_lt_card ?_⟩
      refine (ssubset_iff_of_subset (hsub u)).2 ⟨w, mem_filter.2 ⟨hw, huw.symm, hn⟩, fun h => ?_⟩
      exact (mem_filter.1 h).2.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨I, hI, h1, h2, h3⟩ := ih _ (hk ▸ hlt)
      (fun x y => H x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u))
      (fun x y h => by rcases h with h | h | h
                       · exact Or.inl (hs _ _ h)
                       · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
                       · exact Or.inr (Or.inl ⟨h.2, h.1⟩)) rfl
      (hf.imp_right Or.inl) (fun h => hno (unjoin hs hf (by omega) huw hn hsum h))
    exact ⟨I, hI, h1, h2, fun x hx => by
      have := h3 x hx
      have := card_le_card (hsub x)
      omega⟩
  -- the low set
  by_cases hdeg : #S ≤ #(nb H S u) + r + 2
  · exact ⟨{u}, singleton_subset_iff.2 hu, by simp, by rw [card_singleton]; omega, fun x hx => by
      rw [mem_singleton.1 hx, card_singleton]; omega⟩
  have hcard : #S - (#(nb H S u) + r + 1) ≤ #(nb H S w) := by omega
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hcard
  refine ⟨I, hI.trans (filter_subset _ _), by omega, by omega, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hI hx)
  have := hmin (x, w) (mem_filter.2 ⟨mem_product.2 ⟨h1, hw⟩, h2, fun h => h3 (hs _ _ h)⟩)
  simp only at this
  omega

end TourSuperclass.Winding
