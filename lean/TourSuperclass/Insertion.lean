import TourSuperclass.Winding

/-!
The proposition of `open/tour_blocking/TOUR_BLOCKING.md`: a graph on at least `2a + 2` vertices on a
circle, each with at most `a` non-neighbours, has a Hamiltonian cycle of winding number at most
`a + 1`.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]

/-- All steps of the cyclic list are edges. -/
def Cyc (H : V → V → Prop) (t : List V) : Prop := ∀ p ∈ carcs t, H p.1 p.2

/-- Non-neighbours of `x` in `S`. -/
def nb (H : V → V → Prop) [DecidableRel H] (S : Finset V) (x : V) : Finset V :=
  {y ∈ S | y ≠ x ∧ ¬ H x y}

lemma countP_eq {t : List V} (h : t.Nodup) (p : V → Bool) :
    t.countP p = #{z ∈ t.toFinset | p z = true} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_filter,
    List.toFinset_card_of_nodup (h.filter p)]

lemma Rot.cyc {t t' : List V} (h : Rot t t') (hc : Cyc H t) : Cyc H t' :=
  fun p hp => hc p (h.carcs.mem_iff.2 hp)

lemma length_arcs (x : V) (l : List V) (y : V) : (arcs x l y).length = l.length + 1 := by
  have := congrArg List.length (map_fst_arcs x l y)
  simpa using this

lemma length_carcs (t : List V) : (carcs t).length = t.length := by
  cases t <;> simp [carcs, length_arcs]

lemma exists_zero {c : V → V → ℕ} {L : List (V × V)} (h : cost c L < L.length) :
    ∃ p ∈ L, c p.1 p.2 = 0 := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    by_cases hp : c p.1 p.2 = 0
    · exact ⟨p, by simp, hp⟩
    · obtain ⟨q, hq, h0⟩ := ih (by simp at h; omega)
      exact ⟨q, by simp [hq], h0⟩

lemma cost_swap (hc : Circ N d) {L : List (V × V)} (h : ∀ p ∈ L, p.1 ≠ p.2) :
    cost d L + cost d (L.map Prod.swap) = L.length * N := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih fun q hq => h q (by simp [hq])
    have h2 := hc.add p.1 p.2 (h p (by simp))
    simp only [List.map_cons, cost_cons, List.length_cons, add_mul, Prod.fst_swap, Prod.snd_swap]
    omega

/-- Dirac's theorem, by Palmer's reversals. -/
lemma dirac (hs : ∀ x y, H x y → H y x) (S : Finset V) (a : ℕ) (hS : 2 * a + 2 ≤ #S)
    (hM : ∀ x ∈ S, #(nb H S x) ≤ a) : ∃ t : List V, t.Nodup ∧ t.toFinset = S ∧ Cyc H t := by
  let bad : V → V → ℕ := fun x y => if H x y then 0 else 1
  have hbs : ∀ x y, bad x y = bad y x := fun x y => by
    simp only [bad]; congr 1; exact propext ⟨hs x y, hs y x⟩
  have key : ∀ n, ∀ t : List V, t.Nodup → t.toFinset = S → cost bad (carcs t) = n →
      ∃ t : List V, t.Nodup ∧ t.toFinset = S ∧ Cyc H t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t hn ht hcost
    by_cases hcyc : Cyc H t
    · exact ⟨t, hn, ht, hcyc⟩
    unfold Cyc at hcyc
    push Not at hcyc
    obtain ⟨⟨u, u'⟩, hp, hbad⟩ := hcyc
    simp only at hbad
    have hlen : t.length = #S := by rw [← ht, List.toFinset_card_of_nodup hn]
    obtain ⟨rest, hrot⟩ := arc_rot (by omega) hp
    have hn' : (u :: u' :: rest).Nodup := hrot.perm.nodup_iff.1 hn
    have ht' : (u :: u' :: rest).toFinset = S := by
      rw [← ht]; exact (List.toFinset_eq_of_perm _ _ hrot.perm).symm
    have hl' : (u :: u' :: rest).length = #S := by rw [← hrot.perm.length_eq, hlen]
    have hc' : cost bad (carcs (u :: u' :: rest)) = n := by
      rw [← cost_perm _ hrot.carcs, hcost]
    have huS : u ∈ S := by rw [← ht']; simp
    have hu'S : u' ∈ S := by rw [← ht']; simp
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
    obtain ⟨⟨huu', hur⟩, hu'r, hrn⟩ := hn'
    have hex : ∃ p ∈ arcs u' rest u, H p.1 u ∧ H p.2 u' := by
      by_contra hno
      push Not at hno
      have hcount := count_arcs (x := u') (l := rest) (y := u) (fun z => decide (H z u))
        (fun z => decide (H z u')) (fun p hp => by simpa using hno p hp)
      have e1 : (u' :: rest).countP (fun z => decide (H z u)) +
          (u' :: rest).countP (fun z => !decide (H z u)) = (u' :: rest).length := by
        have := List.length_eq_countP_add_countP (fun z => decide (H z u)) (l := u' :: rest)
        rw [this]; congr 1
      have e2 : (u' :: rest).countP (fun z => !decide (H z u)) ≤ a := by
        rw [countP_eq (List.nodup_cons.2 ⟨hu'r, hrn⟩)]
        refine (card_le_card fun z hz => ?_).trans (hM u huS)
        simp only [mem_filter, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at hz
        have hzS : z ∈ S := by rw [← ht']; simp only [List.mem_toFinset]; exact List.mem_cons_of_mem _ hz.1
        refine mem_filter.2 ⟨hzS, ?_, fun h => hz.2 (hs _ _ h)⟩
        rintro rfl
        rcases List.mem_cons.1 hz.1 with h | h
        · exact huu' h
        · exact hur h
      have e3 : (rest ++ [u]).countP (fun z => !decide (H z u')) ≤ a := by
        have hnd : (rest ++ [u]).Nodup := by
          rw [(List.perm_append_singleton u rest).nodup_iff]
          exact List.nodup_cons.2 ⟨hur, hrn⟩
        rw [countP_eq hnd]
        refine (card_le_card fun z hz => ?_).trans (hM u' hu'S)
        simp only [mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton,
          Bool.not_eq_true', decide_eq_false_iff_not] at hz
        have hzS : z ∈ S := by
          rw [← ht']
          rcases hz.1 with h | h <;> simp [h]
        refine mem_filter.2 ⟨hzS, ?_, fun h => hz.2 (hs _ _ h)⟩
        rintro rfl
        rcases hz.1 with h | h
        · exact hu'r h
        · exact huu' h.symm
      simp only [List.length_cons] at hl' e1
      omega
    obtain ⟨⟨p, q⟩, hpq, hpu, hqu⟩ := hex
    simp only at hpu hqu
    obtain ⟨A, B, e⟩ := mem_arcs_split hpq
    obtain ⟨A', rfl⟩ : ∃ A', A = u' :: A' := by
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        exact absurd (hs _ _ (e.1 ▸ hpu)) hbad
      | cons x A =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact ⟨A, by rw [e.1]⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = B' ++ [u] := by
      rcases List.eq_nil_or_concat B with rfl | ⟨B', b, rfl⟩
      · have e' : u' :: rest ++ [u] = (u' :: A' ++ [p]) ++ [q] := by simpa using e
        have := (List.append_inj' e' rfl).2
        simp only [List.cons.injEq, and_true] at this
        exact absurd (this ▸ hqu) hbad
      · have e' : u' :: rest ++ [u] = (u' :: A' ++ p :: q :: B') ++ [b] := by simpa using e
        have := (List.append_inj' e' rfl).2
        simp only [List.cons.injEq, and_true] at this
        exact ⟨B', by rw [this]; simp⟩
    obtain rfl : rest = A' ++ p :: q :: B' := by
      have e' : u' :: rest ++ [u] = (u' :: (A' ++ p :: q :: B')) ++ [u] := by simpa using e
      simpa using (List.append_inj' e' rfl).1
    have hperm : (u :: u' :: (A' ++ p :: q :: B')).Perm
        (p :: (A'.reverse ++ u' :: (q :: (B' ++ [u])))) := by
      refine List.perm_iff_count.2 fun z => ?_
      simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]
      ring
    have hrev : cost bad (arcs p A'.reverse u') = cost bad (arcs u' A' p) := by
      rw [arcs_reverse, cost_perm bad (List.reverse_perm _)]
      simp only [cost, List.map_map]
      congr 1
      refine List.map_congr_left fun z _ => ?_
      exact hbs _ _
    refine ih _ ?_ (p :: (A'.reverse ++ u' :: (q :: (B' ++ [u])))) ?_ ?_ rfl
    · rw [← hc']
      have b1 : bad u u' = 1 := by simp [bad, hbad]
      have b2 : bad u' q = 0 := by simp [bad, hs _ _ hqu]
      have b3 : bad u p = 0 := by simp [bad, hs _ _ hpu]
      simp only [carcs, arcs_append, arcs, cost_append, cost_cons, cost_nil, hrev, b1, b2, b3]
      omega
    · exact hperm.nodup_iff.1 (hrot.perm.nodup_iff.1 hn)
    · rw [← ht']; exact (List.toFinset_eq_of_perm _ _ hperm).symm
  exact key _ S.toList S.nodup_toList S.toList_toFinset rfl

/-- The conclusion of the proposition. -/
def Good (H : V → V → Prop) (d : V → V → ℕ) (N : ℕ) (S : Finset V) (a : ℕ) (t : List V) : Prop :=
  t.Nodup ∧ t.toFinset = S ∧ Cyc H t ∧ cost d (carcs t) ≤ (a + 1) * N

lemma base (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    (S : Finset V) (a : ℕ) (hS : 2 * a + 2 ≤ #S) (hS' : #S ≤ 2 * a + 3)
    (hM : ∀ x ∈ S, #(nb H S x) ≤ a) : ∃ t, Good H d N S a t := by
  obtain ⟨t, hn, ht, hcyc⟩ := dirac hs S a hS hM
  have hlen : t.length = #S := by rw [← ht, List.toFinset_card_of_nodup hn]
  cases t with
  | nil => simp at hlen; omega
  | cons x l =>
    have hsw := cost_swap hc (L := carcs (x :: l))
      (fun p hp h => hi p.1 (by have := hcyc p hp; rwa [← h] at this))
    have hr : cost d (carcs (x :: l.reverse)) = cost d ((carcs (x :: l)).map Prod.swap) := by
      simp only [carcs, arcs_reverse]
      exact cost_perm d (List.reverse_perm _)
    rw [length_carcs, hlen, ← hr] at hsw
    have hp : (x :: l).Perm (x :: l.reverse) := (List.reverse_perm l).symm.cons x
    obtain ⟨k, hk⟩ := cycle_mod hc (x :: l)
    obtain ⟨k', hk'⟩ := cycle_mod hc (x :: l.reverse)
    have hkk : k + k' = #S := by
      have : (k + k') * N = #S * N := by rw [add_mul, ← hk, ← hk', hsw]
      exact Nat.eq_of_mul_eq_mul_right hN this
    by_cases h : k ≤ a + 1
    · exact ⟨_, hn, ht, hcyc, by rw [hk]; exact Nat.mul_le_mul_right N h⟩
    · refine ⟨x :: l.reverse, hp.nodup_iff.1 hn, ?_, ?_, ?_⟩
      · rw [← ht]; exact (List.toFinset_eq_of_perm _ _ hp).symm
      · intro p hp
        simp only [carcs, arcs_reverse, List.mem_reverse, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact hs _ _ (hcyc q hq)
      · rw [hk']; exact Nat.mul_le_mul_right N (by omega)

/-- A cycle in `S` with one unit of winding to spare for every missing vertex. -/
structure St (H : V → V → Prop) (d : V → V → ℕ) (N : ℕ) (S : Finset V) (a : ℕ) (t : List V) :
    Prop where
  nodup : t.Nodup
  sub : ∀ x ∈ t, x ∈ S
  two : 2 ≤ t.length
  cyc : Cyc H t
  bound : cost d (carcs t) + #S * N ≤ (a + 1 + t.length) * N

lemma St.rot {S : Finset V} {a : ℕ} {t t' : List V} (h : St H d N S a t) (hr : Rot t t') :
    St H d N S a t' :=
  ⟨hr.perm.nodup_iff.1 h.nodup, fun x hx => h.sub x (hr.perm.mem_iff.2 hx),
    by rw [← hr.perm.length_eq]; exact h.two, hr.cyc h.cyc,
    by rw [← cost_perm d hr.carcs, ← hr.perm.length_eq]; exact h.bound⟩

/-- Inserting a path into a step costs at most one unit per vertex. -/
lemma St.insert (hc : Circ N d) {S : Finset V} {a : ℕ} {t : List V} (h : St H d N S a t)
    {x x' : V} (hx : (x, x') ∈ carcs t) {mid : List V} (hm : mid.Nodup)
    (hmS : ∀ z ∈ mid, z ∈ S ∧ z ∉ t) (hH : ∀ p ∈ arcs x mid x', H p.1 p.2) :
    ∃ t', St H d N S a t' ∧ t'.length = t.length + mid.length := by
  obtain ⟨rest, hr⟩ := arc_rot h.two hx
  have h' := h.rot hr
  have hperm : (x :: (mid ++ x' :: rest)).Perm (mid ++ (x :: x' :: rest)) := by
    refine List.perm_iff_count.2 fun z => ?_
    simp only [List.count_cons, List.count_append]
    ring
  have hl : (x :: (mid ++ x' :: rest)).length = t.length + mid.length := by
    rw [hr.perm.length_eq]; simp; omega
  refine ⟨x :: (mid ++ x' :: rest), ⟨?_, ?_, ?_, ?_, ?_⟩, hl⟩
  · rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hm, h'.nodup, fun u hu v hv huv => ?_⟩
    subst huv
    exact (hmS u hu).2 (hr.perm.mem_iff.2 hv)
  · intro z hz
    rcases List.mem_append.1 (hperm.mem_iff.1 hz) with hz | hz
    · exact (hmS z hz).1
    · exact h'.sub z hz
  · rw [hl]; have := h.two; omega
  · intro p hp
    simp only [carcs, arcs_append, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hH p hp
    · exact h'.cyc p (by simp [carcs, arcs, hp])
  · rw [hl]
    have h1 := path_le hc x mid x'
    have h2 := h'.bound
    rw [← hr.perm.length_eq] at h2
    simp only [carcs, arcs_append, cost_append, arcs, cost_cons] at h2 ⊢
    simp only [add_mul] at h2 ⊢
    omega

lemma first_split {good : V → Bool} {l : List V} (h : ∃ z ∈ l, good z = true) :
    ∃ mid u l', l = mid ++ u :: l' ∧ good u = true ∧ ∀ z ∈ mid, good z = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases ha : good a
    · have : ∃ z ∈ l, good z = true := by
        obtain ⟨z, hz, hz'⟩ := h
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [ha] at hz'; cases hz'
        · exact ⟨z, hz, hz'⟩
      obtain ⟨mid, u, l', rfl, h1, h2⟩ := ih this
      refine ⟨a :: mid, u, l', rfl, h1, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact h2 z hz
    · exact ⟨[], a, l, rfl, ha, by simp⟩

/-- A state that misses a vertex can be enlarged. -/
lemma grow (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x)
    (S : Finset V) (a : ℕ) (hS : 2 * a + 4 ≤ #S) (hM : ∀ x ∈ S, #(nb H S x) ≤ a)
    (IH : ∀ (S' : Finset V) (r : ℕ), #S' < #S → 2 * r + 2 ≤ #S' →
      (∀ x ∈ S', #(nb H S' x) ≤ r) → ∃ t, Good H d N S' r t)
    {t : List V} (ht : St H d N S a t) (hlt : t.length < #S) :
    ∃ t', St H d N S a t' ∧ t.length < t'.length := by
  by_contra hno
  push Not at hno
  set T := t.toFinset with hT
  have hTc : #T = t.length := List.toFinset_card_of_nodup ht.nodup
  have hTS : T ⊆ S := fun x hx => ht.sub x (List.mem_toFinset.1 hx)
  set P := S \ T with hP
  have hPc : #P + t.length = #S := by rw [hP, card_sdiff_of_subset hTS, hTc]; omega
  have hPS : ∀ w ∈ P, w ∈ S ∧ w ∉ t := fun w hw => by simpa [hP, hT] using hw
  have hba : #P ≤ a := by
    have h1 := ht.bound
    have h2 := le_cycle hc ht.nodup ht.two
    rw [← hPc] at h1
    by_contra h
    have : (a + 1) * N ≤ #P * N := Nat.mul_le_mul_right N (by omega)
    simp only [add_mul] at h1 this
    omega
  -- single insertions
  have h1 : ∀ w ∈ P, ∀ p ∈ carcs t, ¬ (H p.1 w ∧ H w p.2) := by
    rintro w hw ⟨x, x'⟩ hp ⟨hx, hx'⟩
    obtain ⟨t', ht', hl⟩ := ht.insert hc hp (mid := [w]) (by simp)
      (by simpa using hPS w hw) (by simpa [arcs] using ⟨hx, hx'⟩)
    have := hno t' ht'
    simp at hl; omega
  have hnbT : ∀ w ∈ P, t.length ≤ 2 * #{z ∈ T | ¬ H w z} := by
    intro w hw
    have hcount := count_carcs (t := t) (fun z => decide (H z w)) (fun z => decide (H w z))
      (fun p hp => by simpa using h1 w hw p hp)
    rw [countP_eq ht.nodup, countP_eq ht.nodup] at hcount
    have e1 : #{z ∈ T | H w z} + #{z ∈ T | ¬ H w z} = #T := card_filter_add_card_filter_not _
    have e2 : ({z ∈ T | decide (H z w) = true} : Finset V) = {z ∈ T | H w z} := by
      ext z; simp only [mem_filter, decide_eq_true_eq]
      exact ⟨fun h => ⟨h.1, hs _ _ h.2⟩, fun h => ⟨h.1, hs _ _ h.2⟩⟩
    have e3 : ({z ∈ T | (!decide (H w z)) = true} : Finset V) = {z ∈ T | ¬ H w z} := by
      ext z; simp
    rw [← hT, e2, e3] at hcount
    omega
  have hnb : ∀ w ∈ P, #{z ∈ T | ¬ H w z} + #(nb H P w) ≤ a := by
    intro w hw
    refine le_trans ?_ (hM w (hPS w hw).1)
    rw [← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        refine mem_filter.2 ⟨hTS hz1, ?_, hz2⟩
        rintro rfl
        exact (hPS z hw).2 (List.mem_toFinset.1 hz1)
      · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨(hPS z hz1).1, hz2⟩
    · rw [Finset.disjoint_left]
      intro z hz hz'
      exact (hPS z (mem_filter.1 hz').1).2 (List.mem_toFinset.1 (mem_filter.1 hz).1)
  have h2 : ∀ w ∈ P, 2 * #(nb H P w) + 4 ≤ #P := by
    intro w hw
    have := hnbT w hw
    have := hnb w hw
    omega
  have hPne : P.Nonempty := card_pos.1 (by omega)
  obtain ⟨w₀, hw₀⟩ := hPne
  have hb4 := h2 w₀ hw₀
  -- insertions of paths with different ends
  have h3 : ∀ w ∈ P, ∀ w' ∈ P, ∀ p ∈ carcs t, ¬ (H p.1 w ∧ H w' p.2) := by
    intro w hw w' hw' p hp hh
    by_cases hww : w = w'
    · subst hww; exact h1 w hw p hp hh
    obtain ⟨u, hu, hun⟩ : ∃ u ∈ P, u ∉ (nb H P w ∪ nb H P w') ∪ {w, w'} := by
      by_contra hall
      push Not at hall
      have c1 := card_le_card hall
      have c2 := card_union_le (nb H P w ∪ nb H P w') {w, w'}
      have c3 := card_union_le (nb H P w) (nb H P w')
      have c4 : #({w, w'} : Finset V) ≤ 2 := card_le_two
      have := h2 w hw
      have := h2 w' hw'
      omega
    simp only [mem_union, mem_insert, mem_singleton, not_or, nb, mem_filter, not_and,
      not_not] at hun
    obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hun
    obtain ⟨x, x'⟩ := p
    have e1 := hu1 hu hu3
    have e2 := hs _ _ (hu2 hu hu4)
    obtain ⟨t', ht', hl⟩ := ht.insert hc hp (mid := [w, u, w'])
      (by simp [hww, Ne.symm hu3, hu4])
      (by simpa using ⟨hPS w hw, hPS u hu, hPS w' hw'⟩)
      (by simpa [arcs] using ⟨hh.1, e1, e2, hh.2⟩)
    have := hno t' ht'
    simp at hl; omega
  -- `Y`: vertices with a neighbour in `P`
  let Y : V → Bool := fun z => decide (∃ w ∈ P, H w z)
  have hYarc : ∀ p ∈ carcs t, ¬ (Y p.1 = true ∧ Y p.2 = true) := by
    rintro p hp ⟨ha, hb⟩
    simp only [Y, decide_eq_true_eq] at ha hb
    obtain ⟨w, hw, hw1⟩ := ha
    obtain ⟨w', hw', hw2⟩ := hb
    exact h3 w hw w' hw' p hp ⟨hs _ _ hw1, hw2⟩
  set Ys := T.filter (fun z => Y z = true) with hYs
  set Zs := T.filter (fun z => ¬ Y z = true) with hZs
  have hYZ : #Ys + #Zs = t.length := by rw [← hTc]; exact card_filter_add_card_filter_not _
  have hYleZ : #Ys ≤ #Zs := by
    have := count_carcs Y Y hYarc
    rw [countP_eq ht.nodup, countP_eq ht.nodup] at this
    simpa [hYs, hZs, hT] using this
  have h5 : ∀ w ∈ P, #Zs + #{z ∈ Ys | ¬ H w z} + #(nb H P w) ≤ a := by
    intro w hw
    refine le_trans ?_ (hnb w hw)
    rw [← card_union_of_disjoint]
    · refine Nat.add_le_add_right (card_le_card fun z hz => ?_) _
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        refine mem_filter.2 ⟨hz1, fun hH => hz2 ?_⟩
        simp only [Y, decide_eq_true_eq]
        exact ⟨w, hw, hH⟩
      · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨(mem_filter.1 hz1).1, hz2⟩
    · rw [Finset.disjoint_left]
      intro z hz hz'
      exact (mem_filter.1 hz).2 (mem_filter.1 (mem_filter.1 hz').1).2
  obtain ⟨r, hr⟩ : ∃ r, #Zs + r = a := ⟨a - #Zs, by have := h5 w₀ hw₀; omega⟩
  -- a vertex of `Y` with two neighbours in `P`
  obtain ⟨y, hyY, hy2⟩ : ∃ y ∈ Ys, 2 ≤ #{w ∈ P | H w y} := by
    by_contra hall
    push Not at hall
    have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Ys)
      (fun w z => ¬ H w z)
    have l1 : ∑ w ∈ P, #(bipartiteAbove (fun w z => ¬ H w z) Ys w) ≤ #P * r := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun w hw => ?_
      have := h5 w hw
      simp only [bipartiteAbove]
      omega
    have l2 : #Ys * (#P - 1) ≤ ∑ z ∈ Ys, #(bipartiteBelow (fun w z => ¬ H w z) P z) := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun z hz => ?_
      have e : #{w ∈ P | H w z} + #{w ∈ P | ¬ H w z} = #P := card_filter_add_card_filter_not _
      have := hall z hz
      simp only [bipartiteBelow]
      omega
    obtain ⟨b, hb⟩ : ∃ b, #P = b + 1 := ⟨#P - 1, by omega⟩
    have hYs4 : r + 4 ≤ #Ys := by omega
    have : (r + 4) * b ≤ (b + 1) * r := by
      calc (r + 4) * b ≤ #Ys * b := Nat.mul_le_mul_right _ hYs4
        _ ≤ _ := by rw [hb] at l1 l2; simpa using l2.trans (dc ▸ l1)
    have hrb : 2 * r + 4 ≤ b + 1 := by omega
    nlinarith
  have hyt : y ∈ t := List.mem_toFinset.1 (mem_filter.1 hyY).1
  obtain ⟨l, hrot⟩ := mem_rot hyt
  have ht' := ht.rot hrot
  have hYarc' : ∀ p ∈ carcs (y :: l), ¬ (Y p.1 = true ∧ Y p.2 = true) :=
    fun p hp => hYarc p (hrot.carcs.mem_iff.2 hp)
  have cY : (y :: l).countP Y = #Ys := by
    rw [← hrot.perm.countP_eq, countP_eq ht.nodup]
  have cZ : (y :: l).countP (fun z => !Y z) = #Zs := by
    rw [← hrot.perm.countP_eq, countP_eq ht.nodup]; simp [hZs, hT]
  have hyY' : Y y = true := (mem_filter.1 hyY).2
  obtain ⟨s, y', rest, rfl, hy'Y, hsZ⟩ := first_split (good := Y) (l := l) (by
    have : 0 < l.countP Y := by
      rw [List.countP_cons, hyY'] at cY
      simp only [ite_true] at cY
      omega
    exact List.countP_pos_iff.1 this)
  have hs0 : s ≠ [] := by
    rintro rfl
    exact hYarc' (y, y') (by simp [carcs, arcs]) ⟨hyY', hy'Y⟩
  have hs1 : 1 ≤ s.length := List.length_pos_iff.2 hs0
  have hcY : s.countP Y = 0 := List.countP_eq_zero.2 fun z hz => by simp [hsZ z hz]
  have hcZ : s.countP (fun z => !Y z) = s.length :=
    List.countP_eq_length.2 fun z hz => by simp [hsZ z hz]
  have hgap : s.length + #Ys ≤ #Zs + 1 := by
    have := count_arcs (x := y') (l := rest) (y := y) Y Y fun p hp =>
      hYarc' p (by simp [carcs, arcs_append, hp])
    simp only [List.countP_append, List.countP_cons, List.countP_nil, hyY', hy'Y, hcY, hcZ,
      ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at this cY cZ
    omega
  have hlen : t.length = s.length + rest.length + 2 := by
    rw [hrot.perm.length_eq]; simp; omega
  -- the ends of the new path
  obtain ⟨w', hw', hwy'⟩ : ∃ w ∈ P, H w y' := by simpa [Y] using hy'Y
  obtain ⟨w, hw, hww'⟩ : ∃ w ∈ ({w ∈ P | H w y} : Finset V), w ≠ w' := by
    have : 0 < #(({w ∈ P | H w y} : Finset V).erase w') := by
      have := pred_card_le_card_erase (s := ({w ∈ P | H w y} : Finset V)) (a := w')
      omega
    obtain ⟨w, hw⟩ := card_pos.1 this
    exact ⟨w, (mem_erase.1 hw).2, (mem_erase.1 hw).1⟩
  obtain ⟨hwP, hwy⟩ := mem_filter.1 hw
  set I := (P.erase w).erase w' with hI
  have hIc : #I + 2 = #P := by
    rw [hI, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hww', hw'⟩), card_erase_of_mem hwP]
    omega
  have hIP : ∀ z ∈ I, z ∈ P ∧ z ≠ w ∧ z ≠ w' := fun z hz => by
    have := mem_erase.1 hz
    have h' := mem_erase.1 this.2
    exact ⟨h'.2, h'.1, this.1⟩
  have hPr : ∀ z ∈ P, #(nb H P z) ≤ r := fun z hz => by have := h5 z hz; omega
  obtain ⟨Q, hQn, hQI, hQc, hQb⟩ := IH I r (by omega) (by omega) fun z hz =>
    (card_le_card fun u hu => by
      have := mem_filter.1 hu
      exact mem_filter.2 ⟨(hIP u this.1).1, this.2⟩).trans (hPr z (hIP z hz).1)
  have hQl : Q.length = #I := by rw [← hQI, List.toFinset_card_of_nodup hQn]
  have hQm : ∀ z, z ∈ Q ↔ z ∈ I := fun z => by rw [← hQI, List.mem_toFinset]
  -- a step of `Q` to open
  have hyQ : y ∉ Q := fun h => (hPS y (hIP y ((hQm y).1 h)).1).2 hyt
  have hQ2 : 2 ≤ Q.length := by omega
  obtain ⟨⟨x, x'⟩, hxQ, hxw', hwx', hcost⟩ : ∃ p ∈ carcs Q, H p.1 w' ∧ H w p.2 ∧
      d y p.2 + d p.1 y' + (r + 3) * N + s.length * N ≤ d y y' + d p.1 p.2 + #P * N := by
    by_cases hr0 : r = 0
    · have hall : ∀ u ∈ P, ∀ z ∈ P, z ≠ u → H u z := by
        intro u hu z hz hzu
        by_contra hne
        have h0 := hPr u hu
        rw [hr0, Nat.le_zero, card_eq_zero] at h0
        have : z ∈ nb H P u := mem_filter.2 ⟨hz, hzu, hne⟩
        rw [h0] at this
        exact absurd this (notMem_empty z)
      have hm := miss_cycle hc y (t := Q) (by rintro rfl; simp at hQ2) hyQ
      have hl := le_cycle hc hQn hQ2
      have hlt : cost (miss d y) (carcs Q) < (carcs Q).length := by
        rw [length_carcs]
        by_contra hge
        have := Nat.mul_le_mul_right N (not_lt.1 hge)
        omega
      obtain ⟨⟨x, x'⟩, hp, h0⟩ := exists_zero hlt
      have hxI : x ∈ I ∧ x' ∈ I := by
        obtain ⟨re, hro⟩ := arc_rot hQ2 hp
        exact ⟨(hQm x).1 (hro.perm.mem_iff.2 (by simp)),
          (hQm x').1 (hro.perm.mem_iff.2 (by simp))⟩
      refine ⟨(x, x'), hp, hall x (hIP x hxI.1).1 w' hw' (hIP x hxI.1).2.2.symm,
        hall w hwP x' (hIP x' hxI.2).1 (hIP x' hxI.2).2.1, ?_⟩
      have e1 := miss_eq hc y x x'
      have e2 : d x y' ≤ d x y + d y y' := by rcases hc.tri x y y' with h | h <;> omega
      have e3 : (3 + s.length) * N ≤ #P * N := Nat.mul_le_mul_right N (by omega)
      simp only at h0
      rw [h0] at e1
      rw [add_mul] at e3
      rw [hr0]
      simp only
      omega
    · have hex : ∃ p ∈ carcs Q, H p.1 w' ∧ H w p.2 := by
        by_contra hne
        push Not at hne
        have hcount := count_carcs (t := Q) (fun z => decide (H z w')) (fun z => decide (H w z))
          (fun p hp => by simpa using hne p hp)
        rw [countP_eq hQn, countP_eq hQn, hQI] at hcount
        have e1 : #{z ∈ I | H z w'} + #{z ∈ I | ¬ H z w'} = #I :=
          card_filter_add_card_filter_not _
        have e2 : #{z ∈ I | ¬ H z w'} ≤ r := by
          refine (card_le_card fun z hz => ?_).trans (hPr w' hw')
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨(hIP z h1).1, (hIP z h1).2.2, fun h => h2 (hs _ _ h)⟩
        have e3 : #{z ∈ I | ¬ H w z} ≤ r := by
          refine (card_le_card fun z hz => ?_).trans (hPr w hwP)
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨(hIP z h1).1, (hIP z h1).2.1, h2⟩
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcount
        omega
      obtain ⟨⟨x, x'⟩, hp, h1, h2⟩ := hex
      refine ⟨(x, x'), hp, h1, h2, ?_⟩
      have e1 := hc.tri y x' y'
      have e2 := hc.tri x x' y'
      have e3 : (r + 3 + 1 + s.length) * N ≤ #P * N := Nat.mul_le_mul_right N (by omega)
      rw [add_mul, add_mul _ 1 N] at e3
      simp only
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> omega
  obtain ⟨m, hQr⟩ := arc_rot hQ2 hxQ
  simp only at hxw' hwx' hcost
  have hQl' : m.length + 2 = #I := by rw [← hQl, hQr.perm.length_eq]; simp
  have hQc' := hQr.cyc hQc
  have hQb' : cost d (carcs (x :: x' :: m)) ≤ (r + 1) * N := by
    rw [← cost_perm d hQr.carcs]; exact hQb
  set new := y :: (w :: (x' :: (m ++ x :: (w' :: (y' :: rest))))) with hnew
  have hperm : new.Perm ((w :: w' :: x :: x' :: m) ++ (y :: y' :: rest)) := by
    refine List.perm_iff_count.2 fun z => ?_
    simp only [hnew, List.count_cons, List.count_append]
    ring
  have hold : ((x :: x' :: m)).Nodup := hQr.perm.nodup_iff.1 hQn
  have hmI : ∀ z ∈ x :: x' :: m, z ∈ I := fun z hz => (hQm z).1 (hQr.perm.mem_iff.2 hz)
  have hmidP : ∀ z ∈ w :: w' :: x :: x' :: m, z ∈ P := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hwP
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hw'
      · exact (hIP z (hmI z hz)).1
  have hsubl : List.Sublist (y :: y' :: rest) (y :: (s ++ y' :: rest)) :=
    (List.sublist_append_right s (y' :: rest)).cons_cons y
  have hnl : new.length = #P + (rest.length + 2) := by
    rw [hperm.length_eq]; simp; omega
  have hst : St H d N S a new := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨?_, ht'.nodup.sublist hsubl, ?_⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, hold⟩⟩
        · rcases List.mem_cons.1 h with h | h
          · exact hww' h
          · exact (hIP w (hmI w h)).2.1 rfl
        · exact (hIP w' (hmI w' h)).2.2 rfl
      · intro u hu v hv huv
        subst huv
        exact (hPS u (hmidP u hu)).2 (hrot.perm.mem_iff.2 (hsubl.subset hv))
    · intro z hz
      rcases List.mem_append.1 (hperm.mem_iff.1 hz) with hz | hz
      · exact (hPS z (hmidP z hz)).1
      · exact ht'.sub z (hsubl.subset hz)
    · rw [hnl]; omega
    · intro p hp
      simp only [hnew, carcs, arcs, arcs_append, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | rfl | hp | rfl | rfl | hp
      · exact hs _ _ hwy
      · exact hwx'
      · exact hQc' p (by simp [carcs, arcs, hp])
      · exact hxw'
      · exact hwy'
      · exact ht'.cyc p (by simp [carcs, arcs_append, hp])
    · have b1 := ht'.bound
      rw [← hrot.perm.length_eq, hlen] at b1
      rw [hnl]
      have b2 := le_path hc y s y'
      have t1 : d y w + d w x' ≤ d y x' + N := by rcases hc.tri y w x' with h | h <;> omega
      have t2 : d x w' + d w' y' ≤ d x y' + N := by rcases hc.tri x w' y' with h | h <;> omega
      simp only [hnew, carcs, arcs, arcs_append, cost_append, cost_cons, add_mul] at b1 hQb' hcost ⊢
      omega
  have := hno new hst
  rw [hnl, hlen] at this
  omega

/-- If `v` has fewer non-neighbours on a cycle than its winding number, `v` can replace a path of
non-neighbours, saving one unit of winding per vertex removed. -/
lemma replace_window (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) {t : List V}
    (htn : t.Nodup) (htc : Cyc H t) {v : V} (hvt : v ∉ t) {k : ℕ} (hk : cost d (carcs t) = k * N)
    (hbad : t.countP (fun z => !decide (H v z)) < k)
    (h2 : t.countP (fun z => !decide (H v z)) + 2 ≤ t.length) :
    ∃ c mid : List V, (mid ++ c).Perm (v :: t) ∧ 2 ≤ c.length ∧ Cyc H c ∧
      cost d (carcs c) + mid.length * N = cost d (carcs t) ∧ (∀ z ∈ mid, z ≠ v ∧ ¬ H v z) ∧
      (mid ≠ [] → ∃ p ∈ mid, ∃ q ∈ mid, ∀ x x', H x p → H q x' →
        ∀ e ∈ arcs x mid x', H e.1 e.2) := by
  have hmiss := miss_cycle hc v (t := t) (by rintro rfl; simp at h2) hvt
  have hm : k + cost (miss d v) (carcs t) = t.length := by
    rw [hk, ← add_mul] at hmiss
    exact Nat.eq_of_mul_eq_mul_right hN hmiss
  let good : V → Bool := fun z => decide (H v z)
  have hgood : t.length = t.countP good + t.countP (fun z => !decide (H v z)) := by
    have h1 := List.length_eq_countP_add_countP good (l := t)
    rw [h1]; congr 1
  obtain ⟨u₀, hu₀, hgu₀⟩ := List.countP_pos_iff.1 (show 0 < t.countP good by omega)
  obtain ⟨l, hrot⟩ := mem_rot hu₀
  have hcl : t.countP good = (u₀ :: l).countP good := hrot.perm.countP_eq good
  have hcm : cost (miss d v) (carcs t) = cost (miss d v) (arcs u₀ l u₀) :=
    cost_perm _ hrot.carcs
  rcases window (miss d v) good u₀ hgu₀ l.length l u₀ le_rfl hgu₀ with
    ⟨A, B, mid, u, u', e, hu, hu', hmid, h0⟩ | hw
  swap
  · omega
  rcases window_rot e with ⟨rfl, rfl, rfl⟩ | ⟨rest, hr2⟩
  · have : l.countP good = 0 := List.countP_eq_zero.2 fun z hz => by simp [hmid z hz]
    rw [List.countP_cons, this] at hcl
    simp only [hu, ite_true] at hcl
    omega
  have hp2 := hrot.perm.trans hr2.perm
  have hcost : cost d (carcs t) = cost d (carcs (u :: (mid ++ u' :: rest))) := by
    rw [cost_perm d hrot.carcs, cost_perm d hr2.carcs]
  have hcyc := hr2.cyc (hrot.cyc htc)
  have hvm : v ∉ mid := fun h => hvt (hp2.mem_iff.2 (by simp [h]))
  have hmp := miss_path hc v u mid u' hvm
  rw [h0] at hmp
  refine ⟨v :: u' :: (rest ++ [u]), mid, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · refine List.Perm.trans ?_ (hp2.symm.cons v)
    refine List.perm_iff_count.2 fun z => ?_
    simp only [List.count_cons, List.count_append, List.count_nil]
    ring
  · intro p hp
    have hp' : p = (v, u') ∨ p ∈ arcs u' rest u ∨ p = (u, v) := by
      simpa [carcs, arcs, arcs_append] using hp
    rcases hp' with rfl | hp | rfl
    · simpa [good] using hu'
    · exact hcyc p (by simp [carcs, arcs_append, hp])
    · exact hs _ _ (by simpa [good] using hu)
  · rw [hcost]
    simp only [carcs, arcs, arcs_append, cost_append, cost_cons, cost_nil] at hmp ⊢
    omega
  · intro z hz; exact ⟨fun e => hvm (e ▸ hz), by simpa [good] using hmid z hz⟩
  · intro hne
    have hin : ∀ p ∈ arcs u mid u', H p.1 p.2 := fun p hp =>
      hcyc p (by simp [carcs, arcs_append, hp])
    cases mid with
    | nil => exact absurd rfl hne
    | cons p m =>
      rcases List.eq_nil_or_concat m with rfl | ⟨m', q, rfl⟩
      · exact ⟨p, by simp, p, by simp, fun x x' hx hx' => by simpa [arcs] using ⟨hx, hx'⟩⟩
      · refine ⟨p, by simp, q, by simp, fun x x' hx hx' e he => ?_⟩
        have he' : e = (x, p) ∨ e ∈ arcs p m' q ∨ e = (q, x') := by
          simpa [arcs, arcs_append] using he
        rcases he' with rfl | he | rfl
        · exact hx
        · exact hin e (by simp [arcs, arcs_append, he])
        · exact hx'

/-- **Proposition.** On a circle, a graph on `≥ 2a + 2` vertices with at most `a` non-neighbours
per vertex has a Hamiltonian cycle of winding number at most `a + 1`. -/
theorem exists_good (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x)
    (hi : ∀ x, ¬ H x x) : ∀ (n : ℕ) (S : Finset V) (a : ℕ), #S = n → 2 * a + 2 ≤ #S →
      (∀ x ∈ S, #(nb H S x) ≤ a) → ∃ t, Good H d N S a t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S a hn hS hM
  by_cases hsmall : #S ≤ 2 * a + 3
  · exact base hc hN hs hi S a hS hsmall hM
  have IH : ∀ (S' : Finset V) (r : ℕ), #S' < #S → 2 * r + 2 ≤ #S' →
      (∀ x ∈ S', #(nb H S' x) ≤ r) → ∃ t, Good H d N S' r t :=
    fun S' r h1 h2 h3 => ih _ (hn ▸ h1) S' r rfl h2 h3
  -- a first state
  obtain ⟨t₀, ht₀⟩ : ∃ t, St H d N S a t := by
    obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
    have hc1 : #(S.erase v) + 1 = #S := card_erase_add_one hv
    obtain ⟨t, htn, htS, htc, htb⟩ := IH (S.erase v) a (by omega) (by omega) fun x hx =>
      (card_le_card (filter_subset_filter _ (erase_subset v S))).trans (hM x (mem_erase.1 hx).2)
    have htl : t.length = #(S.erase v) := by rw [← htS, List.toFinset_card_of_nodup htn]
    have htm : ∀ x, x ∈ t ↔ x ≠ v ∧ x ∈ S := fun x => by
      rw [← List.mem_toFinset, htS, mem_erase]
    have hvt : v ∉ t := fun h => ((htm v).1 h).1 rfl
    obtain ⟨k, hk⟩ := cycle_mod hc t
    have hka : k ≤ a + 1 := by
      rw [hk] at htb; exact Nat.le_of_mul_le_mul_right htb hN
    by_cases hka' : k ≤ a
    · refine ⟨t, htn, fun x hx => ((htm x).1 hx).2, by omega, htc, ?_⟩
      rw [hk, ← add_mul]
      exact Nat.mul_le_mul_right N (by omega)
    obtain rfl : k = a + 1 := by omega
    have hbad : t.countP (fun z => !decide (H v z)) ≤ a := by
      rw [countP_eq htn]
      refine (card_le_card fun z hz => ?_).trans (hM v hv)
      simp only [mem_filter, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at hz
      exact mem_filter.2 ⟨((htm z).1 hz.1).2, ((htm z).1 hz.1).1, hz.2⟩
    obtain ⟨c, mid, hp, hc2, hcc, hcost, _⟩ :=
      replace_window hc hN hs htn htc hvt hk (by omega) (by omega)
    have hnd : (mid ++ c).Nodup := hp.nodup_iff.2 (List.nodup_cons.2 ⟨hvt, htn⟩)
    have hl : mid.length + c.length = t.length + 1 := by simpa using hp.length_eq
    refine ⟨c, (List.nodup_append.1 hnd).2.1, fun z hz => ?_, hc2, hcc, ?_⟩
    · rcases List.mem_cons.1 (hp.mem_iff.1 (List.mem_append_right mid hz)) with rfl | hz
      · exact hv
      · exact ((htm z).1 hz).2
    · have hSl : #S = mid.length + c.length := by omega
      rw [hk] at hcost
      rw [hSl]
      simp only [add_mul] at hcost ⊢
      omega
  -- enlarge it until it is everything
  have hle : ∀ t, St H d N S a t → t.length ≤ #S := fun t ht => by
    rw [← List.toFinset_card_of_nodup ht.nodup]
    exact card_le_card fun x hx => ht.sub x (List.mem_toFinset.1 hx)
  have hfull : ∀ k t, St H d N S a t → #S - t.length = k → ∃ t, St H d N S a t ∧ t.length = #S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro t ht hk
      by_cases hlt : t.length < #S
      · obtain ⟨t', ht', hl'⟩ := grow hc hN hs S a (by omega) hM IH ht hlt
        exact ihk (#S - t'.length) (by omega) t' ht' rfl
      · exact ⟨t, ht, by have := hle t ht; omega⟩
  obtain ⟨t, ht, hl⟩ := hfull _ t₀ ht₀ rfl
  refine ⟨t, ht.nodup, ?_, ht.cyc, ?_⟩
  · refine eq_of_subset_of_card_le (fun x hx => ht.sub x (List.mem_toFinset.1 hx)) ?_
    rw [List.toFinset_card_of_nodup ht.nodup, hl]
  · have := ht.bound
    rw [hl, add_mul] at this
    omega

end TourSuperclass.Winding

#print axioms TourSuperclass.Winding.exists_good
