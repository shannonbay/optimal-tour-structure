import TourSuperclass.Strip
import TourSuperclass.Edges

/-!
Theorem 2 of `open/tour_blocking/TOUR_BLOCKING.md` for every `N`: over graphs on `N` vertices that
contain a tour and miss exactly `m` edges, the worst metric ratio of the best tour in the graph to
the best tour is exactly `min (N / 2) s`, with `s` the largest integer such that `s.choose 2 ≤ m`.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

namespace Winding

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]
  {S : Finset V}

lemma Circ.flip (hc : Circ N d) : Circ N fun x y => d y x :=
  ⟨hc.self, fun x y h => by have := hc.add x y h; omega,
    fun x y z => by have := hc.tri z y x; omega⟩

lemma cost_flip (L : List (V × V)) : cost (fun x y => d y x) (L.map Prod.swap) = cost d L := by
  simp [cost, List.map_map, Function.comp_def]

/-- Any Hamiltonian cycle, or its reversal, has winding number at most half the vertices. -/
lemma half (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    (hQ : ∃ t, HamC H S t) : ∃ t, HamC H S t ∧ cost d (carcs t) ≤ #S / 2 * N := by
  obtain ⟨t, h1, h2, h3⟩ := hQ
  obtain ⟨t', p1, p2, p3⟩ := reverse_cycle hs t h3
  have hlen : t.length = #S := by rw [← h2, List.toFinset_card_of_nodup h1]
  have hsw := cost_swap hc (L := carcs t)
    (fun p hp h => hi p.1 (by have := h3 p hp; rwa [← h] at this))
  rw [← cost_perm d p3, length_carcs, hlen] at hsw
  obtain ⟨k, hk⟩ := cycle_mod hc t
  obtain ⟨k', hk'⟩ := cycle_mod hc t'
  have hkk : k + k' = #S := by
    have : (k + k') * N = #S * N := by rw [add_mul, ← hk, ← hk', hsw]
    exact Nat.eq_of_mul_eq_mul_right hN this
  by_cases h : k ≤ #S / 2
  · exact ⟨t, ⟨h1, h2, h3⟩, by rw [hk]; exact Nat.mul_le_mul_right N h⟩
  · refine ⟨t', ⟨p1.nodup_iff.1 h1, ?_, p2⟩, by rw [hk']; exact Nat.mul_le_mul_right N (by omega)⟩
    rw [← h2]; exact (List.toFinset_eq_of_perm _ _ p1).symm

/-- If `y` is the first neighbour of `v`, putting `v, y` after another neighbour of `v` adds one
unit of winding. It is possible unless `v` and `y` together have many non-neighbours. -/
lemma attach (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    {v y : V} (hv : v ∈ S) (hy : y ∈ S) (hvy : H v y) (hne : v ≠ y)
    (hmin : ∀ x ∈ S, x ≠ v → H v x → d v y ≤ d v x) {T : List V}
    (hT : HamC H ((S.erase v).erase y) T) (h2 : 2 ≤ T.length) {k : ℕ}
    (hcost : cost d (carcs T) ≤ k * N) :
    (∃ t, HamC H S t ∧ cost d (carcs t) ≤ (k + 1) * N) ∨ #S ≤ #(nb H S v) + #(nb H S y) + 2 := by
  obtain ⟨hTn, hTS, hTc⟩ := hT
  have hmem : ∀ x, x ∈ T ↔ x ≠ y ∧ x ≠ v ∧ x ∈ S := fun x => by
    rw [← List.mem_toFinset, hTS, mem_erase, mem_erase]
  have hyS : y ∈ S.erase v := mem_erase.2 ⟨hne.symm, hy⟩
  have hlen : T.length + 2 = #S := by
    rw [← List.toFinset_card_of_nodup hTn, hTS]
    have := card_erase_add_one hyS
    have := card_erase_add_one hv
    omega
  by_cases hex : ∃ e ∈ carcs T, H e.1 v ∧ H e.2 y
  · left
    obtain ⟨⟨x, x'⟩, he, h1, h3⟩ := hex
    simp only at h1 h3
    obtain ⟨rest, hrot⟩ := arc_rot h2 he
    obtain ⟨hxy, hxv, hxS⟩ := (hmem x).1 (hrot.perm.mem_iff.2 (by simp))
    have hp : (x :: v :: y :: x' :: rest).Perm (v :: y :: T) := by
      refine List.Perm.trans ?_ ((hrot.perm.symm.cons y).cons v)
      refine List.perm_iff_count.2 fun z => ?_
      simp only [List.count_cons]
      ring
    refine ⟨x :: v :: y :: x' :: rest, ⟨hp.nodup_iff.2 ?_, ?_, fun a ha => ?_⟩, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or, hmem]
      exact ⟨⟨hne, fun h => h.2.1 rfl⟩, fun h => h.1 rfl, hTn⟩
    · ext z
      rw [List.mem_toFinset, hp.mem_iff]
      simp only [List.mem_cons, hmem]
      constructor
      · rintro (rfl | rfl | h)
        · exact hv
        · exact hy
        · exact h.2.2
      · intro h
        by_cases hz1 : z = v
        · exact Or.inl hz1
        by_cases hz2 : z = y
        · exact Or.inr (Or.inl hz2)
        exact Or.inr (Or.inr ⟨hz2, hz1, h⟩)
    · simp only [carcs, arcs, List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact h1
      · exact hvy
      · exact hs _ _ h3
      · exact hrot.cyc hTc a (by simp [carcs, arcs, ha])
    · have e1 : cost d (carcs T) = d x x' + cost d (arcs x' rest x) := by
        rw [cost_perm d hrot.carcs]; simp [carcs, arcs]
      simp only [carcs, arcs, cost_cons]
      have k1 := hmin x hxS hxv (hs _ _ h1)
      have k2 := hc.tri v y x
      have k3 := hc.add x v hxv
      have k4 := hc.add y x (Ne.symm hxy)
      have k5 := hpos x y hxy
      have k6 := hc.tri y x x'
      have k7 := hc.tri x v y
      have k8 := hc.tri x y x'
      have k9 := hpos v y hne
      have k10 := hc.add v y hne
      have k11 := hpos y v hne.symm
      have k12 := hpos x v hxv
      rw [add_mul, one_mul]
      omega
  · right
    push Not at hex
    have hcount := count_carcs (t := T) (fun z => decide (H z v)) (fun z => decide (H z y))
      (fun e he => by simpa using hex e he)
    have hTm : ∀ z ∈ T, z ∈ S := fun z hz => ((hmem z).1 hz).2.2
    have c1 := countP_le_nb (H := H) hTn hTm (fun h => ((hmem v).1 h).2.1 rfl) hs
    have c2 := countP_le_nb (H := H) hTn hTm (fun h => ((hmem y).1 h).1 rfl) hs
    have c3 : T.length = T.countP (fun z => decide (H z v)) +
        T.countP (fun z => !decide (H z v)) := by
      have := List.length_eq_countP_add_countP (fun z => decide (H z v)) (l := T)
      rw [this]; congr 1
    omega

/-- Steps of a cycle through `a → z` other than that one do not use the pair `a, z`. -/
lemma rest_arcs {a z : V} {rest : List V} (hn : (a :: z :: rest).Nodup) (hr : rest ≠ [])
    (h : ∀ e ∈ arcs z rest a, H e.1 e.2 ∨ (e.1 = a ∧ e.2 = z) ∨ (e.1 = z ∧ e.2 = a)) :
    ∀ e ∈ arcs z rest a, H e.1 e.2 := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨haz, har⟩, hzr, _⟩ := hn
  rintro ⟨x, y⟩ he
  have hx : x ∈ z :: rest := by
    rw [← map_fst_arcs z rest a]; exact List.mem_map.2 ⟨_, he, rfl⟩
  rcases h _ he with h | ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h
  · simp only at h1
    rw [h1] at hx
    rcases List.mem_cons.1 hx with h | h
    · exact absurd h haz
    · exact absurd h har
  · simp only at h1 h2
    rw [h1, h2] at he
    exfalso
    cases rest with
    | nil => exact hr rfl
    | cons c rest =>
      simp only [arcs, List.mem_cons, Prod.mk.injEq] at he
      rcases he with ⟨_, h⟩ | he
      · exact har (by simp [h])
      · have : z ∈ c :: rest := by
          rw [← map_fst_arcs c rest a]; exact List.mem_map.2 ⟨_, he, rfl⟩
        exact hzr this

set_option maxHeartbeats 1600000 in
/-- **Proposition.** On a circle, a Hamiltonian graph on `n ≥ 2s` vertices that misses fewer than
`s (s + 1) / 2` edges has a Hamiltonian cycle of winding number at most `s`. -/
theorem few (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hN : 0 < N)
    (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x) :
    ∀ (n : ℕ) (S : Finset V) (s : ℕ), #S = n → 3 ≤ #S → 2 * s ≤ #S →
      mis H S + 2 ≤ s * (s + 1) → (∃ t, HamC H S t) →
      ∃ t, HamC H S t ∧ cost d (carcs t) ≤ s * N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S s hn h3 h2s hm hQ
  have IH : ∀ (R : Finset V) (s₀ : ℕ), #R < #S → 3 ≤ #R → 2 * s₀ ≤ #R →
      mis H R + 2 ≤ s₀ * (s₀ + 1) → (∃ t, HamC H R t) →
      ∃ t, HamC H R t ∧ cost d (carcs t) ≤ s₀ * N :=
    fun R s₀ h1 => ih _ (hn ▸ h1) R s₀ rfl
  by_cases hsmall : #S ≤ 2 * s + 1
  · obtain ⟨t, ht, hcost⟩ := half hc hN hs hi hQ
    exact ⟨t, ht, hcost.trans (Nat.mul_le_mul_right N (by omega))⟩
  have hS : 2 * s + 2 ≤ #S := by omega
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hm
    · exact h
  -- a vertex with most missing edges
  obtain ⟨v, hv, hmax⟩ := exists_max_image S (fun x => #(nb H S x)) (card_pos.1 (by omega))
  by_cases hg : #(nb H S v) < s
  · obtain ⟨t, h1, h2, h4, h5⟩ := exists_good hc hN hs hi _ S (s - 1) rfl (by omega)
      fun x hx => by have := hmax x hx; omega
    exact ⟨t, ⟨h1, h2, h4⟩, by rwa [Nat.sub_add_cancel hs1] at h5⟩
  push Not at hg
  have hmv := mis_erase hs hv
  have hSv : #(S.erase v) + 1 = #S := card_erase_add_one hv
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := by
    refine ⟨s - 2, ?_⟩
    have : s ≠ 1 := by rintro rfl; omega
    omega
  -- case (a)
  by_cases ha : 2 * r + 3 ≤ #(nb H S v)
  · refine stripA hc hN hs hi hS IH hQ (singleton_nonempty v) (singleton_subset_iff.2 hv)
      (s₀ := r) (by simp) ?_
    rw [sdiff_singleton_eq_erase]
    nlinarith
  push Not at ha
  -- a low set finishes the proof
  have glue : ∀ I ⊆ S.erase v, 1 ≤ #I → 2 * #I ≤ r + 1 →
      (∀ x ∈ I, #S ≤ #(nb H S x) + #I + 3) →
      ∃ t, HamC H S t ∧ cost d (carcs t) ≤ (r + 2) * N := by
    intro I hI h1 h2 hlow
    obtain ⟨x₀, hx₀⟩ := card_pos.1 h1
    have hvI : v ∉ I := fun h => (mem_erase.1 (hI h)).1 rfl
    have hBS : insert v I ⊆ S := insert_subset hv (hI.trans (erase_subset v S))
    obtain ⟨c, hcc⟩ : ∃ c, #S = c + #I + 3 := ⟨#S - #I - 3, by omega⟩
    have k := mis_sdiff hs (c := c) (insert v I) hBS fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · have := hmax x₀ (mem_erase.1 (hI hx₀)).2
        have := hlow x₀ hx₀
        omega
      · have := hlow x hx; omega
    have hBc : #(insert v I) = #I + 1 := card_insert_of_notMem hvI
    rw [hBc] at k
    have hc1 : 2 * r + 3 ≤ c + #I := by omega
    push_cast at k
    have hmz : (mis H S : ℤ) + 2 ≤ (r + 2) * (r + 2 + 1) := by exact_mod_cast hm
    have hcz : (2 * r + 3 : ℤ) - #I ≤ c := by
      have : (2 * r + 3 : ℤ) ≤ c + #I := by exact_mod_cast hc1
      linarith
    have hmul : 2 * ((#I : ℤ) + 1) * (2 * r + 3 - #I) ≤ 2 * ((#I : ℤ) + 1) * c :=
      mul_le_mul_of_nonneg_left hcz (by positivity)
    by_cases hr : 2 * #I ≤ r
    · obtain ⟨s₀, rfl⟩ : ∃ s₀, r = s₀ + 2 * #I := ⟨r - 2 * #I, by omega⟩
      refine stripA hc hN hs hi hS IH hQ (insert_nonempty v I) hBS (s₀ := s₀)
        (by rw [hBc]; ring) ?_
      zify
      push_cast at hmz hmul
      nlinarith
    · exfalso
      have hrz : (r : ℤ) = 2 * #I - 1 := by
        have : r + 1 = 2 * #I := by omega
        have : (r : ℤ) + 1 = 2 * #I := by exact_mod_cast this
        linarith
      have h0 : (0 : ℤ) ≤ mis H (S \ insert v I) := Int.natCast_nonneg _
      rw [hrz] at hmz hmul
      nlinarith
  -- the neighbours of `v`
  let Y : Finset V := {y ∈ S | y ≠ v ∧ H v y}
  have hY : ∀ y, y ∈ Y ↔ y ∈ S ∧ y ≠ v ∧ H v y := fun y => by simp [Y]
  have hYc : #Y + #(nb H S v) + 1 = #S := by
    have e1 : #{y ∈ S.erase v | H v y} + #{y ∈ S.erase v | ¬ H v y} = #(S.erase v) :=
      card_filter_add_card_filter_not _
    have e2 : Y = {y ∈ S.erase v | H v y} := by ext y; simp [Y]; tauto
    have e3 : nb H S v = {y ∈ S.erase v | ¬ H v y} := by ext y; simp [nb]; tauto
    rw [e2, e3]; omega
  have hmv1 : mis H (S.erase v) + 2 ≤ (r + 1) * (r + 1 + 1) := by nlinarith
  -- case (c), and the Hamiltonian half of (b)
  have hlow : ∀ y ∈ Y, (∃ t, HamC H ((S.erase v).erase y) t) ∨
      ∃ t, HamC H S t ∧ cost d (carcs t) ≤ (r + 2) * N := by
    intro y hy
    obtain ⟨hyS, hyv, hvy⟩ := (hY y).1 hy
    have hyS' : y ∈ S.erase v := mem_erase.2 ⟨hyv, hyS⟩
    have hSy := card_erase_add_one hyS'
    by_contra hno
    push Not at hno
    obtain ⟨hnh, hnr⟩ := hno
    obtain ⟨a, ha, z, hz, haz⟩ := one_lt_card.1 (show 1 < #((S.erase v).erase y) by omega)
    obtain ⟨I, hI, h1, h2, h4⟩ := chvatal 0 a z _ (by omega) ha hz haz _ H hs rfl
      (Or.inl rfl) (fun ⟨t, t1, t2, t3, _⟩ => hnh t ⟨t1, t2, t3⟩)
    have hmy := mis_mono (H := H) (erase_subset y (S.erase v))
    obtain ⟨c, hcc⟩ : ∃ c, #((S.erase v).erase y) = c + 1 + #I :=
      ⟨#((S.erase v).erase y) - 1 - #I, by omega⟩
    have k := mis_sdiff hs (c := c) I hI fun x hx => by have := h4 x hx; omega
    have hsm : 2 * #I ≤ r + 1 := small h1 (by omega) (by omega)
      (hmy.trans (le_refl _) |> fun h => le_trans (Nat.add_le_add_right h 2) hmv1) (by
        have : (c : ℤ) = #((S.erase v).erase y) - 1 - #I := by rw [hcc]; push_cast; ring
        rw [← this]
        have : (0 : ℤ) ≤ mis H ((S.erase v).erase y \ I) := Int.natCast_nonneg _
        linarith)
    obtain ⟨t, ht, htc⟩ := glue I (hI.trans (erase_subset _ _)) h1 hsm fun x hx => by
      have := h4 x hx
      have := nb_mono (H := H) ((erase_subset y (S.erase v)).trans (erase_subset v S)) x
      omega
    exact absurd htc (not_le.2 (hnr t ht))
  by_contra hno
  have hYn : Y.Nonempty := card_pos.1 (by omega)
  -- the first and the last neighbour
  have key : ∀ d' : V → V → ℕ, Circ N d' → (∀ x y, x ≠ y → 0 < d' x y) →
      (∀ t, HamC H S t → cost d' (carcs t) ≤ (r + 2) * N → False) →
      (∀ T R, HamC H R T → cost d (carcs T) ≤ (r + 1) * N →
        ∃ T', HamC H R T' ∧ cost d' (carcs T') ≤ (r + 1) * N) →
      ∃ y ∈ Y, (∀ x ∈ Y, d' v y ≤ d' v x) ∧ #S ≤ #(nb H S v) + #(nb H S y) + 2 := by
    intro d' hc' hpos' hno' htr
    obtain ⟨y, hy, hymin⟩ := exists_min_image Y (fun y => d' v y) hYn
    refine ⟨y, hy, hymin, ?_⟩
    obtain ⟨hyS, hyv, hvy⟩ := (hY y).1 hy
    have hyS' : y ∈ S.erase v := mem_erase.2 ⟨hyv, hyS⟩
    have hSy := card_erase_add_one hyS'
    have hmy := mis_mono (H := H) (erase_subset y (S.erase v))
    have hham := (hlow y hy).resolve_right hno
    obtain ⟨T, hT, hTc⟩ := IH ((S.erase v).erase y) (r + 1) (by omega) (by omega) (by omega)
      (by omega) hham
    obtain ⟨T', hT', hTc'⟩ := htr T _ hT hTc
    have hTl : T'.length = #((S.erase v).erase y) := by
      rw [← hT'.2.1, List.toFinset_card_of_nodup hT'.1]
    rcases attach hc' hpos' hs hv hyS hvy hyv.symm
      (fun x hx hxv hvx => hymin x ((hY x).2 ⟨hx, hxv, hvx⟩)) hT' (by omega) hTc' with h | h
    · obtain ⟨t, ht, htc⟩ := h
      exact (hno' t ht htc).elim
    · exact h
  have hrev : ∀ T R, HamC H R T → ∃ T', HamC H R T' ∧
      (carcs T').Perm ((carcs T).map Prod.swap) := by
    intro T R ⟨h1, h2, h4⟩
    obtain ⟨t', p1, p2, p3⟩ := reverse_cycle hs T h4
    refine ⟨t', ⟨p1.nodup_iff.1 h1, ?_, p2⟩, p3⟩
    rw [← h2]; exact (List.toFinset_eq_of_perm _ _ p1).symm
  obtain ⟨z, hz, hzmin, hzn⟩ := key d hc hpos (fun t ht h => hno ⟨t, ht, h⟩)
    (fun T R hT h => ⟨T, hT, h⟩)
  obtain ⟨a, ha', hamin, han⟩ := key (fun x y => d y x) hc.flip (fun x y h => hpos y x h.symm)
    (fun t ht h => by
      obtain ⟨t', ht', hp⟩ := hrev t S ht
      refine hno ⟨t', ht', ?_⟩
      rw [cost_perm d hp]
      exact (cost_flip (d := fun x y => d y x) (carcs t)).trans_le h)
    (fun T R hT h => by
      obtain ⟨T', hT', hp⟩ := hrev T R hT
      exact ⟨T', hT', by rw [cost_perm _ hp, cost_flip]; exact h⟩)
  obtain ⟨hzS, hzv, hvz⟩ := (hY z).1 hz
  obtain ⟨haS, hav, hva⟩ := (hY a).1 ha'
  have haz : a ≠ z := by
    rintro rfl
    obtain ⟨x, hx, hxa⟩ := exists_mem_ne (show 1 < #Y by omega) a
    have k1 := hzmin x hx
    have k2 := hamin x hx
    have k3 := hc.add v a hav.symm
    have k4 := hc.add v x ((hY x).1 hx).2.1.symm
    have k5 := hc.tri v a x
    have k6 := hc.add a x hxa.symm
    have k7 := hpos a x hxa.symm
    have k8 := hpos x a hxa
    omega
  have haS' : a ∈ S.erase v := mem_erase.2 ⟨hav, haS⟩
  have hzS' : z ∈ S.erase v := mem_erase.2 ⟨hzv, hzS⟩
  -- missing edges at the path `a, v, z`
  have hthree : mis H (S \ {a, v, z}) + 2 ≤ r * (r + 1) := by
    have e : S \ {a, v, z} = ((S.erase v).erase a).erase z := by
      ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]; tauto
    have k1 := mis_erase hs haS'
    have k2 := mis_erase hs (mem_erase.2 ⟨haz.symm, hzS'⟩)
    have k3 : #(nb H S a) ≤ #(nb H (S.erase v) a) := by
      refine card_le_card fun x hx => ?_
      obtain ⟨x1, x2, x3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_erase.2 ⟨fun h => x3 (h ▸ hs _ _ hva), x1⟩, x2, x3⟩
    have k4 : #(nb H S z) ≤ #(nb H (S.erase v) z) := by
      refine card_le_card fun x hx => ?_
      obtain ⟨x1, x2, x3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_erase.2 ⟨fun h => x3 (h ▸ hs _ _ hvz), x1⟩, x2, x3⟩
    have k5 := nb_erase (H := H) (S.erase v) z a
    rw [e]
    have : mis H (((S.erase v).erase a).erase z) + 2 * (2 * r + 3) ≤ mis H S := by omega
    nlinarith
  have hvone : mis H (S \ {v}) ≤ r * (r + 3) := by
    rw [sdiff_singleton_eq_erase]; nlinarith
  by_cases hh : Ham (fun x y => H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a)) (S.erase v) 1 a z
  · -- a Hamiltonian cycle through `a, v, z`
    obtain ⟨t, htn, htS, htc, hta⟩ := hh
    have hlen : t.length = #(S.erase v) := by rw [← htS, List.toFinset_card_of_nodup htn]
    have build : ∀ a z : V, H v a → H v z → (a, z) ∈ carcs t →
        (∀ x y, H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a) ↔
          H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a)) →
        Cyc (fun x y => H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a)) t →
        ∃ l, HamC H S (a :: v :: z :: l) := by
      intro a z hva hvz haz _ htc
      obtain ⟨rest, hrot⟩ := arc_rot (by omega) haz
      have hn' := hrot.perm.nodup_iff.1 htn
      have hmem : ∀ x, x ∈ a :: z :: rest ↔ x ≠ v ∧ x ∈ S := fun x => by
        rw [← hrot.perm.mem_iff, ← List.mem_toFinset, htS, mem_erase]
      have hp : (a :: v :: z :: rest).Perm (v :: a :: z :: rest) := List.Perm.swap v a _
      refine ⟨rest, hp.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => ((hmem v).1 h).1 rfl, hn'⟩), ?_, ?_⟩
      · ext x
        rw [List.mem_toFinset, hp.mem_iff, List.mem_cons, hmem]
        constructor
        · rintro (rfl | h)
          · exact hv
          · exact h.2
        · intro h
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxv, h⟩
      · have hr : rest ≠ [] := by
          rintro rfl
          have := hrot.perm.length_eq
          simp at this
          omega
        have harcs := rest_arcs (H := H) hn' hr fun e he =>
          hrot.cyc htc e (by simp [carcs, arcs, he])
        intro e he
        simp only [carcs, arcs, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact hs _ _ hva
        · exact hvz
        · exact harcs e he
    rcases hta with h | h | h
    · omega
    · obtain ⟨l, hl⟩ := build a z hva hvz h (fun _ _ => Iff.rfl) htc
      exact hno (stripB hc hN hs hi hS IH hl rfl hthree hvone)
    · obtain ⟨l, hl⟩ := build z a hvz hva h (fun _ _ => Iff.rfl) (fun p hp => by
        rcases htc p hp with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
      refine hno (stripB hc hN hs hi hS IH hl rfl ?_ hvone)
      have : ({z, v, a} : Finset V) = {a, v, z} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rwa [this]
  · -- case (e)
    obtain ⟨I, hI, h1, h2, h4⟩ := chvatal 1 a z (S.erase v) (by omega) haS' hzS' haz _
      (fun x y => H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a))
      (fun x y h => by
        rcases h with h | h | h
        · exact Or.inl (hs _ _ h)
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hh
    have h5 : ∀ x ∈ I, #(S.erase v) ≤ #(nb H (S.erase v) x) + #I + 2 := by
      intro x hx
      have k1 := h4 x hx
      have k2 : #(nb (fun x y => H x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a)) (S.erase v) x) ≤
          #(nb H (S.erase v) x) := card_le_card fun y hy => by
        obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨y1, y2, fun h => y3 (Or.inl h)⟩
      omega
    obtain ⟨c, hcc⟩ : ∃ c, #S = c + 2 + #I + 1 := ⟨#S - 3 - #I, by omega⟩
    have k := mis_sdiff hs (c := c) I hI fun x hx => by have := h5 x hx; omega
    have hsm : 2 * #I ≤ r + 1 := small (P := c + 1 + #I) h1 (by omega) (by omega) hmv1 (by
      have : (0 : ℤ) ≤ mis H (S.erase v \ I) := Int.natCast_nonneg _
      push_cast
      have e : (c : ℤ) + 1 + #I - 1 - #I = c := by ring
      rw [e]
      linarith)
    exact hno (glue I hI h1 hsm fun x hx => by
      have := h5 x hx
      have := nb_mono (H := H) (erase_subset v S) x
      omega)

end Winding

lemma choose_two_mul (k : ℕ) : (k + 1).choose 2 * 2 = (k + 1) * k := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd

/-- The vertices of a tour, as a cyclic list. -/
lemma IsTour.list {V : Type*} [Fintype V] [DecidableEq V] {T : Finset (Sym2 V)} (hT : IsTour T) :
    ∃ t : List V, t.Nodup ∧ t.toFinset = univ ∧ ∀ p ∈ carcs t, s(p.1, p.2) ∈ T := by
  obtain ⟨n, _, f, hn, rfl⟩ := hT
  refine ⟨(List.range n).map fun i : ℕ => f (i : ZMod n), ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    have h' := (ZMod.natCast_eq_natCast_iff' i j n).1 (f.injective h)
    rwa [Nat.mod_eq_of_lt (List.mem_range.1 hi), Nat.mod_eq_of_lt (List.mem_range.1 hj)] at h'
  · ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, mem_univ, iff_true]
    exact ⟨(f.symm x).val, ZMod.val_lt _, by simp⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := (mem_carcs_iff p).1 hp
    refine mem_image.2 ⟨(i : ZMod n), mem_univ _, ?_⟩
    simp

/-- **Upper bound.** If `H` contains a tour and misses exactly `m` edges, with
`m < (s + 1).choose 2`, then it contains a tour of length at most `min (N / 2) s` times any tour. -/
theorem missing_upper {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] {m s : ℕ}
    {H C : Finset (Sym2 V)} (hl : ∀ x ∈ H, ¬ x.IsDiag)
    (hm : #H + m = (Fintype.card V).choose 2) (hT : ∃ T, IsTour T ∧ T ⊆ H)
    (hs : m < (s + 1).choose 2) (hC : IsTour C) :
    ∃ T, IsTour T ∧ T ⊆ H ∧ length T ≤ (min (Fintype.card V / 2) s : ℕ) * length C := by
  obtain ⟨T, hT, hTH⟩ := hT
  by_cases h : Fintype.card V / 2 ≤ s
  · rw [min_eq_left h]
    exact ⟨T, hT, hTH, tour_le_half hT hC⟩
  rw [min_eq_right (by omega)]
  obtain ⟨t, ht1, ht2, ht3⟩ := hT.list
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hsum : mis (fun a b => s(a, b) ∈ H) univ = 2 * m := by
    have h1 : ∑ x, (#(nb (fun a b => s(a, b) ∈ H) univ x) + 1 + deg H x) = n * n := by
      rw [sum_congr rfl fun x _ => card_nb hl x, sum_const, card_univ, hcard, smul_eq_mul]
    rw [sum_add_distrib, sum_add_distrib, sum_deg hl, sum_const, card_univ, hcard, smul_eq_mul,
      mul_one] at h1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := choose_two_mul k
    rw [hcard] at hm
    unfold mis
    nlinarith
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := by
    cases s with
    | zero => simp at hs
    | succ a => exact ⟨a, rfl⟩
  have hpos : ∀ x y, x ≠ y → 0 < fwd f x y := fun x y hxy => by
    refine Nat.pos_of_ne_zero fun h0 => hxy ?_
    have := (ZMod.val_eq_zero _).1 h0
    exact (f.symm.injective (sub_eq_zero.1 this)).symm
  obtain ⟨t', ⟨h1, h2, h3⟩, h4⟩ := few (circ_fwd f) hpos (by omega)
    (H := fun a b => s(a, b) ∈ H) (fun x y h => by rwa [Sym2.eq_swap])
    (fun x h => hl _ h (Sym2.mk_isDiag_iff.2 rfl)) n univ (a + 1)
    (by rw [card_univ, hcard]) (by rw [card_univ, hcard]; omega) (by rw [card_univ]; omega)
    (by have := choose_two_mul (a + 1); rw [hsum]; nlinarith)
    ⟨t, ht1, ht2, fun p hp => hTH (ht3 p hp)⟩
  rw [length_tour hn]
  exact tour_of_good hn f ⟨h1, h2, h3, h4⟩

/-- **Lower bound.** If `s.choose 2 ≤ m`, and some graph on `N` vertices missing `m` edges can
contain a tour, the factor `min (N / 2) s` cannot be improved. -/
theorem missing_lower {N m s : ℕ} (hN : 3 ≤ N) (hm : N + m ≤ N.choose 2) (hs : s.choose 2 ≤ m)
    (hs1 : 1 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MetricSpace V)
      (H C : Finset (Sym2 V)), Fintype.card V = N ∧ (∀ x ∈ H, ¬ x.IsDiag) ∧
      #H + m = N.choose 2 ∧ (∃ T, IsTour T ∧ T ⊆ H) ∧ IsTour C ∧ 0 < length C ∧
      ∀ T, IsTour T → T ⊆ H → ((min (N / 2) s : ℕ) - η) * length C ≤ length T :=
  clique_lower hN hm ((Nat.choose_le_choose 2 (min_le_right _ _)).trans hs)
    (le_min (by omega) hs1) (by have := min_le_left (N / 2) s; omega) hη

end TourSuperclass

#print axioms TourSuperclass.missing_upper
#print axioms TourSuperclass.missing_lower
