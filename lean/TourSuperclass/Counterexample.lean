import TourSuperclass.GapLower

/-!
The general counterexample theorem: for every `N ≥ 5` and `3 ≤ k ≤ N - 2` there are metric
weights in `{4, 6, 7, 8}` with unique optima and `C_min ⊄ G'_k`.

`F` is a Harary graph, with one 2-switch unless `N` and `k` are both odd.
-/

open Finset

namespace TourSuperclass

variable {N : ℕ} [NeZero N]

lemma cast_inj {a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b N).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [NeZero N] in
lemma edge_diff {c d u s : ZMod N} (h : s(c, c + d) = s(u, u + s)) : d = s ∨ d = -s := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1] at h2
    exact add_left_cancel h2
  · right
    rw [h1, add_assoc] at h2
    have : s + d = 0 := by simpa using h2
    exact eq_neg_of_add_eq_zero_right this

lemma val_neg' {x : ZMod N} (hx : x ≠ 0) : (-x).val = N - x.val := by
  rw [ZMod.neg_val, if_neg hx]

/-- Rotating the Hamiltonian cycle `0, 1, …` along the chord `{a, a + L}` gives a tour through
`{a - 1, a + L - 1}` whose other edges are cycle edges or the chord. -/
lemma rotate (hN : 3 ≤ N) {F : Finset (Sym2 (ZMod N))} (hR : ∀ c : ZMod N, s(c, c + 1) ∈ F)
    (a : ZMod N) {L : ℕ} (hL1 : 1 ≤ L) (hLN : L < N) (hin : s(a, a + (L : ZMod N)) ∈ F) :
    ∃ C, IsTour C ∧ s(a - 1, a + (L : ZMod N) - 1) ∈ C ∧
      C.erase s(a - 1, a + (L : ZMod N) - 1) ⊆ F := by
  let σ : Fin N → Fin N := fun t => if h : t.val < L then ⟨L - 1 - t.val, by omega⟩ else t
  have hσ : Function.Involutive σ := by
    intro t
    apply Fin.ext
    simp only [σ]
    split_ifs with h1 h2 <;> simp_all <;> omega
  let z : Fin N ≃ ZMod N :=
    ⟨fun t => (t.val : ZMod N), fun x => ⟨x.val, ZMod.val_lt x⟩,
      fun t => Fin.ext (ZMod.val_cast_of_lt t.2), fun x => ZMod.natCast_zmod_val x⟩
  let e : Fin N ≃ ZMod N := (hσ.toPerm σ).trans (z.trans (Equiv.addLeft a))
  have he : ∀ t, e t = a + ((σ t).val : ZMod N) := fun t => rfl
  have hstep : ∀ m : ℕ, s(a + (m : ZMod N), a + ((m + 1 : ℕ) : ZMod N)) ∈ F := by
    intro m
    have := hR (a + (m : ZMod N))
    rwa [add_assoc, ← Nat.cast_one (R := ZMod N), ← Nat.cast_add] at this
  have hlast : a + ((N - 1 : ℕ) : ZMod N) = a - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp [sub_eq_add_neg]
  have hprev : a + ((L - 1 : ℕ) : ZMod N) = a + (L : ZMod N) - 1 := by
    rw [Nat.cast_sub hL1]
    push_cast
    ring
  refine ⟨_, tour_of_fin hN e, ?_, ?_⟩
  · refine mem_image.2 ⟨⟨N - 1, by omega⟩, mem_univ _, ?_⟩
    have h1 : (σ ⟨N - 1, by omega⟩).val = N - 1 := by
      simp only [σ]
      rw [dif_neg (by omega)]
    have h0 : (⟨(N - 1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp only
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h2 : (σ ⟨0, by omega⟩).val = L - 1 := by
      simp only [σ]
      rw [dif_pos (by omega)]
      simp
    simp only
    rw [h0, he, he, h1, h2, hlast, hprev]
  · intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.1 hx
    obtain ⟨t, _, rfl⟩ := mem_image.1 hx
    have ht := t.2
    by_cases hend : t.val = N - 1
    · exfalso
      apply hne
      have h1 : (σ t).val = N - 1 := by
        simp only [σ]
        rw [dif_neg (by omega)]
        exact hend
      have h0 : (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := by
        apply Fin.ext
        simp only
        rw [hend, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have h2 : (σ ⟨0, by omega⟩).val = L - 1 := by
        simp only [σ]
        rw [dif_pos (by omega)]
        simp
      rw [h0, he, he, h1, h2, hlast, hprev]
    · have h0 : (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨t.val + 1, by omega⟩ := by
        apply Fin.ext
        simp only
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [h0, he, he]
      by_cases hA : t.val + 1 < L
      · have h1 : (σ t).val = (L - 2 - t.val) + 1 := by
          simp only [σ]
          rw [dif_pos (by omega)]
          simp only
          omega
        have h2 : (σ ⟨t.val + 1, by omega⟩).val = L - 2 - t.val := by
          simp only [σ]
          rw [dif_pos hA]
          simp only
          omega
        rw [h1, h2, Sym2.eq_swap]
        exact hstep _
      · by_cases hB : t.val < L
        · have h1 : (σ t).val = 0 := by
            simp only [σ]
            rw [dif_pos hB]
            simp only
            omega
          have h2 : (σ ⟨t.val + 1, by omega⟩).val = L := by
            simp only [σ]
            rw [dif_neg hA]
            simp only
            omega
          rw [h1, h2]
          simpa using hin
        · have h1 : (σ t).val = t.val := by
            simp only [σ]
            rw [dif_neg hB]
          have h2 : (σ ⟨t.val + 1, by omega⟩).val = t.val + 1 := by
            simp only [σ]
            rw [dif_neg hA]
          rw [h1, h2]
          exact hstep _

/-- What the weighting lemma needs: a graph with a chord whose backward shift is missing. -/
structure Good (k : ℕ) (F : Finset (Sym2 (ZMod N))) : Prop where
  loopless : ∀ x ∈ F, ¬ x.IsDiag
  cycle : ∀ c : ZMod N, s(c, c + 1) ∈ F
  degree : ∀ v, k ≤ deg F v
  card : 2 * #F ≤ k * N + 1
  chord : ∃ (a : ZMod N) (L : ℕ), 1 ≤ L ∧ L < N ∧ s(a, a + (L : ZMod N)) ∈ F ∧
    s(a - 1, a + (L : ZMod N) - 1) ∉ F

/-- The conclusion of the theorem, for weights in `{4, 6, 7, 8}`. -/
def HasCounterexample (N k : ℕ) [NeZero N] : Prop :=
  ∃ (w : Sym2 (ZMod N) → ℕ) (C F : Finset (Sym2 (ZMod N))),
    (∀ x, w x = 4 ∨ w x = 6 ∨ w x = 7 ∨ w x = 8) ∧
    (∀ a b c, w s(a, c) ≤ w s(a, b) + w s(b, c)) ∧
    IsUniqueMin w IsTour C ∧ IsUniqueMin w (Feasible k) F ∧ ¬ C ⊆ F

lemma Good.counterexample (hN : 3 ≤ N) {k : ℕ} {F : Finset (Sym2 (ZMod N))} (h : Good k F) :
    HasCounterexample N k := by
  obtain ⟨a, L, hL1, hLN, hin, hout⟩ := h.chord
  obtain ⟨C, hC, heC, hCF⟩ := rotate hN h.cycle a hL1 hLN hin
  set e := s(a - 1, a + (L : ZMod N) - 1) with he
  have hins : insert e (C.erase e) = C := insert_erase heC
  have hfeas : Feasible k F := by
    refine ⟨h.loopless, ⟨_, ⟨N, inferInstance, Equiv.refl _, hN, rfl⟩, ?_⟩, h.degree⟩
    intro x hx
    obtain ⟨c, _, rfl⟩ := mem_image.1 hx
    exact h.cycle c
  have hcard : #F = (k * Fintype.card (ZMod N) + 1) / 2 := by
    have h1 : k * N ≤ 2 * #F := by
      rw [← sum_deg h.loopless]
      calc k * N = ∑ _v : ZMod N, k := by
            rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => h.degree v
    have h2 := h.card
    rw [ZMod.card]
    omega
  have hl := lemma1 hCF hout (by rw [hins]; exact hC) hfeas hcard
  rw [hins] at hl
  have hw : ∀ x, theWeight (C.erase e) F e x = 4 ∨ theWeight (C.erase e) F e x = 6 ∨
      theWeight (C.erase e) F e x = 7 ∨ theWeight (C.erase e) F e x = 8 := by
    intro x
    unfold theWeight
    split_ifs <;> simp
  refine ⟨_, C, F, hw, fun a b c => ?_, hl⟩
  have h1 := hw s(a, c)
  have h2 := hw s(a, b)
  have h3 := hw s(b, c)
  omega

section Circulant

variable (p : ZMod N → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ p (-x))

/-- Circulant graph with difference set `p`. -/
def circ : Finset (Sym2 (ZMod N)) :=
  edgesOf (fun a b => p (b - a)) (fun a b => by rw [hp (b - a), neg_sub])

@[simp] lemma mem_circ (a b : ZMod N) : s(a, b) ∈ circ p hp ↔ p (b - a) := by simp [circ]

lemma mem_circ_add (a d : ZMod N) : s(a, a + d) ∈ circ p hp ↔ p d := by simp

lemma deg_circ (v : ZMod N) : deg (circ p hp) v = #{x | p x} := by
  rw [deg_eq_card]
  refine card_bij (fun w _ => w - v) (fun w hw => ?_) (fun a _ b _ h => sub_left_inj.1 h)
    (fun x hx => ?_)
  · simpa using hw
  · exact ⟨x + v, by simpa using hx, by simp⟩

lemma loopless_circ (h0 : ¬ p 0) : ∀ x ∈ circ p hp, ¬ x.IsDiag := by
  intro x hx
  induction x using Sym2.ind with
  | _ a b =>
    intro h
    rw [Sym2.mk_isDiag_iff.1 h, mem_circ, sub_self] at hx
    exact h0 hx

end Circulant

/-- Differences `±1, …, ±t`. -/
def near (t : ℕ) (x : ZMod N) : Prop := (1 ≤ x.val ∧ x.val ≤ t) ∨ N - t ≤ x.val

instance (t : ℕ) : DecidablePred (near (N := N) t) := fun x => by unfold near; infer_instance

lemma near_neg {t : ℕ} (ht : 2 * t < N) (x : ZMod N) : near t x ↔ near t (-x) := by
  by_cases h : x = 0
  · subst h; simp
  · have h1 := val_neg' h
    have h2 := ZMod.val_lt x
    have h3 : x.val ≠ 0 := fun h' => h ((ZMod.val_eq_zero x).1 h')
    unfold near
    rw [h1]
    omega

lemma card_val (q : ℕ → Prop) [DecidablePred q] :
    #{x : ZMod N | q x.val} = #{n ∈ range N | q n} := by
  refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ h => ZMod.val_injective N h)
    (fun n hn => ?_)
  · exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt x), (mem_filter.1 hx).2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hn
    have h1 := mem_range.1 h1
    exact ⟨(n : ZMod N), by simp [ZMod.val_cast_of_lt h1, h2], ZMod.val_cast_of_lt h1⟩

lemma card_near {t : ℕ} (ht : 2 * t < N) : #{x : ZMod N | near t x} = 2 * t := by
  unfold near
  rw [card_val (fun n => (1 ≤ n ∧ n ≤ t) ∨ N - t ≤ n)]
  have : ({n ∈ range N | (1 ≤ n ∧ n ≤ t) ∨ N - t ≤ n} : Finset ℕ) =
      Icc 1 t ∪ Ico (N - t) N := by
    ext n; simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_Ico]; omega
  rw [this, card_union_of_disjoint, Nat.card_Icc, Nat.card_Ico]
  · omega
  · rw [disjoint_left]; intro n; simp only [mem_Icc, mem_Ico]; omega

/-- Differences `±1, …, ±t` and `N / 2`. -/
def nearHalf (t : ℕ) (x : ZMod N) : Prop := near t x ∨ 2 * x.val = N

instance (t : ℕ) : DecidablePred (nearHalf (N := N) t) :=
  fun x => by unfold nearHalf; infer_instance

lemma nearHalf_neg {t : ℕ} (ht : 2 * t < N) (x : ZMod N) :
    nearHalf t x ↔ nearHalf t (-x) := by
  unfold nearHalf
  rw [← near_neg ht]
  by_cases h : x = 0
  · subst h; simp
  · have h1 := val_neg' h
    have h2 := ZMod.val_lt x
    have h3 : 2 * x.val = N ↔ 2 * (N - x.val) = N := by omega
    rw [h1, h3]

lemma card_nearHalf {t : ℕ} (ht : 2 * t < N) (he : N % 2 = 0) :
    #{x : ZMod N | nearHalf t x} = 2 * t + 1 := by
  have hpos : 0 < N := NeZero.pos N
  have e : ({x : ZMod N | nearHalf t x} : Finset (ZMod N)) =
      ({x : ZMod N | ((1 ≤ x.val ∧ x.val ≤ t) ∨ N - t ≤ x.val) ∨ 2 * x.val = N} :
        Finset (ZMod N)) := by
    ext x; simp [nearHalf, near]
  rw [e, card_val (fun n => ((1 ≤ n ∧ n ≤ t) ∨ N - t ≤ n) ∨ 2 * n = N)]
  have : ({n ∈ range N | ((1 ≤ n ∧ n ≤ t) ∨ N - t ≤ n) ∨ 2 * n = N} : Finset ℕ) =
      insert (N / 2) (Icc 1 t ∪ Ico (N - t) N) := by
    ext n
    simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_Ico, mem_insert]
    omega
  rw [this, card_insert_of_notMem, card_union_of_disjoint, Nat.card_Icc, Nat.card_Ico]
  · omega
  · rw [disjoint_left]; intro n; simp only [mem_Icc, mem_Ico]; omega
  · simp only [mem_union, mem_Icc, mem_Ico]; omega

omit [NeZero N] in
lemma switch_count {a b c d : ZMod N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) (v : ZMod N) :
    (if v = c ∨ v = d then 1 else 0) + (if v = a ∨ v = b then 1 else 0) =
    (if v = b ∨ v = d then 1 else 0) + (if v = a ∨ v = c then 1 else 0) := by
  by_cases a1 : v = a
  · subst a1; simp [h1, h2, h3]
  by_cases a2 : v = b
  · subst a2; simp [h1.symm, h4, h5]
  by_cases a3 : v = c
  · subst a3; simp [h2.symm, h4.symm, h6]
  simp [a1, a2, a3]

/-- A 2-switch in a regular circulant graph containing difference `s` but not `s'`. -/
lemma switch_good {k : ℕ} (p : ZMod N → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ p (-x))
    (h0 : ¬ p 0) (h1 : p 1) (hcard : #{x | p x} = k) {s s' : ℕ} (hs : 2 ≤ s) (hs' : 2 ≤ s')
    (hsN : 2 * s ≤ N) (hsN' : 2 * s' ≤ N) (hps : p (s : ZMod N)) (hps' : ¬ p (s' : ZMod N)) :
    ∃ F : Finset (Sym2 (ZMod N)), Good k F := by
  have hss : s ≠ s' := fun h => hps' (h ▸ hps)
  have hlt : s + s' < N := by omega
  set G := circ p hp with hG
  -- the four vertices 0, s, s', s + s'
  have d1 : (0 : ZMod N) ≠ s := fun h => by
    have := cast_inj (N := N) (a := 0) (b := s) (by omega) (by omega) (by simpa using h); omega
  have d2 : (0 : ZMod N) ≠ s' := fun h => by
    have := cast_inj (N := N) (a := 0) (b := s') (by omega) (by omega) (by simpa using h); omega
  have d3 : (0 : ZMod N) ≠ ((s + s' : ℕ) : ZMod N) := fun h => by
    have := cast_inj (N := N) (a := 0) (b := s + s') (by omega) (by omega)
      (by rw [Nat.cast_zero]; exact h)
    omega
  have d4 : (s : ZMod N) ≠ s' := fun h => hss (cast_inj (by omega) (by omega) h)
  have d5 : (s : ZMod N) ≠ ((s + s' : ℕ) : ZMod N) := fun h => by
    have := cast_inj (N := N) (by omega) (by omega) h; omega
  have d6 : (s' : ZMod N) ≠ ((s + s' : ℕ) : ZMod N) := fun h => by
    have := cast_inj (N := N) (by omega) (by omega) h; omega
  set x := s((0 : ZMod N), (s : ZMod N)) with hx
  set y := s((s' : ZMod N), ((s + s' : ℕ) : ZMod N)) with hy
  set z := s((0 : ZMod N), (s' : ZMod N)) with hz
  set w := s((s : ZMod N), ((s + s' : ℕ) : ZMod N)) with hw
  have hxG : x ∈ G := by simpa [hx, hG] using hps
  have hyG : y ∈ G := by simpa [hy, hG] using hps
  have hzG : z ∉ G := by simpa [hz, hG] using hps'
  have hwG : w ∉ G := by simpa [hw, hG] using hps'
  have hxy : x ≠ y := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨a, _⟩ | ⟨a, _⟩
    · exact d2 a
    · exact d3 a
  have hzw : z ≠ w := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨a, _⟩ | ⟨a, _⟩
    · exact d1 a
    · exact d3 a
  set B := (G.erase x).erase y with hB
  have hyB : y ∉ B := by simp [hB]
  have hyE : y ∈ G.erase x := mem_erase.2 ⟨hxy.symm, hyG⟩
  have hGB : G = insert x (insert y B) := by rw [hB, insert_erase hyE, insert_erase hxG]
  have hxB : x ∉ insert y B := by
    rw [hB, insert_erase hyE]; simp
  have hBG : B ⊆ G := (erase_subset _ _).trans (erase_subset _ _)
  have hwB : w ∉ B := fun h => hwG (hBG h)
  have hzB : z ∉ insert w B := by
    intro h
    rcases mem_insert.1 h with h | h
    · exact hzw h
    · exact hzG (hBG h)
  have hdeg : ∀ v, deg (insert z (insert w B)) v = k := by
    intro v
    have h := deg_circ p hp v
    rw [← hG, hcard, hGB, deg_insert hxB, deg_insert hyB] at h
    rw [deg_insert hzB, deg_insert hwB, ← h, add_assoc, add_assoc]
    congr 1
    simp only [hx, hy, hz, hw, Sym2.mem_iff]
    exact (switch_count d1 d2 d3 d4 d5 d6 v).symm
  have hGl := loopless_circ p hp h0
  have hl : ∀ e ∈ insert z (insert w B), ¬ e.IsDiag := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact fun h => d2 (Sym2.mk_isDiag_iff.1 h)
    rcases mem_insert.1 he with rfl | he
    · exact fun h => d5 (Sym2.mk_isDiag_iff.1 h)
    · exact hGl e (hBG he)
  have hkeep : ∀ e ∈ G, e ≠ x → e ≠ y → e ∈ insert z (insert w B) := fun e he h1 h2 =>
    mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, he⟩⟩))
  have hx' : x = s((0 : ZMod N), 0 + (s : ZMod N)) := by rw [hx, zero_add]
  have hy' : y = s((s' : ZMod N), (s' : ZMod N) + (s : ZMod N)) := by
    rw [hy]; push_cast; rw [add_comm (s : ZMod N)]
  have hone : ∀ u : ZMod N, ∀ c : ZMod N, s(c, c + 1) ≠ s(u, u + (s : ZMod N)) := by
    intro u c h
    rcases edge_diff h with h | h
    · have := cast_inj (N := N) (a := 1) (b := s) (by omega) (by omega) (by simpa using h)
      omega
    · have : ((1 + s : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; rw [h]; simp
      have := cast_inj (N := N) (by omega) (by omega) this
      omega
  refine ⟨insert z (insert w B), hl, fun c => ?_, fun v => (hdeg v).ge, ?_, 1, s, by omega,
    by omega, ?_, ?_⟩
  · refine hkeep _ ((mem_circ_add p hp c 1).2 h1) ?_ ?_
    · rw [hx']; exact hone _ c
    · rw [hy']; exact hone _ c
  · rw [← sum_deg hl, sum_congr rfl fun v _ => hdeg v, sum_const, card_univ, ZMod.card,
      smul_eq_mul, mul_comm]
    omega
  · refine hkeep _ ((mem_circ_add p hp 1 _).2 hps) ?_ ?_
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨a, _⟩ | ⟨a, _⟩
      · have := cast_inj (N := N) (a := 1) (b := 0) (by omega) (by omega) (by simpa using a)
        omega
      · have := cast_inj (N := N) (a := 1) (b := s) (by omega) (by omega) (by simpa using a)
        omega
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨a, _⟩ | ⟨a, _⟩
      · have := cast_inj (N := N) (a := 1) (b := s') (by omega) (by omega) (by simpa using a)
        omega
      · have := cast_inj (N := N) (a := 1) (b := s + s') (by omega) (by omega)
          (by rw [Nat.cast_one]; exact a)
        omega
  · have hshift : s((1 : ZMod N) - 1, 1 + (s : ZMod N) - 1) = x := by
      rw [hx, sub_self, add_sub_cancel_left]
    rw [hshift]
    intro h
    rcases mem_insert.1 h with h | h
    · exact hzG (h ▸ hxG)
    rcases mem_insert.1 h with h | h
    · exact hwG (h ▸ hxG)
    · simp [hB] at h

/-- `N` and `k = 2t + 1` both odd: the Harary graph itself is not rotation invariant. -/
lemma odd_good {t h : ℕ} (hNh : N = 2 * h + 1) (ht1 : 1 ≤ t) (hth : t < h) :
    ∃ F : Finset (Sym2 (ZMod N)), Good (2 * t + 1) F := by
  have ht : 2 * t < N := by omega
  set G := circ (near (N := N) t) (near_neg ht) with hG
  let B : Finset (Sym2 (ZMod N)) :=
    (range (h + 1)).image fun i : ℕ => s((i : ZMod N), (i : ZMod N) + (h : ZMod N))
  have hvalh : ((h : ℕ) : ZMod N).val = h := ZMod.val_cast_of_lt (by omega)
  have hnear : ¬ near t ((h : ℕ) : ZMod N) := by unfold near; rw [hvalh]; omega
  have h0 : ¬ near t (0 : ZMod N) := by unfold near; rw [ZMod.val_zero]; omega
  have hh0 : ((h : ℕ) : ZMod N) ≠ 0 := fun hh => by
    have := cast_inj (N := N) (a := h) (b := 0) (by omega) (by omega) (by simpa using hh); omega
  have hdisj : Disjoint G B := by
    rw [disjoint_left]
    intro x hx hxB
    obtain ⟨i, _, rfl⟩ := mem_image.1 hxB
    exact hnear ((mem_circ_add _ _ _ _).1 hx)
  have hdegG : ∀ v, deg G v = 2 * t := fun v => by rw [hG, deg_circ, card_near ht]
  have hGl := loopless_circ (near (N := N) t) (near_neg ht) h0
  have hcG : 2 * #G = 2 * t * N := by
    rw [← sum_deg hGl, sum_congr rfl fun v _ => hdegG v, sum_const, card_univ, ZMod.card,
      smul_eq_mul, mul_comm]
  have hcB : #B ≤ h + 1 := card_image_le.trans (by simp)
  have hdegB : ∀ v, 1 ≤ deg B v := by
    intro v
    have hv := ZMod.val_lt v
    refine card_pos.2 ?_
    by_cases hvh : v.val ≤ h
    · refine ⟨s(v, v + (h : ZMod N)), mem_filter.2 ⟨mem_image.2
        ⟨v.val, mem_range.2 (by omega), by rw [ZMod.natCast_zmod_val]⟩, Sym2.mem_mk_left _ _⟩⟩
    · have hv2 : ((v.val - h : ℕ) : ZMod N) + (h : ZMod N) = v := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
      refine ⟨s(((v.val - h : ℕ) : ZMod N), v), mem_filter.2 ⟨mem_image.2
        ⟨v.val - h, mem_range.2 (by omega), by rw [hv2]⟩, Sym2.mem_mk_right _ _⟩⟩
  refine ⟨G ∪ B, ?_, fun c => ?_, fun v => ?_, ?_, 0, h, by omega, by omega, ?_, ?_⟩
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact hGl x hx
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      intro hd
      have := Sym2.mk_isDiag_iff.1 hd
      exact hh0 (by simpa using this.symm)
  · refine mem_union_left _ ((mem_circ_add _ _ c 1).2 ?_)
    have : (1 : ZMod N).val = 1 := by
      have := ZMod.val_cast_of_lt (n := N) (a := 1) (by omega)
      simpa using this
    unfold near
    rw [this]
    omega
  · have : deg (G ∪ B) v = deg G v + deg B v := by
      unfold deg
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    rw [this, hdegG]
    have := hdegB v
    omega
  · rw [card_union_of_disjoint hdisj, mul_add, hcG, add_mul]
    omega
  · refine mem_union_right _ (mem_image.2 ⟨0, by simp, by simp⟩)
  · rw [zero_sub, zero_add]
    intro hx
    have hform : s((-1 : ZMod N), (h : ZMod N) - 1) = s((-1 : ZMod N), -1 + (h : ZMod N)) := by
      rw [sub_eq_add_neg, add_comm]
    rw [hform] at hx
    rcases mem_union.1 hx with hx | hx
    · exact hnear ((mem_circ_add _ _ _ _).1 hx)
    · obtain ⟨i, hi, heq⟩ := mem_image.1 hx
      have hi' := mem_range.1 hi
      rcases Sym2.eq_iff.1 heq with ⟨a, _⟩ | ⟨a, b⟩
      · have : ((i + 1 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; rw [a]; simp
        have := cast_inj (N := N) (by omega) (by omega) this
        omega
      · -- i = h - 1 and i + h = -1, impossible since i + h + 1 = 2h < N
        have : ((i + h + 1 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; rw [b]; simp
        have hih : i + h + 1 = N ∨ i + h + 1 < N := by omega
        have h1 : ((i + 1 : ℕ) : ZMod N) = ((h : ℕ) : ZMod N) := by push_cast; rw [a]; ring
        have := cast_inj (N := N) (by omega) (by omega) h1
        have h2 := cast_inj (N := N) (a := i + h + 1) (b := 0) (by omega) (by omega) (by assumption)
        omega

/-- **Counterexample theorem.** For every `N ≥ 5` and `3 ≤ k ≤ N - 2` there are metric weights
with values in `{4, 6, 7, 8}` such that the optimal tour and the optimal `G'_k` are both unique
and the tour is not contained in `G'_k`. -/
theorem counterexample {k : ℕ} (hN : 5 ≤ N) (hk : 3 ≤ k) (hkN : k + 2 ≤ N) :
    HasCounterexample N k := by
  have v0 : (0 : ZMod N).val = 0 := ZMod.val_zero
  have vc : ∀ a : ℕ, a < N → ((a : ℕ) : ZMod N).val = a := fun a ha => ZMod.val_cast_of_lt ha
  have v1 : (1 : ZMod N).val = 1 := by simpa using vc 1 (by omega)
  suffices h : ∃ F : Finset (Sym2 (ZMod N)), Good k F from
    h.elim fun F hF => hF.counterexample (by omega)
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have ht : 2 * t < N := by omega
    refine switch_good (near t) (near_neg ht) ?_ ?_ (card_near ht) (s := t) (s' := t + 1)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · unfold near; rw [v0]; omega
    · unfold near; rw [v1]; omega
    · unfold near; rw [vc t (by omega)]; omega
    · unfold near; rw [vc (t + 1) (by omega)]; omega
  · rcases Nat.even_or_odd' N with ⟨h, hh | hh⟩
    · have ht : 2 * t < N := by omega
      refine switch_good (nearHalf t) (nearHalf_neg ht) ?_ ?_ (card_nearHalf ht (by omega))
        (s := h) (s' := t + 1) (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · unfold nearHalf near; rw [v0]; omega
      · unfold nearHalf near; rw [v1]; omega
      · unfold nearHalf near; rw [vc h (by omega)]; omega
      · unfold nearHalf near; rw [vc (t + 1) (by omega)]; omega
    · exact odd_good hh (by omega) (by omega)

end TourSuperclass

#print axioms TourSuperclass.counterexample
