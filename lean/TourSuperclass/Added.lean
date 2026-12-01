import TourSuperclass.Cube

/-!
What `k` added edges can do for a known tour `C` (`open/edge_addition/ADDED_EDGES.md`): some `k` of them
give a tour of length at most `(1 - k/N) length C + (3/2) length T₀`, for every tour `T₀`.
-/

open Finset

namespace TourSuperclass

open Winding

namespace Added

set_option linter.unusedSectionVars false

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]

abbrev dc (L : List (V × V)) : ℝ := cost (fun x y : V => dist x y) L

lemma dc_skip (x a y : V) (l : List V) : dc (arcs x l y) ≤ dist x a + dc (arcs a l y) := by
  cases l with
  | nil => simpa [arcs, dc] using dist_triangle x a y
  | cons z l =>
    simp only [arcs, dc, cost_cons]
    have := dist_triangle x a z
    linarith

lemma dc_sublist {l' l : List V} (h : l'.Sublist l) : ∀ x y : V, dc (arcs x l' y) ≤ dc (arcs x l y) := by
  induction h with
  | slnil => exact fun _ _ => le_rfl
  | @cons l₁ l₂ a _ ih =>
    intro x y
    refine (ih x y).trans ?_
    have := dc_skip x a y l₂
    simpa [arcs, dc] using this
  | @cons_cons l₁ l₂ a _ ih =>
    intro x y
    have := ih a y
    simp only [arcs, dc, cost_cons] at this ⊢
    linarith

lemma arcs_length (x y : V) (l : List V) : (arcs x l y).length = l.length + 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih => simp [arcs, ih]

variable {n : ℕ} [NeZero n]

/-- `m` consecutive vertices of a tour. -/
def seg (g : ZMod n → V) (j : ZMod n) (m : ℕ) : List V := (List.range m).map fun i : ℕ => g (j + 1 + (i : ZMod n))

lemma seg_succ (g : ZMod n → V) (j : ZMod n) (m : ℕ) :
    seg g j (m + 1) = seg g j m ++ [g (j + 1 + (m : ZMod n))] := by
  simp [seg, List.range_succ]

lemma seg_cost (g : ZMod n → V) (j : ZMod n) (m : ℕ) :
    dc (arcs (g j) (seg g j m) (g (j + 1 + (m : ZMod n)))) =
      ∑ i ∈ range (m + 1), dist (g (j + (i : ZMod n))) (g (j + (i : ZMod n) + 1)) := by
  induction m with
  | zero => simp [seg, arcs, dc]
  | succ m ih =>
    rw [seg_succ, Cube.arcs_concat, sum_range_succ, ← ih]
    have e1 : j + 1 + (m : ZMod n) = j + ((m + 1 : ℕ) : ZMod n) := by push_cast; ring
    have e2 : j + 1 + ((m + 1 : ℕ) : ZMod n) = j + ((m + 1 : ℕ) : ZMod n) + 1 := by ring
    simp only [dc, cost_append, cost_cons, cost_nil, add_zero, e1, e2]

lemma seg_arcs (g : ZMod n → V) (j : ZMod n) (m : ℕ) :
    ∀ p ∈ arcs (g j) (seg g j m) (g (j + 1 + (m : ZMod n))), ∃ z, p = (g z, g (z + 1)) := by
  induction m with
  | zero =>
    intro p hp
    simp only [seg, List.range_zero, List.map_nil, arcs, List.mem_singleton] at hp
    exact ⟨j, by rw [hp]; simp⟩
  | succ m ih =>
    intro p hp
    rw [seg_succ, Cube.arcs_concat, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact ih p hp
    · exact ⟨j + 1 + (m : ZMod n), by push_cast; rw [add_assoc (j + 1)]⟩

lemma seg_nodup (f : ZMod n ≃ V) (j : ZMod n) {m : ℕ} (hm : m < n) : (f j :: seg f j m).Nodup := by
  have e : f j :: seg f j m = (List.range (m + 1)).map fun i : ℕ => f (j + (i : ZMod n)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [seg, Nat.cast_zero, add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1; push_cast; ring
  rw [e]
  refine List.nodup_range.map_on fun a ha b hb h => ?_
  rw [List.mem_range] at ha hb
  have h1 := add_left_cancel (f.injective h)
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h2

lemma sum_shift (g : ZMod n ≃ V) (j : ZMod n) :
    ∑ i ∈ range n, dist (g (j + (i : ZMod n))) (g (j + (i : ZMod n) + 1)) = total g := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.addLeft j) fun i => dist (g i) (g (i + 1))]
  exact sum_nbij' (fun i : ℕ => (i : ZMod n)) ZMod.val (fun _ _ => mem_univ _)
    (fun z _ => mem_range.2 (ZMod.val_lt z))
    (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z)
    (fun _ _ => rfl)

/-- The whole tour from `b`. -/
lemma exists_round (g : ZMod n ≃ V) (b : V) : ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ≠ b) ∧
    dc (arcs b l b) = total g := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set j := g.symm b with hj
  have hb : g j = b := g.apply_symm_apply b
  have hnd := seg_nodup g j (m := n - 1) (by omega)
  refine ⟨seg g j (n - 1), (List.nodup_cons.1 hnd).2, fun x => ⟨?_, fun hx => ?_⟩, ?_⟩
  · rintro h rfl
    rw [hb] at hnd
    exact (List.nodup_cons.1 hnd).1 h
  · have hcard : (g j :: seg g j (n - 1)).toFinset = univ := by
      rw [← card_eq_iff_eq_univ, List.toFinset_card_of_nodup hnd, ← Fintype.card_congr g, ZMod.card]
      simp [seg]; omega
    have : x ∈ g j :: seg g j (n - 1) := by
      rw [← List.mem_toFinset, hcard]; exact mem_univ _
    rcases List.mem_cons.1 this with h | h
    · exact absurd (h.trans hb) hx
    · exact h
  · have h1 := seg_cost g j (n - 1)
    have e : j + 1 + ((n - 1 : ℕ) : ZMod n) = j := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    have e2 : n - 1 + 1 = n := by omega
    rw [e, e2, hb, sum_shift] at h1
    exact h1

lemma half (g : ZMod n ≃ V) (x y : V) : 2 * dist x y ≤ total g := by
  obtain ⟨l, _, h2, h3⟩ := exists_round g x
  by_cases hxy : y = x
  · subst hxy
    rw [dist_self, mul_zero]
    exact sum_nonneg fun _ _ => dist_nonneg
  · have := dc_sublist (List.singleton_sublist.2 ((h2 y).2 hxy)) x x
    rw [h3] at this
    simp only [arcs, dc, cost_cons, cost_nil, add_zero] at this
    rw [dist_comm y x] at this
    linarith

/-- A path from `b` to `a` through `R`. -/
lemma exists_closing (g : ZMod n ≃ V) (a b : V) (R : Finset V) (hb : b ∉ R) :
    ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ R) ∧ dc (arcs b l a) ≤ 3 / 2 * total g := by
  obtain ⟨l, h1, h2, h3⟩ := exists_round g b
  have htot : 0 ≤ total g := sum_nonneg fun _ _ => dist_nonneg
  have hmem : ∀ x, x ∈ l.filter (fun x => x ∈ R) ↔ x ∈ R := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, h2]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hb (e ▸ h), h⟩⟩
  refine ⟨l.filter (fun x => x ∈ R), h1.filter _, hmem, ?_⟩
  have hsub := dc_sublist (List.filter_sublist (p := fun x => decide (x ∈ R)) (l := l)) b b
  rw [h3] at hsub
  rcases List.eq_nil_or_concat (l.filter fun x => decide (x ∈ R)) with h | ⟨l', x, h⟩
  · rw [h]
    simp only [arcs, dc, cost_cons, cost_nil, add_zero]
    have := half g b a
    linarith
  · rw [h, List.concat_eq_append] at hsub ⊢
    rw [Cube.arcs_concat] at hsub ⊢
    simp only [dc, cost_append, cost_cons, cost_nil, add_zero] at hsub ⊢
    have := half g x a
    have := dist_nonneg (x := x) (y := b)
    linarith

lemma arcs_mid (x : V) (A : List V) (z : V) (B : List V) (y : V) :
    arcs x (A ++ z :: B) y = arcs x A z ++ arcs z B y := by
  induction A generalizing x with
  | nil => rfl
  | cons w A ih => simp [arcs, ih]

/-- **The law for `k` added edges.** For every tour `C` and `1 ≤ k ≤ N` there is a tour with at most `k`
edges outside `C`, of length at most `(1 - k/N) length C + (3/2) length T₀`. -/
theorem added_edges {C T₀ : Finset (Sym2 V)} (hC : IsTour C) (hT₀ : IsTour T₀) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card V) :
    ∃ T, IsTour T ∧ #(T \ C) ≤ k ∧
      length T ≤ (1 - k / Fintype.card V) * length C + 3 / 2 * length T₀ := by
  have hT₀' := hT₀
  have hT₀c := hT₀.card
  obtain ⟨n, _, f, hn, rfl⟩ := hC
  obtain ⟨n', _, g, hn', rfl⟩ := hT₀
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hnn : n' = n := by rw [← hcard, ← Fintype.card_congr g, ZMod.card]
  subst hnn
  rw [hcard] at hkn hT₀c ⊢
  have hn0 : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  rw [length_tour hn f, length_tour hn g]
  have hg0 : 0 ≤ total g := sum_nonneg fun _ _ => dist_nonneg
  rcases Nat.lt_or_ge k n' with hlt | hge
  · obtain ⟨m, hm⟩ : ∃ m, n' - k = m + 1 := ⟨n' - k - 1, by omega⟩
    -- the lightest window
    have havg : ∃ j : ZMod n', n' * ∑ i ∈ range (m + 1), dist (f (j + (i : ZMod n'))) (f (j + (i : ZMod n') + 1)) ≤
        (m + 1) * total f := by
      by_contra hno
      push Not at hno
      have h1 := sum_lt_sum_of_nonempty (s := (univ : Finset (ZMod n'))) univ_nonempty fun j _ => hno j
      have h2 : ∀ i : ℕ, ∑ j : ZMod n', dist (f (j + (i : ZMod n'))) (f (j + (i : ZMod n') + 1)) = total f := by
        intro i
        unfold total
        exact Equiv.sum_comp (Equiv.addRight (i : ZMod n')) fun j => dist (f j) (f (j + 1))
      have h3 : ∑ j : ZMod n', n' * ∑ i ∈ range (m + 1), dist (f (j + (i : ZMod n')))
          (f (j + (i : ZMod n') + 1)) = n' * ((m + 1) * total f) := by
        rw [← mul_sum, sum_comm, sum_congr rfl fun i _ => h2 i, sum_const, card_range, nsmul_eq_mul]
        push_cast; ring
      rw [h3, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
      exact lt_irrefl _ h1
    obtain ⟨j, hj⟩ := havg
    set b := f (j + 1 + (m : ZMod n')) with hb
    have hwin : seg f j (m + 1) = seg f j m ++ [b] := seg_succ f j m
    have hnd := seg_nodup f j (m := m + 1) (by omega)
    set R : Finset V := univ \ (f j :: seg f j (m + 1)).toFinset with hR
    have hbR : b ∉ R := by simp [hR, hwin]
    obtain ⟨l, l1, l2, l3⟩ := exists_closing g (f j) b R hbR
    have hl : l.length = k - 1 := by
      have e : l.toFinset = R := by ext x; rw [List.mem_toFinset, l2]
      rw [← List.toFinset_card_of_nodup l1, e, hR, card_sdiff_of_subset (subset_univ _), card_univ, hcard,
        List.toFinset_card_of_nodup hnd]
      simp [seg]; omega
    let t : List V := f j :: (seg f j (m + 1) ++ l)
    have htnd : t.Nodup := by
      show ((f j :: seg f j (m + 1)) ++ l).Nodup
      refine hnd.append l1 fun x hx hx' => ?_
      have := (l2 x).1 hx'
      rw [hR, mem_sdiff, List.mem_toFinset] at this
      exact this.2 hx
    have htmem : ∀ x, x ∈ t := by
      intro x
      show x ∈ (f j :: seg f j (m + 1)) ++ l
      rw [List.mem_append]
      by_cases hx : x ∈ f j :: seg f j (m + 1)
      · exact Or.inl hx
      · right
        rw [l2, hR, mem_sdiff, List.mem_toFinset]
        exact ⟨mem_univ _, hx⟩
    have htlen : t.length = n' := by
      simp only [t, List.length_cons, List.length_append, hl, seg, List.length_map, List.length_range]
      omega
    have harcs : carcs t = arcs (f j) (seg f j m) b ++ arcs b l (f j) := by
      show arcs (f j) (seg f j (m + 1) ++ l) (f j) = _
      rw [hwin, List.append_assoc, List.singleton_append, arcs_mid]
    refine ⟨edgeSet (carcs t), tour_of_list htnd htmem (by omega), ?_, ?_⟩
    · have hsub : edgeSet (carcs t) \ univ.image (fun i : ZMod n' => s(f i, f (i + 1))) ⊆
          edgeSet (arcs b l (f j)) := by
        intro x hx
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
        rw [harcs] at h1
        simp only [edgeSet, List.mem_toFinset, List.map_append, List.mem_append] at h1 ⊢
        rcases h1 with h | h
        · exfalso
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          obtain ⟨z, rfl⟩ := seg_arcs f j m p hp
          exact h2 (mem_image.2 ⟨z, mem_univ _, rfl⟩)
        · exact h
      refine (card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
      rw [List.length_map, arcs_length, hl]; omega
    · refine (length_edgeSet _).trans ?_
      rw [harcs, cost_append]
      have h1 := seg_cost f j m
      have h2 : (m + 1 : ℝ) = n' - k := by
        have : m + 1 + k = n' := by omega
        have : ((m + 1 + k : ℕ) : ℝ) = n' := by rw [this]
        push_cast at this; linarith
      have h3 : dc (arcs (f j) (seg f j m) b) ≤ (1 - k / n') * total f := by
        rw [h1]
        have e : (1 - (k : ℝ) / n') * total f = (m + 1) * total f / n' := by
          rw [h2]; field_simp
        rw [e, le_div_iff₀ hn0]
        linarith
      exact add_le_add h3 l3
  · obtain rfl : k = n' := le_antisymm hkn hge
    refine ⟨_, hT₀', (card_le_card sdiff_subset).trans hT₀c.le, ?_⟩
    rw [length_tour hn g, div_self hn0.ne']
    linarith

end Upper

/-! ### The line -/

/-- **The law is sharp on the line up to the additive term.** For every `q ≥ 2` there are `2q` points on the
line, and a tour `C` of length `2q` among them, such that the best tour has length at most `2`, and every
tour has length at least `(2q - k)`, where `k` is the number of its edges outside `C`. -/
theorem added_edges_line {q : ℕ} (hq : 2 ≤ q) : ∃ X : Fin (2 * q) → ℝ, ∃ C T₀ : Finset (Sym2 (Fin (2 * q))),
    IsTour C ∧ IsTour T₀ ∧
      @length _ (PseudoMetricSpace.induced X inferInstance) C = 2 * q ∧
      @length _ (PseudoMetricSpace.induced X inferInstance) T₀ ≤ 2 ∧
      ∀ T, IsTour T → (2 * q : ℝ) - #(T \ C) ≤
        @length _ (PseudoMetricSpace.induced X inferInstance) T := by
  classical
  let X : Fin (2 * q) → ℝ := fun i => if i.val % 2 = 0 then 0 else 1
  letI M : PseudoMetricSpace (Fin (2 * q)) := PseudoMetricSpace.induced X inferInstance
  have hd : ∀ a b : Fin (2 * q), dist a b = |X a - X b| := fun a b => Real.dist_eq (X a) (X b)
  haveI : NeZero (2 * q) := ⟨by omega⟩
  -- the identity as a tour
  let φ : ZMod (2 * q) → Fin (2 * q) := fun z => ⟨z.val, ZMod.val_lt z⟩
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b h => ZMod.val_injective _ (congrArg Fin.val h), by rw [ZMod.card, Fintype.card_fin]⟩
  let e := Equiv.ofBijective φ hφ
  have hstep : ∀ z : ZMod (2 * q), dist (e z) (e (z + 1)) = 1 := by
    intro z
    have hz := ZMod.val_lt z
    have hv : (z + 1).val % 2 ≠ z.val % 2 := by
      haveI : Fact (1 < 2 * q) := ⟨by omega⟩
      rw [ZMod.val_add, ZMod.val_one]
      rcases Nat.lt_or_ge (z.val + 1) (2 * q) with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · have : z.val + 1 = 2 * q := by omega
        rw [this, Nat.mod_self]; omega
    rw [hd]
    show |(if z.val % 2 = 0 then (0 : ℝ) else 1) - (if (z + 1).val % 2 = 0 then 0 else 1)| = 1
    by_cases h : z.val % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num
  let C : Finset (Sym2 (Fin (2 * q))) := univ.image fun i : ZMod (2 * q) => s(e i, e (i + 1))
  have hC : IsTour C := ⟨2 * q, inferInstance, e, by omega, rfl⟩
  have hlen1 : ∀ x ∈ C, len x = 1 := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.1 hx
    exact hstep z
  -- the good tour
  have side : ∀ (c : ℝ) (A : List (Fin (2 * q))) (x y : Fin (2 * q)), (∀ a ∈ x :: A, X a = c) →
      |c - X y| ≤ 1 → cost (fun x y => dist x y) (arcs x A y) ≤ 1 := by
    intro c A
    induction A with
    | nil =>
      intro x y hx hy
      simp only [arcs, cost_cons, cost_nil, add_zero, hd]
      rwa [hx x (by simp)]
    | cons z A ih =>
      intro x y hx hy
      simp only [arcs, cost_cons]
      have h1 := ih z y (fun a ha => hx a (List.mem_cons_of_mem _ ha)) hy
      have h2 : dist x z = 0 := by rw [hd, hx x (by simp), hx z (by simp)]; simp
      rw [h2]; linarith
  let x₀ : Fin (2 * q) := ⟨0, by omega⟩
  let y₀ : Fin (2 * q) := ⟨1, by omega⟩
  let A := (univ : Finset (Fin (2 * q))).toList.filter fun i => i.val % 2 = 0 ∧ i ≠ x₀
  let B := (univ : Finset (Fin (2 * q))).toList.filter fun i => i.val % 2 ≠ 0 ∧ i ≠ y₀
  have hA : ∀ a, a ∈ A ↔ a.val % 2 = 0 ∧ a ≠ x₀ := fun a => by simp [A]
  have hB : ∀ a, a ∈ B ↔ a.val % 2 ≠ 0 ∧ a ≠ y₀ := fun a => by simp [B]
  have hAn : A.Nodup := (nodup_toList _).filter _
  have hBn : B.Nodup := (nodup_toList _).filter _
  have hnd : (x₀ :: (A ++ y₀ :: B)).Nodup := by
    rw [List.nodup_cons]
    constructor
    · rw [List.mem_append, List.mem_cons, hA, hB]
      rintro (h | h | h)
      · exact h.2 rfl
      · exact absurd (congrArg Fin.val h) (by simp [x₀, y₀])
      · exact h.1 rfl
    · refine hAn.append (List.nodup_cons.2 ⟨fun h => ((hB _).1 h).2 rfl, hBn⟩) ?_
      intro a h1 h2
      have g1 := ((hA a).1 h1).1
      rcases List.mem_cons.1 h2 with rfl | h2
      · simp [y₀] at g1
      · exact ((hB a).1 h2).1 g1
  have hmem : ∀ x, x ∈ x₀ :: (A ++ y₀ :: B) := by
    intro x
    rw [List.mem_cons, List.mem_append, List.mem_cons, hA, hB]
    by_cases h1 : x = x₀
    · exact Or.inl h1
    · by_cases h2 : x = y₀
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : x.val % 2 = 0
        · exact Or.inr (Or.inl ⟨h3, h1⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, h2⟩))
  have h3 : 3 ≤ (x₀ :: (A ++ y₀ :: B)).length := by
    have e1 : (x₀ :: (A ++ y₀ :: B)).toFinset = univ :=
      eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem x)
    rw [← List.toFinset_card_of_nodup hnd, e1, card_univ, Fintype.card_fin]
    omega
  refine ⟨X, C, edgeSet (carcs (x₀ :: (A ++ y₀ :: B))), hC, tour_of_list hnd hmem h3, ?_, ?_, ?_⟩
  · show length C = 2 * q
    unfold length
    rw [sum_congr rfl hlen1, sum_const, hC.card, Fintype.card_fin]
    simp
  · refine (length_edgeSet _).trans ?_
    show cost _ (arcs x₀ (A ++ y₀ :: B) x₀) ≤ 2
    rw [arcs_mid, cost_append]
    have g1 := side 0 A x₀ y₀ (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [X, x₀]
      · simp [X, ((hA a).1 ha).1]) (by simp [X, y₀])
    have g2 := side 1 B y₀ x₀ (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [X, y₀]
      · have := ((hB a).1 ha).1
        simp only [X]
        rw [ite_eq_right this]) (by simp [X, x₀])
    linarith
  · intro T hT
    show (2 * q : ℝ) - #(T \ C) ≤ length T
    have h1 : #(T \ C) + #(T ∩ C) = 2 * q := by
      rw [card_sdiff_add_card_inter, hT.card, Fintype.card_fin]
    have h2 : (#(T ∩ C) : ℝ) ≤ length T := by
      have e1 : (#(T ∩ C) : ℝ) = ∑ x ∈ T ∩ C, len x := by
        rw [sum_congr rfl fun x hx => hlen1 x (mem_inter.1 hx).2]; simp
      rw [e1]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => len_nonneg x
    have h3 : ((#(T \ C) + #(T ∩ C) : ℕ) : ℝ) = 2 * q := by rw [h1]; push_cast; ring
    push_cast at h3
    linarith

end Added

end TourSuperclass

#print axioms TourSuperclass.Added.added_edges
#print axioms TourSuperclass.Added.added_edges_line
