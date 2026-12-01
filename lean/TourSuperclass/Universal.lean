import TourSuperclass.Added
import TourSuperclass.GoodStart

/-!
Sets of pairs that contain a good tour for every weighting of a graph
(`open/edge_addition/UNIVERSAL.md`).

A weighting of a graph `S` is given by its metric: `GraphMetric S M` says that the distances of `M` are the
lengths of walks in `S`, each edge having the length of its ends' distance. Distances may be `0`.
-/

open Finset

namespace TourSuperclass

open Winding Added

namespace Universal

set_option linter.unusedSectionVars false

/-- `M` is a shortest-path metric of a weighting of `S`. -/
def GraphMetric {V : Type*} (S : SimpleGraph V) (M : PseudoMetricSpace V) : Prop :=
  ∀ x y, ∃ q : S.Walk x y, (q.darts.map fun d => M.dist d.fst d.snd).sum ≤ M.dist x y

/-- `G` contains, for every weighting of `S`, a tour within a factor `c` of optimal. -/
def Good {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V) (c : ℝ) (G : Finset (Sym2 V)) : Prop :=
  ∀ M : PseudoMetricSpace V, GraphMetric S M → ∀ T₀, IsTour T₀ →
    ∃ T, IsTour T ∧ T ⊆ G ∧ @length V M T ≤ c * @length V M T₀

lemma acon {V : Type*} {x : V} {l : List V} {y z : V} : arcs x (l ++ [y]) z = arcs x l y ++ [(y, z)] := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp [arcs, ih]

lemma amid {V : Type*} (x : V) (A : List V) (z : V) (B : List V) (y : V) :
    arcs x (A ++ z :: B) y = arcs x A z ++ arcs z B y := by
  induction A generalizing x with
  | nil => rfl
  | cons w A ih => simp [arcs, ih]

/-! ### Kalmanson's inequalities -/

section Kalmanson

variable {d : ℕ → ℕ → ℝ}

lemma carcs_rot {V : Type*} (d : V → V → ℝ) (A B : List V) (l : V) :
    cost d (carcs (A ++ l :: B)) = cost d (carcs (l :: (B ++ A))) := by
  cases A with
  | nil => simp
  | cons a A =>
    show cost d (arcs a (A ++ l :: B) a) = cost d (arcs l (B ++ a :: A) l)
    rw [amid, amid, cost_append, cost_append, add_comm]

/-- Visiting `0, 1, …, m` in order is cheapest. -/
lemma kalmanson_list (hs : ∀ i j, d i j = d j i) (h0 : ∀ i, d i i = 0)
    (h1 : ∀ i j k l, i < j → j < k → k < l → d i j + d k l ≤ d i k + d j l)
    (h2 : ∀ i j k l, i < j → j < k → k < l → d i l + d j k ≤ d i k + d j l) (m : ℕ) :
    ∀ t : List ℕ, t.Nodup → (∀ x, x ∈ t ↔ x ≤ m) →
      (∑ i ∈ range m, d i (i + 1)) + d m 0 ≤ cost d (carcs t) := by
  induction m with
  | zero =>
    intro t ht hm
    have : t.Perm [0] := (List.perm_ext_iff_of_nodup ht (by simp)).2 fun x => by rw [hm]; simp
    rw [List.perm_singleton.1 this]
    simp [carcs, arcs]
  | succ m ih =>
    intro t ht hm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hm (m + 1)).2 le_rfl)
    rw [carcs_rot]
    have hperm : (A ++ (m + 1) :: B).Perm ((m + 1) :: (B ++ A)) := by
      have := List.perm_append_comm (l₁ := A) (l₂ := (m + 1) :: B)
      simpa using this
    have hnd := hperm.nodup_iff.1 ht
    have hmem : ∀ x, x ∈ B ++ A ↔ x ≤ m := by
      intro x
      have e := (hperm.mem_iff (a := x)).symm.trans (hm x)
      rw [List.mem_cons] at e
      constructor
      · intro hx
        have h := e.1 (Or.inr hx)
        have : x ≠ m + 1 := by rintro rfl; exact (List.nodup_cons.1 hnd).1 hx
        omega
      · intro hx
        rcases e.2 (by omega) with h | h
        · omega
        · exact h
    have hih := ih (B ++ A) (List.nodup_cons.1 hnd).2 hmem
    rw [sum_range_succ]
    -- the smallest detour is between `m` and `0`
    have detour : ∀ p q, p ≤ m → q ≤ m → (p = q → m = 0) →
        d m (m + 1) + d (m + 1) 0 - d m 0 ≤ d p (m + 1) + d (m + 1) q - d p q := by
      have key : ∀ p q, p < q → q ≤ m →
          d m (m + 1) + d (m + 1) 0 - d m 0 ≤ d p (m + 1) + d (m + 1) q - d p q := by
        intro p q hpq hq
        have a1 : d q (m + 1) - d p q ≥ d m (m + 1) - d p m := by
          rcases hq.lt_or_eq with h | h
          · have := h1 p q m (m + 1) hpq h (by omega); linarith
          · rw [h]
        have a2 : d p (m + 1) - d p m ≥ d 0 (m + 1) - d 0 m := by
          rcases Nat.eq_zero_or_pos p with h | h
          · rw [h]
          · have := h2 0 p m (m + 1) h (by omega) (by omega); linarith
        have := hs (m + 1) q
        have := hs (m + 1) 0
        have := hs m 0
        linarith
      intro p q hp hq hne
      rcases Nat.lt_trichotomy p q with h | h | h
      · exact key p q h hq
      · have hm0 := hne h
        obtain rfl : p = 0 := by omega
        obtain rfl : q = 0 := by omega
        subst hm0
        exact le_rfl
      · have := key q p h hp
        have := hs p q
        have := hs (m + 1) p
        have := hs (m + 1) q
        linarith
    generalize hR : B ++ A = R at *
    cases R with
    | nil => exact absurd ((hmem 0).2 (by omega)) (by simp)
    | cons p R =>
      rcases List.eq_nil_or_concat R with rfl | ⟨R', q, rfl⟩
      · have hm0 : m = 0 := by
          have a := (hmem m).2 le_rfl
          have b := (hmem 0).2 (by omega)
          simp only [List.mem_singleton] at a b
          omega
        have h := detour p p ((hmem p).1 (by simp)) ((hmem p).1 (by simp)) fun _ => hm0
        simp only [carcs, arcs, cost_cons, cost_nil, add_zero] at hih ⊢
        have := hs (m + 1) p
        linarith
      · rw [List.concat_eq_append] at *
        have hpq : p ≠ q := by
          rintro rfl
          have := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
          exact this (by simp)
        have h := detour p q ((hmem p).1 (by simp)) ((hmem q).1 (by simp)) fun e => absurd e hpq
        have e1 : cost d (carcs (p :: (R' ++ [q]))) = cost d (arcs p R' q) + d q p := by
          show cost d (arcs p (R' ++ [q]) p) = _
          rw [acon, cost_append]; simp
        have e2 : cost d (carcs ((m + 1) :: p :: (R' ++ [q]))) =
            d (m + 1) p + (cost d (arcs p R' q) + d q (m + 1)) := by
          show cost d (arcs (m + 1) (p :: (R' ++ [q])) (m + 1)) = _
          simp only [arcs, cost_cons]
          rw [acon, cost_append]; simp
        rw [e1] at hih
        rw [e2]
        have := hs (m + 1) p
        have := hs (m + 1) q
        have := hs q p
        linarith

/-- **Kalmanson's theorem.** If the points `0, …, n - 1` satisfy the four-point inequalities, the tour in
this order is optimal. -/
theorem kalmanson {n : ℕ} (hn : 3 ≤ n) [M : PseudoMetricSpace (Fin n)]
    (h1 : ∀ i j k l : Fin n, i < j → j < k → k < l → dist i j + dist k l ≤ dist i k + dist j l)
    (h2 : ∀ i j k l : Fin n, i < j → j < k → k < l → dist i l + dist j k ≤ dist i k + dist j l) :
    IsTour (edgeSet (carcs (List.finRange n))) ∧
      ∀ T : Finset (Sym2 (Fin n)), IsTour T → length (edgeSet (carcs (List.finRange n))) ≤ length T := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨tour_of_list (t := List.finRange n) (List.nodup_finRange n) (fun x => List.mem_finRange x)
    (by rw [List.length_finRange]; exact hn), fun T hT => ?_⟩
  let x : ℕ → Fin n := fun i => if h : i < n then ⟨i, h⟩ else ⟨n - 1, by omega⟩
  have hx : ∀ i (h : i < n), x i = ⟨i, h⟩ := fun i h => by simp [x, h]
  -- distances beyond the range are extended linearly, so that the inequalities still hold
  let d : ℕ → ℕ → ℝ := fun i j => dist (x i) (x j)
  have hd1 : ∀ i j k l, i < j → j < k → k < l → d i j + d k l ≤ d i k + d j l := by
    intro i j k l hij hjk hkl
    by_cases hl : l < n
    · simp only [d]
      rw [hx i (by omega), hx j (by omega), hx k (by omega), hx l hl]
      exact h1 _ _ _ _ hij hjk hkl
    · by_cases hk : k < n - 1
      · have e : x l = ⟨n - 1, by omega⟩ := by simp [x, hl]
        simp only [d]
        rw [e, hx i (by omega), hx j (by omega), hx k (by omega)]
        exact h1 _ _ _ _ hij hjk (Fin.mk_lt_mk.2 hk)
      · have e : x k = x l := by
          have e1 : x l = ⟨n - 1, by omega⟩ := by simp [x, hl]
          rw [e1]
          by_cases h : k < n
          · rw [hx k h]; exact Fin.ext (by simp; omega)
          · simp [x, h]
        simp only [d]
        rw [e, dist_self, add_zero]
        have := dist_triangle (x i) (x l) (x j)
        have := dist_comm (x l) (x j)
        linarith
  have hd2 : ∀ i j k l, i < j → j < k → k < l → d i l + d j k ≤ d i k + d j l := by
    intro i j k l hij hjk hkl
    by_cases hl : l < n
    · simp only [d]
      rw [hx i (by omega), hx j (by omega), hx k (by omega), hx l hl]
      exact h2 _ _ _ _ hij hjk hkl
    · by_cases hk : k < n - 1
      · have e : x l = ⟨n - 1, by omega⟩ := by simp [x, hl]
        simp only [d]
        rw [e, hx i (by omega), hx j (by omega), hx k (by omega)]
        exact h2 _ _ _ _ hij hjk (Fin.mk_lt_mk.2 hk)
      · have e : x k = x l := by
          have e1 : x l = ⟨n - 1, by omega⟩ := by simp [x, hl]
          rw [e1]
          by_cases h : k < n
          · rw [hx k h]; exact Fin.ext (by simp; omega)
          · simp [x, h]
        simp only [d]
        rw [e]
  obtain ⟨n', _, g, hn', rfl⟩ := hT
  rw [length_tour hn' g]
  obtain ⟨l, l1, l2, l3⟩ := exists_round g (⟨0, by omega⟩ : Fin n)
  have hl := kalmanson_list (d := d) (fun i j => dist_comm _ _) (fun i => dist_self _) hd1 hd2 (n - 1)
    (((⟨0, by omega⟩ : Fin n) :: l).map Fin.val)
    ((List.nodup_cons.2 ⟨fun h => (l2 _).1 h rfl, l1⟩).map Fin.val_injective)
    (fun i => by
      constructor
      · intro h
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        have := j.isLt; omega
      · intro h
        refine List.mem_map.2 ⟨⟨i, by omega⟩, ?_, rfl⟩
        rw [List.mem_cons, l2]
        exact em _)
  have hcm : ∀ (t : List (Fin n)) (a b : Fin n), cost d (arcs a.val (t.map Fin.val) b.val) =
      cost (fun x y : Fin n => dist x y) (arcs a t b) := by
    intro t
    induction t with
    | nil =>
      intro a b
      simp only [List.map_nil, arcs, cost_cons, cost_nil, d]
      rw [hx a.val a.isLt, hx b.val b.isLt]
    | cons z t ih =>
      intro a b
      simp only [List.map_cons, arcs, cost_cons, ih, d]
      rw [hx a.val a.isLt, hx z.val z.isLt]
  have e1 : cost d (carcs (((⟨0, by omega⟩ : Fin n) :: l).map Fin.val)) = total g := by
    rw [← l3]
    exact hcm l _ _
  rw [e1] at hl
  refine (length_edgeSet _).trans (le_trans ?_ hl)
  -- the cost of the order `0, …, n - 1`
  have hseq : ∀ k, ∀ y : Fin n, (hk : k + 1 ≤ n) →
      cost d (arcs 0 ((List.range k).map (· + 1)) y.val) = (∑ i ∈ range k, d i (i + 1)) + d k y.val := by
    intro k
    induction k with
    | zero => intro y _; simp [arcs]
    | succ k ih =>
      intro y hk
      rw [List.range_succ, List.map_append, List.map_singleton, acon, cost_append, sum_range_succ]
      have := ih ⟨k + 1, by omega⟩ (by omega)
      simp only at this
      rw [this]
      simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e2 : (List.finRange (m + 1)) = 0 :: (List.finRange m).map Fin.succ := List.finRange_succ
  rw [e2]
  have e3 : ((List.finRange m).map Fin.succ).map Fin.val = (List.range m).map (· + 1) := by
    rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have h3 := hseq m (0 : Fin (m + 1)) le_rfl
  have h4 := hcm ((List.finRange m).map Fin.succ) 0 0
  rw [e3] at h4
  show cost _ (arcs 0 ((List.finRange m).map Fin.succ) 0) ≤ _
  rw [← h4]
  exact le_of_eq h3

end Kalmanson

/-! ### Tools -/

section Tools

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A tour crosses every cut at least twice. -/
lemma two_le_cross {T : Finset (Sym2 V)} (hT : IsTour T) {P : V → Prop} [DecidablePred P] {x y : V}
    (hx : P x) (hy : ¬ P y) :
    2 ≤ #{e ∈ T | (∃ u ∈ e, P u) ∧ ∃ u ∈ e, ¬ P u} := by
  obtain ⟨n, _, f, hn, rfl⟩ := hT
  have walk : ∀ (Q : V → Prop), (∃ z, Q z) → (∃ z, ¬ Q z) → ∃ z : ZMod n, Q (f z) ∧ ¬ Q (f (z + 1)) := by
    rintro Q ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hno
    push Not at hno
    have : ∀ k : ℕ, Q (f (f.symm a + (k : ZMod n))) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have := hno _ ih
        rw [add_assoc] at this
        push_cast
        exact this
    refine hb ?_
    have h := this (f.symm b - f.symm a).val
    rwa [ZMod.natCast_val, ZMod.cast_id, add_sub_cancel, Equiv.apply_symm_apply] at h
  obtain ⟨z, z1, z2⟩ := walk P ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨w, w1, w2⟩ := walk (fun v => ¬ P v) ⟨y, hy⟩ ⟨x, by simpa using hx⟩
  have hzw : s(f z, f (z + 1)) ≠ s(f w, f (w + 1)) := by
    intro h
    have : z = w := edge_inj hn f h
    rw [this] at z1
    exact w1 z1
  rw [← card_pair hzw]
  refine card_le_card fun e he => ?_
  rcases mem_insert.1 he with rfl | he
  · exact mem_filter.2 ⟨mem_image.2 ⟨z, mem_univ _, rfl⟩, ⟨_, Sym2.mem_mk_left _ _, z1⟩,
      ⟨_, Sym2.mem_mk_right _ _, z2⟩⟩
  · rw [mem_singleton.1 he]
    exact mem_filter.2 ⟨mem_image.2 ⟨w, mem_univ _, rfl⟩, ⟨_, Sym2.mem_mk_right _ _, not_not.1 w2⟩,
      ⟨_, Sym2.mem_mk_left _ _, w1⟩⟩

/-- Integer points with the maximum distance. -/
abbrev Pt := ℤ × ℤ

/-- Pull back the maximum distance. -/
abbrev pull {V : Type*} (X : V → Pt) : PseudoMetricSpace V := PseudoMetricSpace.induced X inferInstance

/-- Distance in integers. -/
def D (p q : Pt) : ℕ := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs

lemma pull_dist {V : Type*} (X : V → Pt) (x y : V) : (pull X).dist x y = (D (X x) (X y) : ℝ) := by
  show max (dist (X x).1 (X y).1) (dist (X x).2 (X y).2) = _
  rw [Int.dist_eq, Int.dist_eq]
  unfold D
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast
  rfl

/-- The corners of a 4-cycle. -/
def c4 : Fin 4 → Pt := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- Going round four places. -/
lemma tour4 (ψ : V → Fin 4) (r : Fin 4 → V) (hr : ∀ k, ψ (r k) = k) :
    ∃ T, IsTour T ∧ @length V (pull (c4 ∘ ψ)) T ≤ 4 := by
  letI := pull (c4 ∘ ψ)
  have hd : ∀ x y : V, dist x y = (D (c4 (ψ x)) (c4 (ψ y)) : ℝ) := fun x y => pull_dist _ x y
  let A : Fin 4 → List V := fun k => univ.toList.filter fun x => ψ x = k ∧ x ≠ r k
  have hA : ∀ k x, x ∈ A k ↔ ψ x = k ∧ x ≠ r k := fun k x => by simp [A]
  have hAn : ∀ k, (A k).Nodup := fun k => (nodup_toList _).filter _
  have hP : ∀ k x, x ∈ r k :: A k ↔ ψ x = k := by
    intro k x
    rw [List.mem_cons, hA]
    constructor
    · rintro (rfl | h)
      · exact hr k
      · exact h.1
    · intro h
      by_cases hx : x = r k
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  have hPn : ∀ k, (r k :: A k).Nodup := fun k =>
    List.nodup_cons.2 ⟨fun h => ((hA k _).1 h).2 rfl, hAn k⟩
  have piece : ∀ k (L : List V) (x y : V), (∀ z ∈ x :: L, ψ z = k) →
      cost (fun x y : V => dist x y) (arcs x L y) = (D (c4 k) (c4 (ψ y)) : ℝ) := by
    intro k L
    induction L with
    | nil =>
      intro x y h
      simp only [arcs, cost_cons, cost_nil, add_zero, hd]
      rw [h x (by simp)]
    | cons z L ih =>
      intro x y h
      simp only [arcs, cost_cons, hd]
      have := ih z y fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [h x (by simp), h z (by simp)]
      simp only [hd] at this
      rw [this]
      simp [D]
  let t : List V := (r 0 :: A 0) ++ ((r 1 :: A 1) ++ ((r 2 :: A 2) ++ (r 3 :: A 3)))
  have dis : ∀ k l, k ≠ l → List.Disjoint (r k :: A k) (r l :: A l) := fun k l hkl x h1 h2 =>
    hkl (((hP k x).1 h1).symm.trans ((hP l x).1 h2))
  have htn : t.Nodup := by
    refine (hPn 0).append ((hPn 1).append ((hPn 2).append (hPn 3) (dis 2 3 (by decide))) ?_) ?_
    · exact List.disjoint_append_right.2 ⟨dis 1 2 (by decide), dis 1 3 (by decide)⟩
    · exact List.disjoint_append_right.2 ⟨dis 0 1 (by decide),
        List.disjoint_append_right.2 ⟨dis 0 2 (by decide), dis 0 3 (by decide)⟩⟩
  have htm : ∀ x, x ∈ t := by
    intro x
    simp only [t, List.mem_append, hP]
    generalize ψ x = k
    revert k; decide
  have h3 : 3 ≤ t.length := by
    simp only [t, List.length_append, List.length_cons]; omega
  refine ⟨edgeSet (carcs t), tour_of_list htn htm h3, (length_edgeSet _).trans ?_⟩
  have e : carcs t = arcs (r 0) (A 0) (r 1) ++ (arcs (r 1) (A 1) (r 2) ++ (arcs (r 2) (A 2) (r 3) ++
      arcs (r 3) (A 3) (r 0))) := by
    show arcs (r 0) (A 0 ++ r 1 :: (A 1 ++ r 2 :: (A 2 ++ r 3 :: A 3))) (r 0) = _
    rw [amid, amid, amid]
  rw [e, cost_append, cost_append, cost_append,
    piece 0 (A 0) (r 0) (r 1) (fun z hz => (hP 0 z).1 hz), piece 1 (A 1) (r 1) (r 2) (fun z hz => (hP 1 z).1 hz),
    piece 2 (A 2) (r 2) (r 3) (fun z hz => (hP 2 z).1 hz), piece 3 (A 3) (r 3) (r 0) (fun z hz => (hP 3 z).1 hz),
    hr, hr, hr, hr]
  have : D (c4 0) (c4 1) = 1 ∧ D (c4 1) (c4 2) = 1 ∧ D (c4 2) (c4 3) = 1 ∧ D (c4 3) (c4 0) = 1 := by decide
  rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
  norm_num

/-- Turán's theorem for a set of pairs. -/
lemma turan {H : Finset (Sym2 V)} {r : ℕ} (hr : 1 ≤ r) (hV : 1 ≤ Fintype.card V)
    (hind : ∀ I : Finset V, #I = r + 1 → ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ s(a, b) ∈ H) :
    Fintype.card V * Fintype.card V ≤ 2 * r * #H + r * Fintype.card V := by
  classical
  have hfree : (missing H).CliqueFree (r + 1) := by
    intro I hI
    obtain ⟨a, ha, b, hb, hab, h⟩ := hind I hI.card_eq
    have h1 : (missing H).Adj a b := hI.isClique ha hb hab
    rw [missing, SimpleGraph.fromEdgeSet_adj] at h1
    exact h1.1 h
  have h1 := hfree.card_edgeFinset_le
  have h2 := SimpleGraph.mul_turanNumber_le (n := Fintype.card V) (r := r)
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
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have h4 := choose_two_mul k
  rw [hk] at h1 h2 h3 ⊢
  simp only [Nat.add_sub_cancel] at h2
  have h5 : 2 * (b + 1) * ((k + 1).choose 2) ≤ b * (k + 1) ^ 2 + 2 * (b + 1) * #H := by
    have h6 := Nat.mul_le_mul_left (2 * (b + 1)) (h3.trans (Nat.add_le_add_right h1 _))
    rw [Nat.mul_add (2 * (b + 1))] at h6
    exact h6.trans (Nat.add_le_add_right h2 _)
  nlinarith

end Tools

/-! ### The graph `K(2, n)` -/

section K2n

variable {n : ℕ}

abbrev W (n : ℕ) := Fin n ⊕ Bool

/-- `K(2, n)`: leaves on the left, the two hubs on the right. -/
abbrev K2 (n : ℕ) : SimpleGraph (W n) := completeBipartiteGraph (Fin n) Bool

abbrev leaf (i : Fin n) : W n := .inl i
abbrev hub (b : Bool) : W n := .inr b

lemma adj_lh (i : Fin n) (b : Bool) : (K2 n).Adj (leaf i) (hub b) := by simp [K2]

/-- A metric on `K(2, n)` is a graph metric if every distance is that of a walk through hubs. -/
lemma gm_k2 (X : W n → Pt)
    (h : ∀ x y : W n, x = y ∨ (K2 n).Adj x y ∨
      (∃ z, (K2 n).Adj x z ∧ (K2 n).Adj z y ∧ D (X x) (X z) + D (X z) (X y) ≤ D (X x) (X y))) :
    GraphMetric (K2 n) (pull X) := by
  intro x y
  rcases h x y with rfl | h | ⟨z, h1, h2, h3⟩
  · exact ⟨.nil, by simp [pull_dist]⟩
  · exact ⟨.cons h .nil, by simp⟩
  · refine ⟨.cons h1 (.cons h2 .nil), ?_⟩
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, pull_dist]
    exact_mod_cast h3

/-- The pairs of leaves in `G`. -/
def leafPairs (G : Finset (Sym2 (W n))) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => ¬ e.IsDiag ∧ e.map Sum.inl ∈ G

lemma mem_leafPairs {G : Finset (Sym2 (W n))} {a b : Fin n} (hab : a ≠ b) :
    s(a, b) ∈ leafPairs G ↔ s(leaf a, leaf b) ∈ G := by
  simp [leafPairs, hab]

lemma leafPairs_le (G : Finset (Sym2 (W n))) : #(leafPairs G) ≤ #G :=
  card_le_card_of_injOn (Sym2.map Sum.inl) (fun _ he => (mem_filter.1 he).2.2)
    ((Sym2.map.injective Sum.inl_injective).injOn)

/-- **Any constant factor needs quadratically many pairs.** -/
theorem k2_factor {c : ℕ} (hn : c + 3 ≤ n) {G : Finset (Sym2 (W n))} (hG : Good (K2 n) c G) :
    n * n ≤ 2 * (c + 1) * #G + (c + 1) * n := by
  classical
  have key : ∀ I : Finset (Fin n), #I = c + 1 + 1 → ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ s(a, b) ∈ leafPairs G := by
    intro I hI
    by_contra hno
    push Not at hno
    have hind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → s(leaf a, leaf b) ∉ G := fun a ha b hb hab h =>
      hno a ha b hb hab ((mem_leafPairs hab).2 h)
    -- `I` at one hub, the other leaves at the other
    let X : W n → Pt := fun x => match x with
      | .inl i => if i ∈ I then (0, 0) else (1, 0)
      | .inr b => if b then (1, 0) else (0, 0)
    have hX : ∀ x, X x = (0, 0) ∨ X x = (1, 0) := by
      rintro (i | b)
      · by_cases h : i ∈ I <;> simp [X, h]
      · cases b <;> simp [X]
    have gm : GraphMetric (K2 n) (pull X) := by
      refine gm_k2 X ?_
      have mid : ∀ i j : Fin n, ∃ b : Bool, D (X (leaf i)) (X (hub b)) + D (X (hub b)) (X (leaf j)) ≤
          D (X (leaf i)) (X (leaf j)) := by
        intro i j
        by_cases hi : i ∈ I
        · exact ⟨false, by by_cases hj : j ∈ I <;> simp [X, hi, hj, D]⟩
        · exact ⟨true, by by_cases hj : j ∈ I <;> simp [X, hi, hj, D]⟩
      obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rintro (i | b) (j | b')
      · obtain ⟨b, hb⟩ := mid i j
        exact Or.inr (Or.inr ⟨hub b, adj_lh i b, (adj_lh j b).symm, hb⟩)
      · exact Or.inr (Or.inl (adj_lh i b'))
      · exact Or.inr (Or.inl (adj_lh j b).symm)
      · by_cases hbb : b = b'
        · exact Or.inl (by rw [hbb])
        · refine Or.inr (Or.inr ⟨leaf i₀, (adj_lh i₀ b).symm, adj_lh i₀ b', ?_⟩)
          by_cases h : i₀ ∈ I <;> cases b <;> cases b' <;> simp [X, h, D] at hbb ⊢
    obtain ⟨o, ho⟩ : ∃ o, o ∉ I := by
      by_contra hall
      push Not at hall
      have : I = univ := eq_univ_iff_forall.2 hall
      rw [this, card_univ, Fintype.card_fin] at hI
      omega
    letI : PseudoMetricSpace (W n) := pull X
    have hd : ∀ x y : W n, dist x y = (D (X x) (X y) : ℝ) := fun x y => pull_dist X x y
    -- a tour of length `2`
    have hopt : ∃ T : Finset (Sym2 (W n)), IsTour T ∧ length T ≤ 2 := by
      have side : ∀ (p : Pt) (L : List (W n)) (x y : W n), (∀ z ∈ x :: L, X z = p) →
          cost (fun x y : W n => dist x y) (arcs x L y) = (D p (X y) : ℝ) := by
        intro p L
        induction L with
        | nil =>
          intro x y h
          simp only [arcs, cost_cons, cost_nil, add_zero, hd]
          rw [h x (by simp)]
        | cons z L ih =>
          intro x y h
          have := ih z y fun w hw => h w (List.mem_cons_of_mem _ hw)
          simp only [hd] at this
          simp only [arcs, cost_cons, hd]
          rw [h x (by simp), h z (by simp), this]
          simp [D]
      let A : List (W n) := univ.toList.filter fun x => X x = (0, 0) ∧ x ≠ hub false
      let B : List (W n) := univ.toList.filter fun x => X x = (1, 0) ∧ x ≠ hub true
      have hA : ∀ x, x ∈ A ↔ X x = (0, 0) ∧ x ≠ hub false := fun x => by simp [A]
      have hB : ∀ x, x ∈ B ↔ X x = (1, 0) ∧ x ≠ hub true := fun x => by simp [B]
      have hf : X (hub false) = (0, 0) := by simp [X]
      have ht : X (hub true) = (1, 0) := by simp [X]
      have hAs : ∀ z ∈ hub false :: A, X z = (0, 0) := fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hf
        · exact ((hA z).1 hz).1
      have hBs : ∀ z ∈ hub true :: B, X z = (1, 0) := fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ht
        · exact ((hB z).1 hz).1
      have hnd : (hub false :: (A ++ hub true :: B)).Nodup := by
        have : ((hub false :: A) ++ (hub true :: B)).Nodup := by
          refine (List.nodup_cons.2 ⟨fun h => ((hA _).1 h).2 rfl, (nodup_toList _).filter _⟩).append
            (List.nodup_cons.2 ⟨fun h => ((hB _).1 h).2 rfl, (nodup_toList _).filter _⟩) ?_
          intro z h1 h2
          have := (hAs z h1).symm.trans (hBs z h2)
          simp at this
        simpa using this
      have hmem : ∀ x, x ∈ hub false :: (A ++ hub true :: B) := by
        intro x
        rw [List.mem_cons, List.mem_append, List.mem_cons, hA, hB]
        by_cases h1 : x = hub false
        · exact Or.inl h1
        · by_cases h2 : x = hub true
          · exact Or.inr (Or.inr (Or.inl h2))
          · rcases hX x with h | h
            · exact Or.inr (Or.inl ⟨h, h1⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨h, h2⟩))
      have h3 : 3 ≤ (hub false :: (A ++ hub true :: B)).length := by
        have e1 : (hub false :: (A ++ hub true :: B)).toFinset = univ :=
          eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem x)
        rw [← List.toFinset_card_of_nodup hnd, e1, card_univ, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_bool]
        omega
      refine ⟨edgeSet (carcs (hub false :: (A ++ hub true :: B))), tour_of_list hnd hmem h3, (length_edgeSet _).trans ?_⟩
      show cost _ (arcs (hub false) (A ++ hub true :: B) (hub false)) ≤ 2
      rw [amid, cost_append, side _ A _ _ hAs, side _ B _ _ hBs, hf, ht]
      norm_num [D]
    obtain ⟨T₀, hT₀, hT₀l⟩ := hopt
    obtain ⟨T, hT, hTG, hTl⟩ := hG (pull X) gm T₀ hT₀
    -- edges of `T` at `I`
    have hleafI : ∀ i ∈ I, X (leaf i) = (0, 0) := fun i hi => by simp [X, hi]
    let F : Finset (Sym2 (W n)) := I.biUnion fun i => T.filter fun e => leaf i ∈ e
    have hF : #F = 2 * #I := by
      rw [card_biUnion]
      · have h2 : ∀ i ∈ I, #{e ∈ T | leaf i ∈ e} = 2 := fun i _ => hT.deg_eq (leaf i)
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      · intro a ha b hb hab
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨t1, e1⟩ := mem_filter.1 h1
        obtain ⟨_, e2⟩ := mem_filter.1 h2
        have hne : leaf a ≠ leaf b := fun h => hab (Sum.inl_injective h)
        have : e = s(leaf a, leaf b) := ((Sym2.mem_and_mem_iff hne).1 ⟨e1, e2⟩)
        rw [this] at t1
        exact hind a ha b hb hab (hTG t1)
    have hFT : F ⊆ T := biUnion_subset.2 fun i _ => filter_subset _ _
    have hFu : #(F.filter fun e => hub false ∈ e) ≤ 2 := by
      rw [← hT.deg_eq (hub false)]
      exact card_le_card fun e he => mem_filter.2 ⟨hFT (mem_filter.1 he).1, (mem_filter.1 he).2⟩
    have hsplit := card_filter_add_card_filter_not (s := F) fun e => hub false ∈ e
    have hone : ∀ e ∈ F.filter (fun e => ¬ hub false ∈ e), 1 ≤ len e := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨i, hi, h3⟩ := mem_biUnion.1 h1
      obtain ⟨hT', h4⟩ := mem_filter.1 h3
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h4
      rw [len_mk, hd, hleafI i hi]
      have hy : X y = (1, 0) := by
        rcases y with j | b
        · have hij : i ≠ j := fun h => hT.loopless _ hT' (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
          have hj : j ∉ I := fun hj => hind i hi j hj hij (hTG hT')
          simp [X, hj]
        · cases b
          · exact absurd (Sym2.mem_mk_right _ _) h2
          · simp [X]
      rw [hy]; norm_num [D]
    have hlow : ((#(F.filter fun e => ¬ hub false ∈ e) : ℕ) : ℝ) ≤ length T := by
      have e1 : ((#(F.filter fun e => ¬ hub false ∈ e) : ℕ) : ℝ) =
          ∑ e ∈ F.filter (fun e => ¬ hub false ∈ e), (1 : ℝ) := by simp
      rw [e1]
      refine (sum_le_sum hone).trans ?_
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hFT) fun x _ _ => len_nonneg x
    have hcount : 2 * c + 2 ≤ #(F.filter fun e => ¬ hub false ∈ e) := by omega
    have hcount' : ((2 * c + 2 : ℕ) : ℝ) ≤ ((#(F.filter fun e => ¬ hub false ∈ e) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    push_cast at hcount'
    have hTl' : length T ≤ c * length T₀ := hTl
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  have h := turan (H := leafPairs G) (r := c + 1) (by omega) (by rw [Fintype.card_fin]; omega) key
  rw [Fintype.card_fin] at h
  have := Nat.mul_le_mul_left (2 * (c + 1)) (leafPairs_le G)
  omega

/-- **Below `3/2` almost all pairs of leaves are needed.** -/
theorem k2_tight {c : ℝ} (hc : c < 3 / 2) {G : Finset (Sym2 (W n))} (hG : Good (K2 n) c G) :
    n * (n - 2) ≤ 2 * #G := by
  classical
  -- no leaf misses two others
  have key : ∀ i a b : Fin n, i ≠ a → i ≠ b → a ≠ b →
      s(leaf i, leaf a) ∈ G ∨ s(leaf i, leaf b) ∈ G := by
    intro i a b hia hib hab
    by_contra hno
    push Not at hno
    let ψ : W n → Fin 4 := fun x => match x with
      | .inl j => if j = i then 0 else if j = a then 1 else if j = b then 3 else 2
      | .inr h => if h then 2 else 0
    let X : W n → Pt := c4 ∘ ψ
    have pi : ψ (leaf i) = 0 := by simp [ψ]
    have pa : ψ (leaf a) = 1 := by simp [ψ, hia.symm]
    have pb : ψ (leaf b) = 3 := by simp [ψ, hib.symm, hab.symm]
    have pu : ψ (hub false) = 0 := by simp [ψ]
    have pv : ψ (hub true) = 2 := by simp [ψ]
    have gm : GraphMetric (K2 n) (pull X) := by
      refine gm_k2 X ?_
      have c1 : ∀ p q : Fin 4, (p = q → p ≠ 1 ∧ p ≠ 3) → D (c4 p) (c4 0) + D (c4 0) (c4 q) ≤ D (c4 p) (c4 q) ∨
          D (c4 p) (c4 2) + D (c4 2) (c4 q) ≤ D (c4 p) (c4 q) := by decide
      rintro (j | h) (k | h')
      · by_cases hjk : j = k
        · exact Or.inl (by rw [hjk])
        have hne : ψ (leaf j) = ψ (leaf k) → ψ (leaf j) ≠ 1 ∧ ψ (leaf j) ≠ 3 := by
          have form : ∀ j : Fin n, (ψ (leaf j) = 1 → j = a) ∧ (ψ (leaf j) = 3 → j = b) := by
            intro j
            by_cases h1 : j = i
            · subst h1; rw [pi]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            · by_cases h2 : j = a
              · subst h2; rw [pa]; exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
              · by_cases h3 : j = b
                · subst h3; rw [pb]; exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
                · have : ψ (leaf j) = 2 := by simp [ψ, h1, h2, h3]
                  rw [this]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          intro h
          exact ⟨fun h1 => hjk (((form j).1 h1).trans ((form k).1 (h ▸ h1)).symm),
            fun h3 => hjk (((form j).2 h3).trans ((form k).2 (h ▸ h3)).symm)⟩
        rcases c1 (ψ (leaf j)) (ψ (leaf k)) hne with g | g
        · exact Or.inr (Or.inr ⟨hub false, adj_lh j _, (adj_lh k _).symm, by simpa only [X, Function.comp, pu] using g⟩)
        · exact Or.inr (Or.inr ⟨hub true, adj_lh j _, (adj_lh k _).symm, by simpa only [X, Function.comp, pv] using g⟩)
      · exact Or.inr (Or.inl (adj_lh j h'))
      · exact Or.inr (Or.inl (adj_lh k h).symm)
      · by_cases hh : h = h'
        · exact Or.inl (by rw [hh])
        · refine Or.inr (Or.inr ⟨leaf a, (adj_lh a h).symm, adj_lh a h', ?_⟩)
          simp only [X, Function.comp, pa]
          cases h <;> cases h' <;> simp only [pu, pv] <;> first | exact absurd rfl hh | decide
    letI : PseudoMetricSpace (W n) := pull X
    have hd : ∀ x y : W n, dist x y = (D (c4 (ψ x)) (c4 (ψ y)) : ℝ) := fun x y => pull_dist X x y
    obtain ⟨T₀, hT₀, hT₀l⟩ := tour4 ψ ![hub false, leaf a, hub true, leaf b] (by
      intro k; fin_cases k
      · exact pu
      · exact pa
      · exact pv
      · exact pb)
    obtain ⟨T, hT, hTG, hTl⟩ := hG (pull X) gm T₀ hT₀
    have hTl' : length T ≤ c * length T₀ := hTl
    have hT₀l' : length T₀ ≤ 4 := hT₀l
    -- an edge of `T` at `i` that leads to the other hub's place
    obtain ⟨e₀, he₀T, he₀i, he₀u⟩ : ∃ e ∈ T, leaf i ∈ e ∧ hub false ∉ e := by
      by_contra hall
      push Not at hall
      have h1 : (T.filter fun e => leaf i ∈ e) ⊆ {s(leaf i, hub false)} := by
        intro e he
        obtain ⟨g1, g2⟩ := mem_filter.1 he
        have hne : leaf i ≠ hub false := by simp
        rw [mem_singleton]
        exact (Sym2.mem_and_mem_iff hne).1 ⟨g2, hall e g1 g2⟩
      have h2 := card_le_card h1
      rw [card_singleton] at h2
      have := hT.deg_eq (leaf i)
      unfold deg at this
      omega
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 he₀i
    have hyψ : ψ y = 2 ∧ y ≠ leaf a ∧ y ≠ leaf b := by
      rcases y with j | h
      · have hji : j ≠ i := fun h => hT.loopless _ he₀T (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        have hja : j ≠ a := fun h => hno.1 (by rw [← h]; exact hTG he₀T)
        have hjb : j ≠ b := fun h => hno.2 (by rw [← h]; exact hTG he₀T)
        refine ⟨by simp [ψ, hji, hja, hjb], fun h => hja (Sum.inl_injective h), fun h => hjb (Sum.inl_injective h)⟩
      · cases h
        · exact absurd (Sym2.mem_mk_right _ _) he₀u
        · exact ⟨pv, by simp, by simp⟩
    have hpt : ∀ e ∈ T, ((if leaf a ∈ e then 1 else 0) + (if leaf b ∈ e then 1 else 0) +
        (if e = s(leaf i, y) then 2 else 0) : ℝ) ≤ len e := by
      intro e he
      have hψ1 : ∀ z, ψ z = 1 → z = leaf a := by
        rintro (j | h) hz
        · by_cases h1 : j = i
          · rw [h1, pi] at hz; exact absurd hz (by decide)
          · by_cases h2 : j = a
            · rw [h2]
            · by_cases h3 : j = b
              · rw [h3, pb] at hz; exact absurd hz (by decide)
              · have : ψ (leaf j) = 2 := by simp [ψ, h1, h2, h3]
                rw [this] at hz; exact absurd hz (by decide)
        · cases h
          · rw [pu] at hz; exact absurd hz (by decide)
          · rw [pv] at hz; exact absurd hz (by decide)
      have hψ3 : ∀ z, ψ z = 3 → z = leaf b := by
        rintro (j | h) hz
        · by_cases h1 : j = i
          · rw [h1, pi] at hz; exact absurd hz (by decide)
          · by_cases h2 : j = a
            · rw [h2, pa] at hz; exact absurd hz (by decide)
            · by_cases h3 : j = b
              · rw [h3]
              · have : ψ (leaf j) = 2 := by simp [ψ, h1, h2, h3]
                rw [this] at hz; exact absurd hz (by decide)
        · cases h
          · rw [pu] at hz; exact absurd hz (by decide)
          · rw [pv] at hz; exact absurd hz (by decide)
      have hab' : leaf a ≠ leaf b := fun h => hab (Sum.inl_injective h)
      have hia' : leaf i ≠ leaf a := fun h => hia (Sum.inl_injective h)
      have hib' : leaf i ≠ leaf b := fun h => hib (Sum.inl_injective h)
      by_cases h0 : e = s(leaf i, y)
      · subst h0
        have n1 : leaf a ∉ s(leaf i, y) := by
          rw [Sym2.mem_iff]; rintro (h | h)
          · exact hia' h.symm
          · exact hyψ.2.1 h.symm
        have n2 : leaf b ∉ s(leaf i, y) := by
          rw [Sym2.mem_iff]; rintro (h | h)
          · exact hib' h.symm
          · exact hyψ.2.2 h.symm
        rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left rfl, len_mk, hd, pi, hyψ.1]
        have : D (c4 0) (c4 2) = 2 := by decide
        rw [this]; norm_num
      · rw [ite_eq_right h0]
        have far : ∀ p q : Fin 4, p ≠ q → 1 ≤ D (c4 p) (c4 q) := by decide
        by_cases ha : leaf a ∈ e
        · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 ha
          have hza : z ≠ leaf a := fun h => hT.loopless _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
          rw [ite_eq_left ha, len_mk, hd, pa]
          by_cases hb : leaf b ∈ s(leaf a, z)
          · have hzb : z = leaf b := by
              rcases Sym2.mem_iff.1 hb with h | h
              · exact absurd h.symm hab'
              · exact h.symm
            rw [ite_eq_left hb, hzb, pb]
            have : D (c4 1) (c4 3) = 2 := by decide
            rw [this]; norm_num
          · rw [ite_eq_right hb]
            have := far 1 (ψ z) fun h => hza (hψ1 z h.symm)
            have : (1 : ℝ) ≤ (D (c4 1) (c4 (ψ z)) : ℝ) := by exact_mod_cast this
            linarith
        · rw [ite_eq_right ha]
          by_cases hb : leaf b ∈ e
          · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hb
            have hzb : z ≠ leaf b := fun h => hT.loopless _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
            rw [ite_eq_left hb, len_mk, hd, pb]
            have := far 3 (ψ z) fun h => hzb (hψ3 z h.symm)
            have : (1 : ℝ) ≤ (D (c4 3) (c4 (ψ z)) : ℝ) := by exact_mod_cast this
            linarith
          · rw [ite_eq_right hb]
            have := len_nonneg e
            linarith
    have hsix : (6 : ℝ) ≤ length T := by
      have h1 := sum_le_sum hpt
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at h1
      have ha := hT.deg_eq (leaf a)
      have hb := hT.deg_eq (leaf b)
      unfold deg at ha hb
      have he : T.filter (fun e => e = s(leaf i, y)) = {s(leaf i, y)} := by
        ext e; simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ he₀T, h⟩⟩
      rw [he, sum_singleton, sum_const, sum_const, ha, hb] at h1
      have h2 : ∑ e ∈ T, len e = length T := rfl
      rw [h2] at h1
      norm_num at h1
      exact h1
    have hL0 : 0 ≤ length T₀ := sum_nonneg fun x _ => len_nonneg x
    rcases hL0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hTl'; linarith
    · have := mul_lt_mul_of_pos_right hc h
      linarith
  -- count
  have hloop : ∀ x ∈ leafPairs G, ¬ x.IsDiag := fun x hx => (mem_filter.1 hx).2.1
  have hdeg : ∀ i : Fin n, n - 2 ≤ deg (leafPairs G) i := by
    intro i
    let Mi : Finset (Fin n) := univ.filter fun j => j ≠ i ∧ s(leaf i, leaf j) ∉ G
    have hMi : #Mi ≤ 1 := card_le_one.2 fun a ha b hb => by
      obtain ⟨a1, a2⟩ := (mem_filter.1 ha).2
      obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
      by_contra hab
      rcases key i a b a1.symm b1.symm hab with h | h
      · exact a2 h
      · exact b2 h
    have h1 : #((univ : Finset (Fin n)) \ insert i Mi) ≤ deg (leafPairs G) i := by
      unfold deg
      refine card_le_card_of_injOn (fun j => s(i, j)) (fun j hj => ?_) fun j _ k _ h => ?_
      · have hj' := (mem_sdiff.1 (mem_coe.1 hj)).2
        rw [mem_insert, not_or] at hj'
        have hG' : s(leaf i, leaf j) ∈ G := by
          by_contra hG'
          exact hj'.2 (mem_filter.2 ⟨mem_univ _, hj'.1, hG'⟩)
        exact mem_coe.2 (mem_filter.2 ⟨(mem_leafPairs (Ne.symm hj'.1)).2 hG', Sym2.mem_mk_left _ _⟩)
      · exact Sym2.congr_right.1 h
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_insert_le i Mi
    omega
  have h1 := sum_deg hloop
  have h2 : ∑ i : Fin n, (n - 2) ≤ ∑ i, deg (leafPairs G) i := sum_le_sum fun i _ => hdeg i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, h1] at h2
  have := leafPairs_le G
  omega

end K2n

/-! ### Forbidden minors -/

section Minor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `φ` is a model of `H` in `S` that covers all vertices: the fibres are connected, and the edges of `H`
are edges between fibres. -/
structure Model {K : Type*} (S : SimpleGraph V) (H : SimpleGraph K) (φ : V → K) : Prop where
  conn : ∀ x y, φ x = φ y → ∃ q : S.Walk x y, ∀ d ∈ q.darts, φ d.fst = φ x ∧ φ d.snd = φ x
  adj : ∀ k l, H.Adj k l → ∃ x y, φ x = k ∧ φ y = l ∧ S.Adj x y
  surj : ∀ k, ∃ x, φ x = k

lemma Model.gm {K : Type*} {S : SimpleGraph V} {H : SimpleGraph K} {φ : V → K} (h : Model S H φ)
    {X : K → Pt} (hX : GraphMetric H (pull X)) : GraphMetric S (pull (X ∘ φ)) := by
  have inside : ∀ x y, φ x = φ y → ∃ q : S.Walk x y,
      (q.darts.map fun d => (pull (X ∘ φ)).dist d.fst d.snd).sum = 0 := by
    intro x y hxy
    obtain ⟨q, hq⟩ := h.conn x y hxy
    refine ⟨q, List.sum_eq_zero fun r hr => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h1, h2⟩ := hq d hd
    rw [pull_dist]
    simp [Function.comp, h1, h2, D]
  have lift : ∀ {k l : K} (p : H.Walk k l) (x y : V), φ x = k → φ y = l → ∃ q : S.Walk x y,
      (q.darts.map fun d => (pull (X ∘ φ)).dist d.fst d.snd).sum ≤
        (p.darts.map fun d => (pull X).dist d.fst d.snd).sum := by
    intro k l p
    induction p with
    | nil =>
      intro x y hx hy
      obtain ⟨q, hq⟩ := inside x y (hx.trans hy.symm)
      exact ⟨q, by rw [hq]; simp⟩
    | @cons k m l hkm p ih =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, hab⟩ := h.adj k m hkm
      obtain ⟨q1, h1⟩ := inside x a (hx.trans ha.symm)
      obtain ⟨q2, h2⟩ := ih b y hb hy
      refine ⟨q1.append (.cons hab q2), ?_⟩
      rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_cons,
        List.map_append, List.sum_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h1]
      have : (pull (X ∘ φ)).dist a b = (pull X).dist k m := by
        rw [pull_dist, pull_dist]; simp [Function.comp, ha, hb]
      rw [this]
      linarith
  intro x y
  obtain ⟨p, hp⟩ := hX (φ x) (φ y)
  obtain ⟨q, hq⟩ := lift p x y rfl rfl
  refine ⟨q, hq.trans (hp.trans (le_of_eq ?_))⟩
  rw [pull_dist, pull_dist]; rfl

/-- Three metrics that go round four places cannot have a common optimal tour if their sum is large. -/
lemma no_common {K : Type*} [Fintype K] [DecidableEq K] {S : SimpleGraph V} {H : SimpleGraph K} {φ : V → K}
    (h : Model S H φ) (hK : 2 ≤ Fintype.card K) (ψ : Fin 3 → K → Fin 4) (r : Fin 3 → Fin 4 → K)
    (hr : ∀ i k, ψ i (r i k) = k) (hgm : ∀ i, GraphMetric H (pull (c4 ∘ ψ i))) (y : K → ℕ)
    (hy : ∀ k l, k ≠ l → y k + y l ≤ ∑ i, D (c4 (ψ i k)) (c4 (ψ i l))) (hsum : 12 < 2 * ∑ k, y k)
    {C : Finset (Sym2 V)} (hC : IsTour C)
    (hopt : ∀ M : PseudoMetricSpace V, GraphMetric S M → ∀ T, IsTour T →
      @length V M C ≤ @length V M T) : False := by
  classical
  have h4 : ∀ i, @length V (pull (c4 ∘ ψ i ∘ φ)) C ≤ 4 := by
    intro i
    obtain ⟨T, hT, hl⟩ := tour4 (ψ i ∘ φ) (fun k => (h.surj (r i k)).choose) (fun k => by
      simp only [Function.comp]
      rw [(h.surj (r i k)).choose_spec, hr])
    exact (hopt _ (h.gm (hgm i)) T hT).trans hl
  have hcross : ∀ k, 2 ≤ #{e ∈ C | (∃ u ∈ e, φ u = k) ∧ ∃ u ∈ e, ¬ φ u = k} := by
    intro k
    obtain ⟨x, hx⟩ := h.surj k
    obtain ⟨l, hl⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
    obtain ⟨z, hz⟩ := h.surj l
    exact two_le_cross hC (P := fun v => φ v = k) hx (by rw [hz]; exact hl)
  have hpt : ∀ e ∈ C, (∑ k, if (∃ u ∈ e, φ u = k) ∧ ∃ u ∈ e, ¬ φ u = k then (y k : ℝ) else 0) ≤
      ∑ i, @len V (pull (c4 ∘ ψ i ∘ φ)) e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have e1 : ∀ i, @len V (pull (c4 ∘ ψ i ∘ φ)) s(a, b) = (D (c4 (ψ i (φ a))) (c4 (ψ i (φ b))) : ℝ) :=
        fun i => pull_dist _ a b
      simp only [e1]
      by_cases hab : φ a = φ b
      · have : ∀ k, ¬ ((∃ u ∈ s(a, b), φ u = k) ∧ ∃ u ∈ s(a, b), ¬ φ u = k) := by
          rintro k ⟨⟨u, hu, rfl⟩, w, hw, hne⟩
          rcases Sym2.mem_iff.1 hu with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;>
            simp_all
        simp only [this, ite_false, sum_const_zero]
        exact sum_nonneg fun _ _ => Nat.cast_nonneg _
      · have hsub : ∀ k, (if (∃ u ∈ s(a, b), φ u = k) ∧ ∃ u ∈ s(a, b), ¬ φ u = k then (y k : ℝ) else 0) ≤
            (if k = φ a then (y k : ℝ) else 0) + if k = φ b then (y k : ℝ) else 0 := by
          intro k
          have hk0 : (0 : ℝ) ≤ y k := Nat.cast_nonneg _
          by_cases hcond : (∃ u ∈ s(a, b), φ u = k) ∧ ∃ u ∈ s(a, b), ¬ φ u = k
          · rw [ite_eq_left hcond]
            obtain ⟨⟨u, hu, rfl⟩, _⟩ := hcond
            rcases Sym2.mem_iff.1 hu with rfl | rfl
            · rw [ite_eq_left rfl]
              split_ifs <;> linarith
            · rw [ite_eq_left (rfl : φ u = φ u)]
              split_ifs <;> linarith
          · rw [ite_eq_right hcond]
            split_ifs <;> linarith
        refine (sum_le_sum fun k _ => hsub k).trans ?_
        rw [sum_add_distrib, sum_ite_eq' univ (φ a), sum_ite_eq' univ (φ b)]
        simp only [mem_univ, ite_true]
        exact_mod_cast hy _ _ hab
  have h1 := sum_le_sum hpt
  rw [sum_comm, sum_comm (s := C)] at h1
  have h2 : ∀ k : K, (2 : ℝ) * y k ≤
      ∑ e ∈ C, if (∃ u ∈ e, φ u = k) ∧ ∃ u ∈ e, ¬ φ u = k then (y k : ℝ) else 0 := by
    intro k
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (2 : ℝ) ≤ (#{e ∈ C | (∃ u ∈ e, φ u = k) ∧ ∃ u ∈ e, ¬ φ u = k} : ℕ) := by exact_mod_cast hcross k
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have h3 := sum_le_sum fun (k : K) (_ : k ∈ univ) => h2 k
  rw [← mul_sum] at h3
  have h5 : ∑ i : Fin 3, ∑ e ∈ C, @len V (pull (c4 ∘ ψ i ∘ φ)) e ≤ ∑ _i : Fin 3, (4 : ℝ) :=
    sum_le_sum fun i _ => h4 i
  have h6 : (12 : ℝ) < 2 * ∑ k, (y k : ℝ) := by exact_mod_cast hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  norm_num at h5
  linarith

/-- A sufficient condition for `GraphMetric`, by computation. -/
lemma gm_of {K : Type*} (H : SimpleGraph K) (X : K → Pt)
    (h : ∀ x y : K, x = y ∨ H.Adj x y ∨
      (∃ z, H.Adj x z ∧ H.Adj z y ∧ D (X x) (X z) + D (X z) (X y) ≤ D (X x) (X y))) :
    GraphMetric H (pull X) := by
  intro x y
  rcases h x y with rfl | h | ⟨z, h1, h2, h3⟩
  · exact ⟨.nil, by simp [pull_dist]⟩
  · exact ⟨.cons h .nil, by simp⟩
  · refine ⟨.cons h1 (.cons h2 .nil), ?_⟩
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, pull_dist]
    exact_mod_cast h3

/-- **`K₄` minors.** No tour is optimal for all weightings of a graph with a `K₄` minor. -/
theorem no_tour_K4 {S : SimpleGraph V} {φ : V → Fin 4} (h : Model S (⊤ : SimpleGraph (Fin 4)) φ)
    {C : Finset (Sym2 V)} (hC : IsTour C)
    (hopt : ∀ M : PseudoMetricSpace V, GraphMetric S M → ∀ T, IsTour T →
      @length V M C ≤ @length V M T) : False :=
  no_common h (by simp) ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]]
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]] (by decide)
    (fun i => gm_of _ _ fun x y => by
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (Or.inl hxy))
    ![2, 2, 2, 2] (by decide) (by decide) hC hopt

/-- `K(2, 3)`: hubs `0, 1` and leaves `2, 3, 4`. -/
def K23 : SimpleGraph (Fin 5) where
  Adj x y := (x.val < 2 ∧ 2 ≤ y.val) ∨ (2 ≤ x.val ∧ y.val < 2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> omega⟩

instance : DecidableRel K23.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.val < 2 ∧ 2 ≤ y.val) ∨ (2 ≤ x.val ∧ y.val < 2)))

/-- **`K(2, 3)` minors.** No tour is optimal for all weightings of a graph with a `K(2, 3)` minor. -/
theorem no_tour_K23 {S : SimpleGraph V} {φ : V → Fin 5} (h : Model S K23 φ)
    {C : Finset (Sym2 V)} (hC : IsTour C)
    (hopt : ∀ M : PseudoMetricSpace V, GraphMetric S M → ∀ T, IsTour T →
      @length V M C ≤ @length V M T) : False :=
  no_common h (by simp) ![![0, 2, 1, 3, 0], ![0, 2, 1, 0, 3], ![0, 2, 0, 1, 3]]
    ![![0, 2, 1, 3], ![0, 2, 1, 4], ![0, 3, 1, 4]] (by decide)
    (fun i => gm_of _ _ (by revert i; decide))
    ![0, 2, 2, 2, 2] (by decide) (by decide) hC hopt

end Minor

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.kalmanson
#print axioms TourSuperclass.Universal.k2_factor
#print axioms TourSuperclass.Universal.k2_tight
#print axioms TourSuperclass.Universal.no_tour_K4
#print axioms TourSuperclass.Universal.no_tour_K23
