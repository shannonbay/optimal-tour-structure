import TourSuperclass.Laps
import TourSuperclass.Blocking
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
The cube theorem of `open/edge_addition/SPECIAL_METRICS.md`: a closed walk through all vertices of a
graph becomes a Hamiltonian cycle of the cube of the graph that is no longer.
-/

open Finset

namespace TourSuperclass

open Winding

namespace Cube

set_option linter.unusedSectionVars false

/-! ### Pairings -/

section Pair

variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- Neighbours in a list, two by two. -/
def mate (n i : ℕ) : ℕ := if i % 2 = 0 then (if i + 1 < n then i + 1 else i) else i - 1

lemma mate_lt {n i : ℕ} (h : i < n) : mate n i < n := by
  unfold mate; split_ifs <;> omega

lemma mate_mate {n i : ℕ} (h : i < n) : mate n (mate n i) = i := by
  unfold mate; split_ifs <;> omega

lemma mate_fix {n i j : ℕ} (hi : i < n) (hj : j < n) (h1 : mate n i = i) (h2 : mate n j = j) :
    i = j := by
  unfold mate at h1 h2; split_ifs at h1 h2 <;> omega

/-- The elements of a fibre can be paired, except for at most one. -/
lemma exists_pairing (f : E → V) : ∃ τ : E → E, (∀ x, τ (τ x) = x) ∧ (∀ x, f (τ x) = f x) ∧
    ∀ x y, f x = f y → τ x = x → τ y = y → x = y := by
  classical
  let e : ∀ v, {x // f x = v} ≃ Fin (Fintype.card {x // f x = v}) := fun v => Fintype.equivFin _
  let τ : E → E := fun x =>
    ((e (f x)).symm ⟨mate _ (e (f x) ⟨x, rfl⟩).val, mate_lt (e (f x) ⟨x, rfl⟩).isLt⟩).val
  have hf : ∀ x, f (τ x) = f x := fun x => ((e (f x)).symm _).property
  have key : ∀ v (x : E) (hx : f x = v), τ x =
      ((e v).symm ⟨mate _ (e v ⟨x, hx⟩).val, mate_lt (e v ⟨x, hx⟩).isLt⟩).val := by
    rintro v x rfl; rfl
  have hidx : ∀ v (x : E) (hx : f x = v) (hx' : f (τ x) = v),
      (e v ⟨τ x, hx'⟩).val = mate (Fintype.card {x // f x = v}) (e v ⟨x, hx⟩).val := by
    intro v x hx hx'
    have : (⟨τ x, hx'⟩ : {x // f x = v}) =
        (e v).symm ⟨mate _ (e v ⟨x, hx⟩).val, mate_lt (e v ⟨x, hx⟩).isLt⟩ :=
      Subtype.ext (key v x hx)
    rw [this, Equiv.apply_symm_apply]
  refine ⟨τ, fun x => ?_, hf, fun x y hxy h1 h2 => ?_⟩
  · have h2 := hidx (f x) (τ x) (hf x) ((hf _).trans (hf x))
    rw [hidx (f x) x rfl (hf x), mate_mate (Fin.isLt _)] at h2
    have := (e (f x)).injective (Fin.ext h2)
    exact congrArg Subtype.val this
  · have e1 := hidx (f x) x rfl (hf x)
    have e2 := hidx (f x) y hxy.symm ((hf y).trans hxy.symm)
    have g1 : (⟨τ x, hf x⟩ : {z // f z = f x}) = ⟨x, rfl⟩ := Subtype.ext h1
    have g2 : (⟨τ y, (hf y).trans hxy.symm⟩ : {z // f z = f x}) = ⟨y, hxy.symm⟩ := Subtype.ext h2
    rw [g1] at e1
    rw [g2] at e2
    have := mate_fix (Fin.isLt _) (Fin.isLt _) e1.symm e2.symm
    exact congrArg Subtype.val ((e (f x)).injective (Fin.ext this))

/-- If `σ` and `τ` are involutions without fixed points, no orbit of `τ σ` contains `x` and `σ x`. -/
lemma iterate_ne {σ τ : E → E} (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσ1 : ∀ x, σ x ≠ x) (hτ1 : ∀ x, τ x ≠ x) :
    ∀ (k : ℕ) (x : E), (fun y => τ (σ y))^[k] x ≠ σ x
  | 0, x => fun h => hσ1 x h.symm
  | 1, x => fun h => hτ1 (σ x) h
  | k + 2, x => fun h => by
    rw [Function.iterate_succ_apply'] at h
    have h1 : σ ((fun y => τ (σ y))^[k + 1] x) = τ (σ x) := by rw [← h, hτ]
    have h2 : (fun y => τ (σ y))^[k + 1] x = σ (τ (σ x)) := by rw [← h1, hσ]
    rw [Function.iterate_succ_apply] at h2
    exact iterate_ne hσ hτ hσ1 hτ1 k _ h2

/-- Two involutions without fixed points have a common proper 2-colouring. -/
lemma exists_colouring {σ τ : E → E} (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσ1 : ∀ x, σ x ≠ x) (hτ1 : ∀ x, τ x ≠ x) :
    ∃ c : E → Prop, (∀ x, c (σ x) ↔ ¬ c x) ∧ ∀ x, c (τ x) ↔ ¬ c x := by
  classical
  let π : Equiv.Perm E := ⟨fun y => τ (σ y), fun y => σ (τ y), fun y => by simp [hσ, hτ],
    fun y => by simp [hσ, hτ]⟩
  have hcoe : ∀ (k : ℕ) x, (π ^ k) x = (fun y => τ (σ y))^[k] x := by
    intro k x
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  let S : Setoid E := Equiv.Perm.SameCycle.setoid π
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  let q : E → Fin n := fun x => f (Quotient.mk S x)
  have hq : ∀ x y, q x = q y ↔ π.SameCycle x y := fun x y => by
    simp only [q, f.injective.eq_iff]
    exact Quotient.eq (r := S)
  have hne : ∀ x, q x ≠ q (σ x) := by
    intro x h
    obtain ⟨i, _, _, hi⟩ := ((hq _ _).1 h).exists_pow_eq
    rw [hcoe] at hi
    exact iterate_ne hσ hτ hσ1 hτ1 _ _ hi
  have hπ : ∀ x, q (τ (σ x)) = q x := fun x => by
    rw [hq]
    exact ⟨-1, by rw [zpow_neg, zpow_one]; exact (Equiv.Perm.inv_eq_iff_eq (f := π)).2 rfl⟩
  have h1 : ∀ x, q (τ x) = q (σ x) := fun x => by
    have := hπ (σ x); rwa [hσ] at this
  have h2 : ∀ x, q (σ (τ x)) = q x := fun x => by
    have := hπ (σ (τ x)); rw [hσ, hτ] at this; exact this.symm
  refine ⟨fun x => q x < q (σ x), fun x => ?_, fun x => ?_⟩
  · show q (σ x) < q (σ (σ x)) ↔ ¬ q x < q (σ x)
    rw [hσ, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne x).symm⟩
  · show q (τ x) < q (σ (τ x)) ↔ ¬ q x < q (σ x)
    rw [h1, h2, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne x).symm⟩

/-- The same when fixed points are allowed. -/
lemma exists_colouring' {σ τ : E → E} (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x) :
    ∃ c : E → Prop, (∀ x, σ x ≠ x → (c (σ x) ↔ ¬ c x)) ∧ ∀ x, τ x ≠ x → (c (τ x) ↔ ¬ c x) := by
  classical
  let D : (E → E) → E × Bool → E × Bool := fun ρ x => if ρ x.1 = x.1 then (x.1, !x.2) else (ρ x.1, x.2)
  have hD : ∀ ρ : E → E, (∀ x, ρ (ρ x) = x) → ∀ x, D ρ (D ρ x) = x := by
    rintro ρ hρ ⟨x, b⟩
    by_cases h : ρ x = x
    · simp [D, h]
    · have : ¬ x = ρ x := fun h' => h h'.symm
      simp [D, h, hρ, this]
  have hD1 : ∀ ρ : E → E, ∀ x, D ρ x ≠ x := by
    rintro ρ ⟨x, b⟩
    by_cases h : ρ x = x
    · simp [D, h]
    · simp [D, h]
  obtain ⟨c, h1, h2⟩ := exists_colouring (hD σ hσ) (hD τ hτ) (hD1 σ) (hD1 τ)
  refine ⟨fun x => c (x, false), fun x hx => ?_, fun x hx => ?_⟩
  · have := h1 (x, false); simpa [D, hx] using this
  · have := h2 (x, false); simpa [D, hx] using this

end Pair

/-! ### Choosing `A` -/

/-- If every vertex is the head of at most two edges and all degrees are even, some set `A` of edges
contains at most one with a given head and at least half of the edges at every vertex. -/
lemma exists_A {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (hd tl : E → V)
    (h2 : ∀ v, #{e | hd e = v} ≤ 2) (hev : ∀ v, Even (#{e | hd e = v} + #{e | tl e = v})) :
    ∃ A : Finset E, (∀ e ∈ A, ∀ f ∈ A, hd e = hd f → e = f) ∧
      ∀ v, #{e | e ∉ A ∧ hd e = v} + #{e | e ∉ A ∧ tl e = v} ≤
        #{e | e ∈ A ∧ hd e = v} + #{e | e ∈ A ∧ tl e = v} := by
  classical
  obtain ⟨σ, s1, s2, s3⟩ := exists_pairing hd
  obtain ⟨τ, t1, t2, t3⟩ := exists_pairing tl
  obtain ⟨c, c1, c2⟩ := exists_colouring' s1 t1
  let A : Finset E := {e | σ e = e ∨ c e}
  have hA : ∀ e, e ∈ A ↔ σ e = e ∨ c e := fun e => by simp [A]
  have hheads : ∀ v, #{e | e ∉ A ∧ hd e = v} ≤ #{e | e ∈ A ∧ hd e = v} := by
    intro v
    refine card_le_card_of_injOn σ (fun e he => ?_) fun x _ y _ h => ?_
    · obtain ⟨h1, h3⟩ := (mem_filter.1 (mem_coe.1 he)).2
      rw [hA] at h1; push Not at h1
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, (s2 e).trans h3⟩)
      rw [hA]; exact Or.inr ((c1 e h1.1).2 h1.2)
    · have := congrArg σ h; rwa [s1, s1] at this
  have htails : ∀ v, #{e | e ∉ A ∧ tl e = v} ≤ #{e | e ∈ A ∧ tl e = v} + 1 := by
    intro v
    have h1 : #{e | (e ∉ A ∧ tl e = v) ∧ τ e ≠ e} ≤ #{e | e ∈ A ∧ tl e = v} := by
      refine card_le_card_of_injOn τ (fun e he => ?_) fun x _ y _ h => ?_
      · obtain ⟨⟨h1, h3⟩, h4⟩ := (mem_filter.1 (mem_coe.1 he)).2
        rw [hA] at h1; push Not at h1
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, (t2 e).trans h3⟩)
        rw [hA]; exact Or.inr ((c2 e h4).2 h1.2)
      · have := congrArg τ h; rwa [t1, t1] at this
    have h2 : #{e | (e ∉ A ∧ tl e = v) ∧ ¬ τ e ≠ e} ≤ 1 := by
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨⟨_, x1⟩, x2⟩ := (mem_filter.1 hx).2
      obtain ⟨⟨_, y1⟩, y2⟩ := (mem_filter.1 hy).2
      exact t3 x y (x1.trans y1.symm) (not_not.1 x2) (not_not.1 y2)
    have h3 := card_filter_add_card_filter_not (s := ({e | e ∉ A ∧ tl e = v} : Finset E))
      (fun e => τ e ≠ e)
    rw [filter_filter, filter_filter] at h3
    omega
  refine ⟨A, fun e he f hf hef => ?_, fun v => ?_⟩
  · by_contra hne
    by_cases hfix : σ e = e
    · by_cases hfix' : σ f = f
      · exact hne (s3 e f hef hfix hfix')
      · have h3 : ({e, f, σ f} : Finset E) ⊆ ({x | hd x = hd e} : Finset E) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [hef, s2]
        have h4 := (card_le_card h3).trans (h2 _)
        have n1 : e ≠ σ f := fun h => hne (by rw [← hfix, h, s1])
        rw [card_insert_of_notMem (by simp [hne, n1]), card_pair (Ne.symm hfix')] at h4
        omega
    · have h3 : ({e, f, σ e} : Finset E) ⊆ ({x | hd x = hd e} : Finset E) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hef, s2]
      have h4 := (card_le_card h3).trans (h2 _)
      by_cases hfe : f = σ e
      · have hc := c1 e hfix
        rw [← hfe] at hc
        have h5 : c e := ((hA e).1 he).resolve_left hfix
        have h6 : c f := ((hA f).1 hf).resolve_left fun h => hne (by rw [hfe, s1] at h; rw [hfe]; exact h)
        exact hc.1 h6 h5
      · rw [card_insert_of_notMem (by simp [hne, Ne.symm hfix]), card_pair hfe] at h4
        omega
  · have e1 : #{e | e ∈ A ∧ hd e = v} + #{e | e ∉ A ∧ hd e = v} = #{e | hd e = v} := by
      have := card_filter_add_card_filter_not (s := ({e | hd e = v} : Finset E)) (fun e => e ∈ A)
      rw [filter_filter, filter_filter] at this
      simpa only [and_comm] using this
    have e2 : #{e | e ∈ A ∧ tl e = v} + #{e | e ∉ A ∧ tl e = v} = #{e | tl e = v} := by
      have := card_filter_add_card_filter_not (s := ({e | tl e = v} : Finset E)) (fun e => e ∈ A)
      rw [filter_filter, filter_filter] at this
      simpa only [and_comm] using this
    obtain ⟨k, hk⟩ := hev v
    have := hheads v
    have := htails v
    omega

/-! ### Thinning -/

section Thin

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (a b : E → V)

/-- Degree in a set of edges. -/
def dg (M : Finset E) (v : V) : ℕ := #{e ∈ M | a e = v} + #{e ∈ M | b e = v}

/-- Connected: every cut is crossed. -/
def Conn (M : Finset E) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ univ → ∃ e ∈ M, ¬ (a e ∈ X ↔ b e ∈ X)

variable {a b}

/-- A connected graph contains a spanning tree: edges with different heads that connect. -/
lemma exists_tree [Nonempty V] {M : Finset E} (hM : Conn a b M) : ∃ (T : Finset E) (h : E → V),
    T ⊆ M ∧ (∀ e ∈ T, h e = a e ∨ h e = b e) ∧ (∀ e ∈ T, ∀ f ∈ T, h e = h f → e = f) ∧
      Conn a b T := by
  have grow : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → ∃ (X : Finset V) (T : Finset E) (h : E → V),
      #X = k ∧ T ⊆ M ∧ (∀ e ∈ T, h e = a e ∨ h e = b e) ∧ (∀ e ∈ T, h e ∈ X) ∧
      (∀ e ∈ T, ∀ f ∈ T, h e = h f → e = f) ∧
      (∀ e ∈ T, a e ∈ X ∧ b e ∈ X) ∧
      ∀ Y : Finset V, (∃ x ∈ X, x ∈ Y) → (∃ x ∈ X, x ∉ Y) → ∃ e ∈ T, ¬ (a e ∈ Y ↔ b e ∈ Y) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨r⟩ := ‹Nonempty V›
      refine ⟨{r}, ∅, a, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      rintro Y ⟨x, hx, hxY⟩ ⟨y, hy, hyY⟩
      rw [mem_singleton] at hx hy
      subst hx; subst hy
      exact absurd hxY hyY
    | succ k hk ih =>
      intro hkc
      obtain ⟨X, T, h, h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
      have hX : X ≠ univ := fun hX => by rw [hX, card_univ] at h1; omega
      obtain ⟨e, heM, he⟩ := hM X (card_pos.1 (by omega)) hX
      -- `y` is the end outside `X` and `x` the one inside
      obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, x ∈ X ∧ y ∉ X ∧
          ((a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) := by
        by_cases ha : a e ∈ X
        · by_cases hb : b e ∈ X
          · exact absurd (by simp [ha, hb]) he
          · exact ⟨_, _, ha, hb, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hb : b e ∈ X
          · exact ⟨_, _, hb, ha, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd (by simp [ha, hb]) he
      have heT : e ∉ T := fun h => he (by simp [h6 e h])
      have hup : ∀ f ∈ T, Function.update h e y f = h f := fun f hf =>
        Function.update_of_ne (fun hfe : f = e => heT (hfe ▸ hf)) _ _
      have hue : Function.update h e y e = y := Function.update_self _ _ _
      refine ⟨insert y X, insert e T, Function.update h e y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hy, h1]
      · exact insert_subset heM h2
      · intro f hf
        rcases mem_insert.1 hf with rfl | hf
        · rw [hue]; rcases hxy with ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inr h.symm
          · exact Or.inl h.symm
        · rw [hup f hf]; exact h3 f hf
      · intro f hf
        rcases mem_insert.1 hf with rfl | hf
        · rw [hue]; exact mem_insert_self _ _
        · rw [hup f hf]; exact mem_insert_of_mem (h4 f hf)
      · intro f hf g hg hfg
        rcases mem_insert.1 hf with hf | hf <;> rcases mem_insert.1 hg with hg | hg
        · rw [hf, hg]
        · rw [hf, hue, hup g hg] at hfg
          exact absurd (hfg ▸ h4 g hg) hy
        · rw [hg, hue, hup f hf] at hfg
          exact absurd (hfg ▸ h4 f hf) hy
        · rw [hup f hf, hup g hg] at hfg
          exact h5 f hf g hg hfg
      · intro f hf
        rcases mem_insert.1 hf with rfl | hf
        · rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp [hx]
        · exact ⟨mem_insert_of_mem (h6 f hf).1, mem_insert_of_mem (h6 f hf).2⟩
      · intro Y hY1 hY2
        by_cases hs : (∃ z ∈ X, z ∈ Y) ∧ ∃ z ∈ X, z ∉ Y
        · obtain ⟨f, hf, hf'⟩ := h7 Y hs.1 hs.2
          exact ⟨f, mem_insert_of_mem hf, hf'⟩
        · refine ⟨e, mem_insert_self _ _, fun hiff => hs ?_⟩
          have hxy' : x ∈ Y ↔ y ∈ Y := by
            rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] at hiff
            · exact hiff
            · exact hiff.symm
          obtain ⟨z, hz, hzY⟩ := hY1
          obtain ⟨w, hw, hwY⟩ := hY2
          constructor
          · rcases mem_insert.1 hz with rfl | hz
            · exact ⟨x, hx, hxy'.2 hzY⟩
            · exact ⟨z, hz, hzY⟩
          · rcases mem_insert.1 hw with rfl | hw
            · exact ⟨x, hx, fun h => hwY (hxy'.1 h)⟩
            · exact ⟨w, hw, hwY⟩
  obtain ⟨X, T, h, h1, h2, h3, _, h5, _, h7⟩ := grow (Fintype.card V) Fintype.card_pos le_rfl
  have hX : X = univ := (card_eq_iff_eq_univ X).1 h1
  refine ⟨T, h, h2, h3, h5, fun Y hY hY' => h7 Y ?_ ?_⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, by simp [hX], hy⟩
  · by_contra hno
    push Not at hno
    exact hY' (eq_univ_iff_forall.2 fun x => hno x (by simp [hX]))

lemma card_filter_symmDiff (p : E → Prop) [DecidablePred p] (S T : Finset E) :
    #{e ∈ symmDiff S T | p e} + 2 * #{e ∈ S ∩ T | p e} = #{e ∈ S | p e} + #{e ∈ T | p e} := by
  have h1 : #{e ∈ S | p e} = #{e ∈ S \ T | p e} + #{e ∈ S ∩ T | p e} := by
    rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter S T)), ← filter_union,
      sdiff_union_inter]
  have h2 : #{e ∈ T | p e} = #{e ∈ T \ S | p e} + #{e ∈ S ∩ T | p e} := by
    rw [inter_comm S T, ← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter T S)),
      ← filter_union, sdiff_union_inter]
  have h3 : #{e ∈ symmDiff S T | p e} = #{e ∈ S \ T | p e} + #{e ∈ T \ S | p e} := by
    rw [symmDiff_def, sup_eq_union, filter_union,
      card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_sdiff)]
  omega

/-- A set of edges with more edges than vertices contains a nonempty even set. -/
lemma exists_even {R : Finset E} (h : #(R.biUnion fun e => {a e, b e}) < #R) :
    ∃ C ⊆ R, C.Nonempty ∧ ∀ v, Even (dg a b C v) := by
  classical
  set W := R.biUnion fun e => ({a e, b e} : Finset V) with hW
  have hcard : #W.powerset < #R.powerset := by
    rw [card_powerset, card_powerset]
    exact Nat.pow_lt_pow_right (by omega) h
  obtain ⟨S, hS, T, hT, hne, hST⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun S => W.filter fun v => Odd (dg a b S v)) (fun S _ => mem_coe.2 (by simp))
  rw [mem_powerset] at hS hT
  have hsub : symmDiff S T ⊆ R := by
    rw [symmDiff_def, sup_eq_union]
    exact union_subset (sdiff_subset.trans hS) (sdiff_subset.trans hT)
  refine ⟨symmDiff S T, hsub, ?_, fun v => ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro h
    exact hne (symmDiff_eq_bot.1 h)
  · by_cases hv : v ∈ W
    · have h1 : Odd (dg a b S v) ↔ Odd (dg a b T v) := by
        have := congrArg (fun F => v ∈ F) hST
        simpa [hv] using this
      have h2 := card_filter_symmDiff (fun e => a e = v) S T
      have h3 := card_filter_symmDiff (fun e => b e = v) S T
      unfold dg at h1 ⊢
      rw [Nat.odd_iff, Nat.odd_iff] at h1
      rw [Nat.even_iff]
      omega
    · have : dg a b (symmDiff S T) v = 0 := by
        unfold dg
        rw [Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff, filter_eq_empty_iff]
        constructor <;> intro e he hev <;>
          exact hv (mem_biUnion.2 ⟨e, hsub he, by simp [hev]⟩)
      rw [this]; exact Even.zero

/-- A set without nonempty even subsets has distinct heads. -/
lemma exists_heads {R : Finset E} (h : ∀ C ⊆ R, (∀ v, Even (dg a b C v)) → C = ∅) :
    ∃ f : E → V, (∀ e ∈ R, f e = a e ∨ f e = b e) ∧ ∀ e ∈ R, ∀ e' ∈ R, f e = f e' → e = e' := by
  classical
  obtain ⟨f, f1, f2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun e : R => ({a e, b e} : Finset V))).1 (by
      intro s
      by_contra hlt
      push Not at hlt
      have e1 : (s.map (Function.Embedding.subtype _)).biUnion (fun e => ({a e, b e} : Finset V)) =
          s.biUnion fun e : R => ({a e, b e} : Finset V) := by
        ext v; simp
      obtain ⟨C, hC, hne, hev⟩ := exists_even (a := a) (b := b)
        (R := s.map (Function.Embedding.subtype _)) (by rw [e1, card_map]; exact hlt)
      refine hne.ne_empty (h C (hC.trans fun x hx => ?_) hev)
      obtain ⟨y, _, rfl⟩ := mem_map.1 hx
      exact y.property)
  refine ⟨fun e => if he : e ∈ R then f ⟨e, he⟩ else a e, fun e he => ?_, fun e he e' he' hee => ?_⟩
  · have := f2 ⟨e, he⟩
    simpa [he] using this
  · simp only [he, he', dite_true] at hee
    exact congrArg Subtype.val (f1 hee)

/-- **Thinning.** An even connected graph contains one in which every vertex is the head of at most
two edges. -/
lemma exists_thin [Nonempty V] {M₀ : Finset E} (hc : Conn a b M₀) (he : ∀ v, Even (dg a b M₀ v)) :
    ∃ (M : Finset E) (hd : E → V), M ⊆ M₀ ∧ Conn a b M ∧ (∀ v, Even (dg a b M v)) ∧
      (∀ e ∈ M, hd e = a e ∨ hd e = b e) ∧ ∀ v, #{e ∈ M | hd e = v} ≤ 2 := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_min_image
    (M₀.powerset.filter fun M => Conn a b M ∧ ∀ v, Even (dg a b M v)) card
    ⟨M₀, by simp [hc, he]⟩
  simp only [mem_filter, mem_powerset] at hM hmin
  obtain ⟨hM0, hMc, hMe⟩ := hM
  obtain ⟨T, h, t1, t2, t3, t4⟩ := exists_tree hMc
  obtain ⟨f, f1, f2⟩ := exists_heads (a := a) (b := b) (R := M \ T) (by
    intro C hC hCe
    by_contra hne
    have hCM : C ⊆ M := hC.trans sdiff_subset
    have hTC : T ⊆ M \ C := fun e he => mem_sdiff.2 ⟨t1 he, fun h => (mem_sdiff.1 (hC h)).2 he⟩
    have := hmin (M \ C) ⟨sdiff_subset.trans hM0, fun X h1 h2 => ?_, fun v => ?_⟩
    · rw [card_sdiff_of_subset hCM] at this
      have h1 := card_pos.2 (nonempty_iff_ne_empty.2 hne)
      have h2 := card_le_card hCM
      omega
    · obtain ⟨e, he, he'⟩ := t4 X h1 h2
      exact ⟨e, hTC he, he'⟩
    · have hsplit : ∀ p : E → Prop, ∀ _ : DecidablePred p,
          #{e ∈ M | p e} = #{e ∈ M \ C | p e} + #{e ∈ C | p e} := fun p _ => by
        rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
          sdiff_union_of_subset hCM]
      have h1 := hsplit (fun e => a e = v) inferInstance
      have h2 := hsplit (fun e => b e = v) inferInstance
      have h3 := hMe v
      have h4 := hCe v
      unfold dg at h3 h4 ⊢
      rw [Nat.even_iff] at h3 h4 ⊢
      omega)
  refine ⟨M, fun e => if e ∈ T then h e else f e, hM0, hMc, hMe, fun e he => ?_, fun v => ?_⟩
  · by_cases heT : e ∈ T
    · simpa [heT] using t2 e heT
    · simpa [heT] using f1 e (mem_sdiff.2 ⟨he, heT⟩)
  · have hsub : ({e ∈ M | (if e ∈ T then h e else f e) = v} : Finset E) ⊆
        ({e ∈ T | h e = v} : Finset E) ∪ ({e ∈ M \ T | f e = v} : Finset E) := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      by_cases heT : e ∈ T
      · rw [ite_eq_left heT] at h2
        exact mem_union_left _ (mem_filter.2 ⟨heT, h2⟩)
      · rw [ite_eq_right heT] at h2
        exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h1, heT⟩, h2⟩)
    have h1 : #{e ∈ T | h e = v} ≤ 1 := card_le_one.2 fun x hx y hy =>
      t3 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    have h2 : #{e ∈ M \ T | f e = v} ≤ 1 := card_le_one.2 fun x hx y hy =>
      f2 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    show #{e ∈ M | (if e ∈ T then h e else f e) = v} ≤ 2
    have := card_le_card hsub
    have := card_union_le ({e ∈ T | h e = v} : Finset E) ({e ∈ M \ T | f e = v} : Finset E)
    omega

end Thin

/-! ### The circuit -/

section Circuit

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Start of a dart: `(e, true)` goes from head to tail. -/
def src (hd tl : E → V) (d : E × Bool) : V := if d.2 then hd d.1 else tl d.1

def rev (d : E × Bool) : E × Bool := (d.1, !d.2)

/-- Darts that may follow one another. -/
def Nx (hd tl : E → V) (A : Finset E) (d d' : E × Bool) : Prop :=
  src hd tl (rev d) = src hd tl d' ∧ (d.1 ∈ A ∨ d'.1 ∈ A)

/-- Closed trails. -/
def Cl (R : E × Bool → E × Bool → Prop) (L : List (E × Bool)) : Prop :=
  L.IsChain R ∧ ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, R x y

@[simp] lemma rev_rev (d : E × Bool) : rev (rev d) = d := by simp [rev]

lemma Cl.rotate {R : E × Bool → E × Bool → Prop} {l₁ l₂ : List (E × Bool)} (h : Cl R (l₁ ++ l₂)) :
    Cl R (l₂ ++ l₁) := by
  rcases l₁ with _ | ⟨x, l₁⟩
  · simpa using h
  rcases l₂ with _ | ⟨y, l₂⟩
  · simpa using h
  obtain ⟨h1, h2⟩ := h
  rw [List.isChain_append] at h1
  refine ⟨List.isChain_append.2 ⟨h1.2.1, h1.1, fun p hp q hq => h2 p ?_ q ?_⟩, fun p hp q hq => h1.2.2 p ?_ q ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hp
  · simpa using hq
  · rw [List.getLast?_append_of_ne_nil _ (by simp)] at hp; exact hp
  · simpa using hq

variable {hd tl : E → V} {A : Finset E}

lemma Nx.rev {d d' : E × Bool} (h : Nx hd tl A d d') : Nx hd tl A (rev d') (rev d) :=
  ⟨by rw [rev_rev]; exact h.1.symm, h.2.symm⟩

lemma chain_rev {L : List (E × Bool)} (h : L.IsChain (Nx hd tl A)) :
    (L.map rev).reverse.IsChain (Nx hd tl A) := by
  rw [List.isChain_reverse, List.isChain_map]
  exact h.imp fun x y hxy => Nx.rev hxy

/-- Two closed trails through a vertex can be merged. -/
lemma Cl.merge {L O : List (E × Bool)} {x y : E × Bool} (hL : Cl (Nx hd tl A) (x :: L))
    (hO : Cl (Nx hd tl A) (y :: O)) (hxy : src hd tl x = src hd tl y) :
    ∃ O', (O'.map Prod.fst).Perm ((y :: O).map Prod.fst) ∧ Cl (Nx hd tl A) (x :: L ++ O') := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ (x :: L).getLast? := ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∈ (y :: O).getLast? := ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have h1 : Nx hd tl A p x := hL.2 p hp x (by simp)
  have h2 : Nx hd tl A q y := hO.2 q hq y (by simp)
  by_cases hgood : (p.1 ∈ A ∨ y.1 ∈ A) ∧ (q.1 ∈ A ∨ x.1 ∈ A)
  · refine ⟨y :: O, List.Perm.refl _, List.isChain_append.2 ⟨hL.1, hO.1, fun p' hp' y' hy' => ?_⟩,
      fun q' hq' x' hx' => ?_⟩
    · obtain rfl : p = p' := Option.mem_unique hp hp'
      obtain rfl : y = y' := by simpa using hy'
      exact ⟨h1.1.trans hxy, hgood.1⟩
    · rw [List.getLast?_append_of_ne_nil _ (by simp)] at hq'
      obtain rfl : q = q' := Option.mem_unique hq hq'
      obtain rfl : x = x' := by simpa using hx'
      exact ⟨h2.1.trans hxy.symm, hgood.2⟩
  · refine ⟨((y :: O).map rev).reverse, ?_, List.isChain_append.2 ⟨hL.1, chain_rev hO.1, ?_⟩, ?_⟩
    · rw [List.map_reverse, List.map_map]
      exact List.reverse_perm _
    · intro p' hp' q' hq'
      obtain rfl : p = p' := Option.mem_unique hp hp'
      rw [List.head?_reverse, List.getLast?_map] at hq'
      obtain rfl : rev q = q' := by
        rw [Option.mem_def.1 hq] at hq'
        simpa using hq'
      refine ⟨(h1.1.trans hxy).trans h2.1.symm, ?_⟩
      have := h1.2; have := h2.2
      show p.1 ∈ A ∨ q.1 ∈ A
      tauto
    · intro y' hy' x' hx'
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_reverse] at hy'
      obtain rfl : rev y = y' := by simpa using hy'
      obtain rfl : x = x' := by simpa using hx'
      refine ⟨by rw [rev_rev]; exact hxy.symm, ?_⟩
      have := h1.2; have := h2.2
      show y.1 ∈ A ∨ x.1 ∈ A
      tauto

/-- Ends at a vertex can be paired without two edges outside `A`. -/
lemma exists_partner (f : E × Bool → V) (he : ∀ v, Even #{d | f d = v})
    (hA : ∀ v, #{d | f d = v ∧ d.1 ∉ A} ≤ #{d | f d = v ∧ d.1 ∈ A}) :
    ∃ σ : E × Bool → E × Bool, (∀ d, σ (σ d) = d) ∧ (∀ d, σ d ≠ d) ∧ (∀ d, f (σ d) = f d) ∧
      ∀ d, d.1 ∈ A ∨ (σ d).1 ∈ A := by
  classical
  have fib : ∀ v, ∃ (n : ℕ) (e : {d // f d = v} ≃ Fin (2 * n)), ∀ d, (e d).val < n → d.val.1 ∈ A := by
    intro v
    let P : {d // f d = v} → Prop := fun d => d.val.1 ∈ A
    let e : {d // f d = v} ≃ Fin (Fintype.card {d // P d} + Fintype.card {d // ¬ P d}) :=
      (Equiv.sumCompl P).symm.trans
        ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)
    have hP : ∀ d, ¬ P d → Fintype.card {d // P d} ≤ (e d).val := by
      intro d hd
      have : (Equiv.sumCompl P).symm d = Sum.inr ⟨d, hd⟩ := Equiv.sumCompl_symm_apply_of_neg hd
      simp only [e, Equiv.trans_apply, this, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    have c1 : Fintype.card {d // P d} = #{d | f d = v ∧ d.1 ∈ A} := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun d : E × Bool => d.1 ∈ A))
    have c2 : Fintype.card {d // ¬ P d} = #{d | f d = v ∧ d.1 ∉ A} := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun d : E × Bool => d.1 ∉ A))
    have c3 : Fintype.card {d // f d = v} = #{d | f d = v} := Fintype.card_subtype _
    have c4 := Fintype.card_congr e
    rw [Fintype.card_fin] at c4
    obtain ⟨n, hn⟩ := he v
    have hA' := hA v
    refine ⟨n, e.trans (finCongr (by omega)), fun d hd => ?_⟩
    by_contra hno
    have := hP d hno
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hd
    omega
  choose n e hes using fib
  let σ : E × Bool → E × Bool := fun d => ((e (f d)).symm (Fin.rev (e (f d) ⟨d, rfl⟩))).val
  have hf : ∀ d, f (σ d) = f d := fun d => ((e (f d)).symm _).property
  have key : ∀ v d (hdv : f d = v) (h' : f (σ d) = v),
      e v ⟨σ d, h'⟩ = Fin.rev (e v ⟨d, hdv⟩) := by
    rintro v d rfl h'
    have : (⟨σ d, h'⟩ : {x // f x = f d}) = (e (f d)).symm (Fin.rev (e (f d) ⟨d, rfl⟩)) :=
      Subtype.ext rfl
    rw [this, Equiv.apply_symm_apply]
  refine ⟨σ, fun d => ?_, fun d hfix => ?_, hf, fun d => ?_⟩
  · have h1 := key (f d) (σ d) (hf d) ((hf _).trans (hf d))
    rw [key (f d) d rfl (hf d), Fin.rev_rev] at h1
    exact congrArg Subtype.val ((e (f d)).injective h1)
  · have h1 := key (f d) d rfl (hf d)
    have h2 : (⟨σ d, hf d⟩ : {x // f x = f d}) = ⟨d, rfl⟩ := Subtype.ext hfix
    rw [h2] at h1
    have := congrArg Fin.val h1
    rw [Fin.val_rev] at this
    have := (e (f d) ⟨d, rfl⟩).isLt
    omega
  · by_cases h : (e (f d) ⟨d, rfl⟩).val < n (f d)
    · exact Or.inl (hes _ _ h)
    · right
      refine hes (f d) ⟨σ d, hf d⟩ ?_
      rw [key (f d) d rfl (hf d), Fin.val_rev]
      have := (e (f d) ⟨d, rfl⟩).isLt
      omega

/-- **The circuit.** -/
lemma exists_circuit [Nonempty E] (he : ∀ v, Even (#{e | hd e = v} + #{e | tl e = v}))
    (hA : ∀ v, #{e | e ∉ A ∧ hd e = v} + #{e | e ∉ A ∧ tl e = v} ≤
        #{e | e ∈ A ∧ hd e = v} + #{e | e ∈ A ∧ tl e = v})
    (hc : Conn hd tl univ) :
    ∃ L : List (E × Bool), Cl (Nx hd tl A) L ∧ (L.map Prod.fst).Nodup ∧ ∀ e, e ∈ L.map Prod.fst := by
  classical
  have cnt : ∀ (P : E → Prop) [DecidablePred P] v, #{d : E × Bool | src hd tl d = v ∧ P d.1} =
      #{e | P e ∧ hd e = v} + #{e | P e ∧ tl e = v} := by
    intro P _ v
    have h1 : ({d : E × Bool | src hd tl d = v ∧ P d.1} : Finset (E × Bool)) =
        ({e | P e ∧ hd e = v} : Finset E) ×ˢ {true} ∪ ({e | P e ∧ tl e = v} : Finset E) ×ˢ {false} := by
      ext ⟨e, b⟩
      cases b <;> simp [src, and_comm]
    rw [h1, card_union_of_disjoint, card_product, card_product]
    · simp
    · rw [Finset.disjoint_left]
      rintro ⟨e, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      rw [h1.2] at h2; exact absurd h2.2 (by simp)
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_partner (A := A) (src hd tl)
    (fun v => by
      have := cnt (fun _ => True) v
      simp only [and_true, true_and] at this
      rw [this]; exact he v)
    (fun v => by
      have h1 := cnt (fun e => e ∉ A) v
      have h2 := cnt (fun e => e ∈ A) v
      have h3 := hA v
      rw [← h1, ← h2] at h3
      convert h3 using 2)
  let π : E × Bool → E × Bool := fun d => σ (rev d)
  have r1 : ∀ d : E × Bool, rev d ≠ d := fun d h => by
    have := congrArg Prod.snd h; simp [rev] at this
  have hπN : ∀ d, Nx hd tl A d (π d) := fun d => ⟨(s3 (rev d)).symm, s4 (rev d)⟩
  have hπinj : Function.Injective π := fun x y h => by
    have := congrArg σ h
    simp only [π, s1] at this
    have := congrArg rev this
    rwa [rev_rev, rev_rev] at this
  let Inv : List (E × Bool) → Prop := fun L => ∀ d : E × Bool, d.1 ∈ L.map Prod.fst →
    (σ d).1 ∈ L.map Prod.fst
  -- orbits
  have orb : ∀ x, ∃ O, Cl (Nx hd tl A) (x :: O) ∧ ((x :: O).map Prod.fst).Nodup ∧ Inv (x :: O) ∧
      ∀ e ∈ (x :: O).map Prod.fst, ∃ i, (π^[i] x).1 = e := by
    intro x
    have hper : 0 < Function.minimalPeriod π x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (hπinj.mem_periodicPts x)
    obtain ⟨k, hk⟩ : ∃ k, Function.minimalPeriod π x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hper).symm⟩
    have hback : π^[k + 1] x = x := by rw [← hk]; exact Function.iterate_minimalPeriod
    let O : List (E × Bool) := (List.range k).map fun i => π^[i + 1] x
    have hO : x :: O = (List.range (k + 1)).map fun i => π^[i] x := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have hmem : ∀ e, e ∈ (x :: O).map Prod.fst ↔ ∃ i < k + 1, (π^[i] x).1 = e := by
      intro e
      rw [hO, List.map_map, List.mem_map]
      simp only [List.mem_range, Function.comp]
    refine ⟨O, ⟨?_, ?_⟩, ?_, ?_, fun e he => ((hmem e).1 he).imp fun i hi => hi.2⟩
    · rw [hO, List.isChain_iff_getElem]
      intro i hi
      simp only [List.getElem_map, List.getElem_range]
      rw [Function.iterate_succ_apply']
      exact hπN _
    · intro p hp y hy
      obtain rfl : x = y := by simpa using hy
      rw [hO, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)] at hp
      obtain rfl : π^[k] x = p := by simpa using hp
      have h := hπN (π^[k] x)
      rwa [← Function.iterate_succ_apply' π k x, hback] at h
    · rw [hO, List.map_map]
      refine (List.nodup_range).map_on fun i hi j hj hij => ?_
      rw [List.mem_range] at hi hj
      simp only [Function.comp] at hij
      have hij' : π^[i] x = π^[j] x ∨ π^[i] x = rev (π^[j] x) := by
        rcases h1 : π^[i] x with ⟨e, u⟩
        rcases h2 : π^[j] x with ⟨e', u'⟩
        rw [h1, h2] at hij
        simp only at hij
        subst hij
        cases u <;> cases u' <;> simp [rev]
      rcases hij' with h | h
      · have inj := Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := x)
        exact inj (by simp [hk, hi]) (by simp [hk, hj]) h
      · exfalso
        -- one of the two indices is at least the other
        rcases le_total j i with hle | hle
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [add_comm j t, Function.iterate_add_apply] at h
          exact iterate_ne rev_rev s1 r1 s2 t _ h
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [add_comm i t, Function.iterate_add_apply] at h
          have h' : π^[t] (π^[i] x) = rev (π^[i] x) := by
            have := congrArg rev h; rw [rev_rev] at this; exact this.symm
          exact iterate_ne rev_rev s1 r1 s2 t _ h'
    · intro d hdm
      rw [hmem] at hdm ⊢
      obtain ⟨i, hi, hid⟩ := hdm
      have hd' : d = π^[i] x ∨ d = rev (π^[i] x) := by
        rcases h1 : π^[i] x with ⟨e, u⟩
        rcases d with ⟨e', u'⟩
        rw [h1] at hid
        simp only at hid
        subst hid
        cases u <;> cases u' <;> simp [rev]
      rcases hd' with rfl | rfl
      · -- go back
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · refine ⟨k, by omega, ?_⟩
          have : σ (rev (π^[k] x)) = x := by
            have := hback; rw [Function.iterate_succ_apply'] at this; exact this
          have h2 : rev (π^[k] x) = σ x := by rw [← this, s1, this]
          show (π^[k] x).1 = (σ x).1
          rw [← h2]; rfl
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          refine ⟨j, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
          show (π^[j] x).1 = (σ (σ (rev (π^[j] x)))).1
          rw [s1]; rfl
      · by_cases hik : i = k
        · refine ⟨0, by omega, ?_⟩
          show x.1 = (π (π^[i] x)).1
          rw [← Function.iterate_succ_apply' π, hik, hback]
        · refine ⟨i + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
  -- a longest one
  let Good : List (E × Bool) → Prop := fun L =>
    L ≠ [] ∧ Cl (Nx hd tl A) L ∧ (L.map Prod.fst).Nodup ∧ Inv L
  have hbound : ∀ L, Good L → L.length ≤ Fintype.card E := fun L hL => by
    have := hL.2.2.1.length_le_card; rwa [List.length_map] at this
  have hex : ∃ n, ∃ L, Good L ∧ L.length = n := by
    obtain ⟨O, o1, o2, o3, o4⟩ := orb (Classical.arbitrary E, true)
    exact ⟨_, _, ⟨by simp, o1, o2, o3⟩, rfl⟩
  obtain ⟨L, hL, hLmax⟩ : ∃ L, Good L ∧ ∀ L', Good L' → L'.length ≤ L.length := by
    let S : Set ℕ := {n | ∃ L, Good L ∧ L.length = n}
    have hb : BddAbove S := ⟨Fintype.card E, by rintro n ⟨L, h, rfl⟩; exact hbound L h⟩
    obtain ⟨L, h1, h2⟩ := Nat.sSup_mem (s := S) hex hb
    exact ⟨L, h1, fun L' h' => by rw [h2]; exact le_csSup hb ⟨L', h', rfl⟩⟩
  obtain ⟨hne, hcl, hnd, hinv⟩ := hL
  refine ⟨L, hcl, hnd, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨e₀, he₀⟩ := hno
  let X : Finset V := univ.filter fun v => ∃ d ∈ L, src hd tl d = v
  have hXn : X.Nonempty := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨_, mem_filter.2 ⟨mem_univ _, d, hd, rfl⟩⟩
  -- both ends of an edge of `L` are in `X`
  have hends : ∀ d : E × Bool, d.1 ∈ L.map Prod.fst → src hd tl d ∈ X := by
    intro d hdm
    obtain ⟨d', hd', hdd⟩ := List.mem_map.1 hdm
    have : d = d' ∨ d = rev d' := by
      rcases d with ⟨e, u⟩; rcases d' with ⟨e', u'⟩
      simp only at hdd; subst hdd
      cases u <;> cases u' <;> simp [rev]
    rcases this with rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, d, hd', rfl⟩
    · -- the next dart of `L`
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hd'
      have hrot : Cl (Nx hd tl A) (d' :: (l₂ ++ l₁)) := by
        have := Cl.rotate hcl; simpa using this
      rcases hcase : l₂ ++ l₁ with _ | ⟨z, rest⟩
      · rw [hcase] at hrot
        have := hrot.2 d' (by simp) d' (by simp)
        exact mem_filter.2 ⟨mem_univ _, d', by simp, this.1.symm⟩
      · rw [hcase] at hrot
        have := (List.isChain_cons_cons.1 hrot.1).1
        refine mem_filter.2 ⟨mem_univ _, z, ?_, this.1.symm⟩
        have hz : z ∈ l₂ ++ l₁ := by rw [hcase]; simp
        simp only [List.mem_append, List.mem_cons] at hz ⊢
        tauto
  -- an edge outside `L` at a vertex of `X`
  obtain ⟨x, hx, hxX⟩ : ∃ x : E × Bool, x.1 ∉ L.map Prod.fst ∧ src hd tl x ∈ X := by
    by_cases hXu : X = univ
    · exact ⟨(e₀, true), he₀, by rw [hXu]; exact mem_univ _⟩
    · obtain ⟨e, _, hcross⟩ := hc X hXn hXu
      have heL : e ∉ L.map Prod.fst := fun h => hcross
        ⟨fun _ => by simpa [src] using hends (e, false) h, fun _ => by simpa [src] using hends (e, true) h⟩
      by_cases h : hd e ∈ X
      · exact ⟨(e, true), heL, by simpa [src] using h⟩
      · refine ⟨(e, false), heL, ?_⟩
        have : tl e ∈ X := by tauto
        simpa [src] using this
  obtain ⟨O, o1, o2, o3, o4⟩ := orb x
  obtain ⟨d, hdL, hdx⟩ := (mem_filter.1 hxX).2
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hdL
  have hrot : Cl (Nx hd tl A) (d :: (l₂ ++ l₁)) := by
    have := Cl.rotate hcl; simpa using this
  have hperm : (d :: (l₂ ++ l₁)).Perm (l₁ ++ d :: l₂) := by
    have := List.perm_append_comm (l₁ := d :: l₂) (l₂ := l₁); simpa using this
  obtain ⟨O', p1, p2⟩ := Cl.merge hrot o1 hdx
  have hpm := hperm.map Prod.fst
  -- disjoint: the edges of the orbit stay outside
  have hdis : ∀ e, e ∈ (x :: O).map Prod.fst → e ∉ (l₁ ++ d :: l₂).map Prod.fst := by
    have all : ∀ i, (π^[i] x).1 ∉ (l₁ ++ d :: l₂).map Prod.fst := by
      intro i
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        intro h
        have := hinv _ h
        simp only [π, s1] at this
        exact ih this
    intro e he
    obtain ⟨i, rfl⟩ := o4 e he
    exact all i
  have hGood : Good (d :: (l₂ ++ l₁) ++ O') := by
    refine ⟨by simp, p2, ?_, fun c hcm => ?_⟩
    · rw [List.map_append]
      refine List.Nodup.append (hpm.nodup_iff.2 hnd) (p1.nodup_iff.2 o2) ?_
      intro e h1 h2
      exact hdis e (p1.mem_iff.1 h2) (hpm.mem_iff.1 h1)
    · rw [List.map_append, List.mem_append] at hcm ⊢
      rcases hcm with h | h
      · exact Or.inl (hpm.mem_iff.2 (hinv c (hpm.mem_iff.1 h)))
      · exact Or.inr (p1.mem_iff.2 (o3 c (p1.mem_iff.1 h)))
  have h1 := hLmax _ hGood
  have h2 := hperm.length_eq
  have h3 := p1.length_eq
  simp only [List.length_map, List.length_cons, List.length_append] at h1 h2 h3
  omega

end Circuit

/-! ### Selecting -/

section Select

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma arcs_concat {x : V} {l : List V} {y z : V} : arcs x (l ++ [y]) z = arcs x l y ++ [(y, z)] := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp [arcs, ih]

/-- A cyclic sequence in which no three consecutive positions are unselected. -/
lemma select [PseudoMetricSpace V] {m : ℕ} (hm : 0 < m) (v : ℕ → V) (sel : ℕ → Prop)
    (hv : ∀ i, v (i + m) = v i) (hs : ∀ i, sel (i + m) ↔ sel i) (h0 : sel 0)
    (h3 : ∀ i, sel i ∨ sel (i + 1) ∨ sel (i + 2))
    (hall : ∀ x, ∃ i < m, sel i ∧ v i = x)
    (hone : ∀ i < m, ∀ j < m, sel i → sel j → v i = v j → i = j) (hV : 3 ≤ Fintype.card V) :
    ∃ T, IsTour T ∧
      (∀ x y, s(x, y) ∈ T → ∃ i k, k ≤ 3 ∧ ((x = v i ∧ y = v (i + k)) ∨ (y = v i ∧ x = v (i + k)))) ∧
      length T ≤ ∑ i ∈ range m, dist (v i) (v (i + 1)) := by
  classical
  let H : V × V → Prop := fun p => ∃ i k, k ≤ 3 ∧ p.1 = v i ∧ p.2 = v (i + k)
  let lst : ℕ → List V := fun k => ((List.range k).filter fun i => sel i).map v
  have tri : ∀ i k, dist (v i) (v (i + k)) ≤ ∑ t ∈ range k, dist (v (i + t)) (v (i + t + 1)) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have := dist_triangle (v i) (v (i + k)) (v (i + k + 1))
      have e : i + (k + 1) = i + k + 1 := by omega
      rw [e]; linarith
  have gap : ∀ j k, j < k → (∀ i, j < i → i < k → ¬ sel i) → k ≤ j + 3 := by
    intro j k hjk hno
    by_contra hlt
    rcases h3 (j + 1) with h | h | h
    · exact hno _ (by omega) (by omega) h
    · exact hno _ (by omega) (by omega) h
    · exact hno _ (by omega) (by omega) h
  have main : ∀ k, 1 ≤ k → ∃ l j, lst k = v 0 :: l ∧ j < k ∧ (∀ i, j < i → i < k → ¬ sel i) ∧
      ∀ y, (H (v j, y) → ∀ p ∈ arcs (v 0) l y, H p) ∧
        cost (fun x y => dist x y) (arcs (v 0) l y) ≤
          (∑ i ∈ range j, dist (v i) (v (i + 1))) + dist (v j) y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨[], 0, by simp [lst, h0], by omega, fun i _ _ => by omega, fun y => ⟨?_, ?_⟩⟩
      · intro h p hp
        simp only [arcs, List.mem_singleton] at hp
        rw [hp]; exact h
      · simp [arcs, cost]
    | succ k hk ih =>
      obtain ⟨l, j, h1, h2, hno, h4⟩ := ih
      by_cases hsk : sel k
      · refine ⟨l ++ [v k], k, ?_, by omega, fun i _ _ => by omega, fun y => ⟨?_, ?_⟩⟩
        · have : lst (k + 1) = lst k ++ [v k] := by simp [lst, List.range_succ, hsk]
          rw [this, h1]; rfl
        · intro hy p hp
          rw [arcs_concat, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · refine (h4 (v k)).1 ⟨j, k - j, ?_, rfl, ?_⟩ p hp
            · have := gap j k h2 hno; omega
            · show v k = v (j + (k - j))
              congr 1; omega
          · exact hy
        · rw [arcs_concat]
          have e : cost (fun x y => dist x y) (arcs (v 0) l (v k) ++ [(v k, y)]) =
              cost (fun x y => dist x y) (arcs (v 0) l (v k)) + dist (v k) y := by
            simp [cost]
          rw [e]
          have g1 := (h4 (v k)).2
          have g2 := tri j (k - j)
          have e2 : j + (k - j) = k := by omega
          rw [e2] at g2
          have g3 : ∑ i ∈ range k, dist (v i) (v (i + 1)) = (∑ i ∈ range j, dist (v i) (v (i + 1))) +
              ∑ t ∈ range (k - j), dist (v (j + t)) (v (j + t + 1)) := by
            conv_lhs => rw [← e2]
            rw [sum_range_add]
          linarith
      · refine ⟨l, j, ?_, by omega, fun i hi hik => ?_, h4⟩
        · have : lst (k + 1) = lst k := by simp [lst, List.range_succ, hsk]
          rw [this, h1]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
          · exact hno i hi h
          · exact hsk
  obtain ⟨l, j, h1, h2, hno, h4⟩ := main m hm
  have hgap := gap j m h2 hno
  have hv0 : v m = v 0 := by simpa using hv 0
  have hnd : (v 0 :: l).Nodup := by
    rw [← h1]
    refine (List.nodup_range.filter _).map_on fun i hi k hk h => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hk
    exact hone i hi.1 k hk.1 hi.2 hk.2 h
  have hmem : ∀ x, x ∈ v 0 :: l := by
    intro x
    rw [← h1]
    obtain ⟨i, hi, hsi, rfl⟩ := hall x
    simp only [lst, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨i, ⟨hi, hsi⟩, rfl⟩
  have hlen : 3 ≤ (v 0 :: l).length := by
    have : (v 0 :: l).toFinset = univ := eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem x)
    have h5 := List.toFinset_card_of_nodup hnd
    rw [this, card_univ] at h5
    omega
  have hj : j + (m - j) = m := by omega
  refine ⟨edgeSet (carcs (v 0 :: l)), tour_of_list hnd hmem hlen, fun x y hxy => ?_, ?_⟩
  · simp only [edgeSet, List.mem_toFinset, List.mem_map] at hxy
    obtain ⟨p, hp, hpxy⟩ := hxy
    obtain ⟨i, k, hk, e1, e2⟩ := (h4 (v 0)).1 ⟨j, m - j, by omega, rfl, by
      show v 0 = v (j + (m - j)); rw [hj, hv0]⟩ p hp
    refine ⟨i, k, hk, ?_⟩
    rcases Sym2.eq_iff.1 hpxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h ▸ e1, h' ▸ e2⟩
    · exact Or.inr ⟨h ▸ e1, h' ▸ e2⟩
  · refine (length_edgeSet _).trans ?_
    have g1 := (h4 (v 0)).2
    have g2 := tri j (m - j)
    rw [hj, hv0] at g2
    have g3 : ∑ i ∈ range m, dist (v i) (v (i + 1)) = (∑ i ∈ range j, dist (v i) (v (i + 1))) +
        ∑ t ∈ range (m - j), dist (v (j + t)) (v (j + t + 1)) := by
      conv_lhs => rw [← hj]
      rw [sum_range_add]
    have g4 : cost (fun x y : V => dist x y) (carcs (v 0 :: l)) =
        cost (fun x y => dist x y) (arcs (v 0) l (v 0)) := rfl
    rw [g4]
    linarith

end Select

/-! ### The theorem -/

section Final

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]

/-- The selection applied to a circuit. -/
lemma core {E : Type*} [Fintype E] [DecidableEq E] {hd tl : E → V} {A : Finset E}
    (hA : ∀ e ∈ A, ∀ f ∈ A, hd e = hd f → e = f) {L : List (E × Bool)} (hcl : Cl (Nx hd tl A) L)
    (hnd : (L.map Prod.fst).Nodup) (hall : ∀ x, ∃ d ∈ L, src hd tl d = x)
    (hV : 3 ≤ Fintype.card V) :
    ∃ T, IsTour T ∧
      (∀ x y, s(x, y) ∈ T → ∃ (v : ℕ → V) (k : ℕ), k ≤ 3 ∧ v 0 = x ∧ v k = y ∧
        ∀ i, ∃ e, (v i = hd e ∧ v (i + 1) = tl e) ∨ (v i = tl e ∧ v (i + 1) = hd e)) ∧
      length T ≤ (L.map fun d => dist (hd d.1) (tl d.1)).sum := by
  classical
  have hcard : 0 < Fintype.card V := by omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.1 hcard
  set m := L.length with hm
  have hm0 : 0 < m := by
    obtain ⟨d, hd, _⟩ := hall x₀
    exact List.length_pos_of_mem hd
  let D : ℕ → E × Bool := fun i => L[i % m]'(Nat.mod_lt _ hm0)
  have hDm : ∀ i, D (i + m) = D i := fun i => by simp [D]
  have hDmod : ∀ i, D (i % m) = D i := fun i => by simp [D]
  have hDlt : ∀ i (h : i < m), D i = L[i] := fun i h => by simp [D, Nat.mod_eq_of_lt h]
  have hDinj : ∀ i j, (D i).1 = (D j).1 → i % m = j % m := by
    intro i j h
    have h1 := List.nodup_iff_injective_get.1 hnd
    have h2 := @h1 ⟨i % m, by rw [List.length_map]; exact Nat.mod_lt _ hm0⟩
      ⟨j % m, by rw [List.length_map]; exact Nat.mod_lt _ hm0⟩ (by simpa [D] using h)
    exact congrArg Fin.val h2
  have hNx : ∀ i, Nx hd tl A (D i) (D (i + 1)) := by
    have hlt : ∀ i < m, Nx hd tl A (D i) (D (i + 1)) := by
      intro i hi
      by_cases h : i + 1 < m
      · rw [hDlt i hi, hDlt _ h]
        exact List.isChain_iff_getElem.1 hcl.1 i h
      · have hi' : i + 1 = m := by omega
        have e1 : D (i + 1) = D 0 := by rw [hi']; simpa using hDm 0
        rw [e1, hDlt i hi, hDlt 0 hm0]
        refine hcl.2 _ ?_ _ ?_
        · rw [List.getLast?_eq_getElem?]
          have : L.length - 1 = i := by omega
          rw [this]; simp [hi]
        · rw [List.head?_eq_getElem?]; simp [hm0]
    intro i
    have h := hlt (i % m) (Nat.mod_lt _ hm0)
    have e2 : D (i % m + 1) = D (i + 1) := by
      rw [← hDmod (i % m + 1), ← hDmod (i + 1), Nat.mod_add_mod]
    rwa [hDmod, e2] at h
  let v : ℕ → V := fun i => src hd tl (D i)
  have hvm : ∀ i, v (i + m) = v i := fun i => by simp only [v, hDm]
  have hvmod : ∀ i, v (i % m) = v i := fun i => by simp only [v, hDmod]
  have hv1 : ∀ i, v (i + 1) = src hd tl (rev (D i)) := fun i => (hNx i).1.symm
  have hends : ∀ i, (v i = hd (D i).1 ∧ v (i + 1) = tl (D i).1) ∨
      (v i = tl (D i).1 ∧ v (i + 1) = hd (D i).1) := by
    intro i
    rw [hv1]
    rcases h : D i with ⟨e, b⟩
    cases b <;> simp [v, h, src, rev]
  -- choose an occurrence of every vertex
  have hpick : ∀ x, ∃ p < m, v p = x ∧ ∀ i < m, (D i).1 ∈ A → hd (D i).1 = x →
      p = i ∨ p = (i + 1) % m := by
    intro x
    by_cases hx : ∃ i < m, (D i).1 ∈ A ∧ hd (D i).1 = x
    · obtain ⟨i, hi, hiA, hix⟩ := hx
      have huniq : ∀ j < m, (D j).1 ∈ A → hd (D j).1 = x → j = i := by
        intro j hj h1 h2
        have := hDinj j i (hA _ h1 _ hiA (h2.trans hix.symm))
        rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at this
      rcases hends i with ⟨h, _⟩ | ⟨_, h⟩
      · exact ⟨i, hi, h.trans hix, fun j hj h1 h2 => Or.inl (huniq j hj h1 h2).symm⟩
      · refine ⟨(i + 1) % m, Nat.mod_lt _ hm0, by rw [hvmod]; exact h.trans hix, fun j hj h1 h2 => ?_⟩
        rw [huniq j hj h1 h2]; exact Or.inr rfl
    · obtain ⟨d, hdL, hdx⟩ := hall x
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hdL
      refine ⟨p, hp, ?_, fun i hi h1 h2 => absurd ⟨i, hi, h1, h2⟩ hx⟩
      simp only [v]
      rw [hDlt p hp]; exact hdx
  choose g g1 g2 g3 using hpick
  let sel : ℕ → Prop := fun i => g (v i) = i % m
  have hstep : ∀ i, (D i).1 ∈ A → sel i ∨ sel (i + 1) := by
    intro i hiA
    have h := g3 (hd (D i).1) (i % m) (Nat.mod_lt _ hm0) (by rw [hDmod]; exact hiA) (by rw [hDmod])
    have hgv := g2 (hd (D i).1)
    rcases h with h | h
    · left
      rw [h, hvmod] at hgv
      show g (v i) = i % m
      rw [hgv]; exact h
    · right
      rw [h, Nat.mod_add_mod, hvmod] at hgv
      show g (v (i + 1)) = (i + 1) % m
      rw [hgv, h, Nat.mod_add_mod]
  let k := g x₀
  have hsum : ∀ (f : ℕ → ℝ), (∀ i, f (i + m) = f i) → ∀ k, ∑ i ∈ range m, f (i + k) = ∑ i ∈ range m, f i := by
    intro f hf k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e1 := sum_range_succ (fun i => f (i + k)) m
      have e2 := sum_range_succ' (fun i => f (i + k)) m
      have e3 : f (m + k) = f (0 + k) := by rw [add_comm m k, hf, zero_add]
      have e4 : ∑ i ∈ range m, f (i + (k + 1)) = ∑ i ∈ range m, f (i + 1 + k) :=
        sum_congr rfl fun i _ => by congr 1; omega
      rw [e4, ← ih]
      linarith
  obtain ⟨T, t1, t2, t3⟩ := select hm0 (fun i => v (i + k)) (fun i => sel (i + k))
    (fun i => by
      have : i + m + k = i + k + m := by omega
      simp only [this, hvm])
    (fun i => by
      have : i + m + k = i + k + m := by omega
      simp only [this, sel, hvm, Nat.add_mod_right])
    (by
      show g (v (0 + k)) = (0 + k) % m
      rw [zero_add, g2, Nat.mod_eq_of_lt (g1 _)])
    (fun i => by
      have e1 : i + 1 + k = i + k + 1 := by omega
      have e2 : i + 2 + k = i + k + 1 + 1 := by omega
      simp only [e1, e2]
      rcases (hNx (i + k)).2 with h | h
      · rcases hstep _ h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hstep _ h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    (fun x => by
      have hk := g1 x₀
      refine ⟨(g x + (m - k)) % m, Nat.mod_lt _ hm0, ?_⟩
      have e1 : ((g x + (m - k)) % m + k) % m = g x := by
        rw [Nat.mod_add_mod]
        have : g x + (m - k) + k = g x + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (g1 x)]
      have e2 : v ((g x + (m - k)) % m + k) = x := by
        rw [← hvmod, e1, g2]
      exact ⟨by show g (v _) = _ % m; rw [e1, e2], e2⟩)
    (fun i hi j hj h1 h2 h => by
      have e1 : (i + k) % m = (j + k) % m := h1.symm.trans ((congrArg g h).trans h2)
      have e2 : i % m = j % m := Nat.ModEq.add_right_cancel' k e1
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e2)
    hV
  refine ⟨T, t1, fun x y hxy => ?_, t3.trans ?_⟩
  · obtain ⟨i, n, hn, h | h⟩ := t2 x y hxy
    · refine ⟨fun t => v (i + k + t), n, hn, h.1.symm, ?_, fun t => ⟨_, hends (i + k + t)⟩⟩
      show v (i + k + n) = y
      rw [h.2]; congr 1; omega
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨i', n', hn', h' | h'⟩ := t2 y x (by rw [Sym2.eq_swap]; exact hxy)
      · -- walk backwards: use the far end of the cyclic sequence
        refine ⟨fun t => if t ≤ n then v (i + k + (n - t)) else
            if (t - n) % 2 = 0 then v (i + k) else v (i + k + 1), n, hn, ?_, ?_, fun t => ?_⟩
        · simp only [zero_le, ite_true, Nat.sub_zero]
          rw [h2]; congr 1; omega
        · simp only [le_refl, ite_true, Nat.sub_self]
          exact h1.symm
        · have hsw : ∀ j, ∃ e, (v (j + 1) = hd e ∧ v j = tl e) ∨ (v (j + 1) = tl e ∧ v j = hd e) :=
            fun j => ⟨_, (hends j).symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩
          rcases Nat.lt_trichotomy t n with h3 | h3 | h3
          · have e1 : i + k + (n - t) = i + k + (n - (t + 1)) + 1 := by omega
            simp only [h3.le, Nat.succ_le_of_lt h3, ite_true, e1]
            exact hsw _
          · subst h3
            simp only [le_refl, ite_true, Nat.sub_self, add_zero,
              show ¬ t + 1 ≤ t by omega, ite_false, show (t + 1 - t) % 2 = 1 by omega, one_ne_zero]
            exact ⟨_, hends (i + k)⟩
          · simp only [show ¬ t ≤ n by omega, show ¬ t + 1 ≤ n by omega, ite_false]
            by_cases hp : (t - n) % 2 = 0
            · simp only [hp, ite_true, show ¬ (t + 1 - n) % 2 = 0 by omega, ite_false]
              exact ⟨_, hends (i + k)⟩
            · simp only [hp, ite_false, show (t + 1 - n) % 2 = 0 by omega, ite_true]
              exact hsw _
      · refine ⟨fun t => v (i' + k + t), n', hn', h'.1.symm, ?_, fun t => ⟨_, hends (i' + k + t)⟩⟩
        show v (i' + k + n') = y
        rw [h'.2]; congr 1; omega
  · have h1 := hsum (fun i => dist (v i) (v (i + 1)))
      (fun i => by
        have : i + m + 1 = i + 1 + m := by omega
        simp only [this, hvm]) k
    have h2 : ∀ i, dist (v i) (v (i + 1)) = dist (hd (D i).1) (tl (D i).1) := by
      intro i
      rcases hends i with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, dist_comm]
    have h3 : (L.map fun d => dist (hd d.1) (tl d.1)).sum =
        ∑ i ∈ range m, dist (hd (D i).1) (tl (D i).1) := by
      rw [← Fin.sum_univ_getElem, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (finCongr (by rw [List.length_map])) _ _ fun i => ?_
      have hi : i.val < m := by exact lt_of_lt_of_eq i.isLt (List.length_map _)
      simp [hDlt i.val hi]
    rw [h3, ← sum_congr rfl fun i _ => h2 i, ← h1]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    have : i + 1 + k = i + k + 1 := by omega
    rw [this]

/-- **The cube theorem.** Every closed walk through all vertices of a graph `S` gives a Hamiltonian
cycle of the cube of `S` that is no longer, in any metric. -/
theorem cube_tour (S : SimpleGraph V) (hV : 3 ≤ Fintype.card V) {u : V} (p : S.Walk u u)
    (hp : ∀ x, x ∈ p.support) :
    ∃ T, IsTour T ∧ (∀ x y, s(x, y) ∈ T → ∃ q : S.Walk x y, q.length ≤ 3) ∧
      length T ≤ (p.darts.map fun d => dist d.fst d.snd).sum := by
  classical
  haveI : Nonempty V := ⟨u⟩
  let a : Fin p.length → V := fun i => p.getVert i
  let b : Fin p.length → V := fun i => p.getVert (i + 1)
  have hab : ∀ i, S.Adj (a i) (b i) := fun i => p.adj_getVert_succ i.isLt
  have hconn : Conn a b univ := by
    intro X hX hXu
    by_contra hno
    push Not at hno
    have hall : ∀ i, i ≤ p.length → (p.getVert i ∈ X ↔ p.getVert 0 ∈ X) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        rw [← ih (by omega)]
        have := hno ⟨i, by omega⟩ (mem_univ _)
        exact this.symm
    have hv : ∀ x, x ∈ X ↔ p.getVert 0 ∈ X := by
      intro x
      obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hp x)
      exact hall i hi
    obtain ⟨x, hx⟩ := hX
    exact hXu (eq_univ_iff_forall.2 fun y => (hv y).2 ((hv x).1 hx))
  have heven : ∀ v, Even (dg a b univ v) := by
    intro v
    have e1 : #{e : Fin p.length | a e = v} = ∑ i ∈ range p.length, if p.getVert i = v then 1 else 0 := by
      rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if p.getVert i = v then 1 else 0)]
    have e2 : #{e : Fin p.length | b e = v} = ∑ i ∈ range p.length, if p.getVert (i + 1) = v then 1 else 0 := by
      rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if p.getVert (i + 1) = v then 1 else 0)]
    have e3 := sum_range_succ (fun i => if p.getVert i = v then 1 else 0) p.length
    have e4 := sum_range_succ' (fun i => if p.getVert i = v then 1 else 0) p.length
    rw [SimpleGraph.Walk.getVert_length] at e3
    rw [SimpleGraph.Walk.getVert_zero] at e4
    unfold dg
    exact ⟨#{e : Fin p.length | a e = v}, by rw [e1, e2]; omega⟩
  obtain ⟨M, hd, _, hMc, hMe, hMh, hM2⟩ := exists_thin hconn heven
  let hd' : M → V := fun e => hd e
  let tl' : M → V := fun e => if hd e = a e then b e else a e
  have hends : ∀ e : M, (hd' e = a e ∧ tl' e = b e) ∨ (hd' e = b e ∧ tl' e = a e) := by
    intro e
    by_cases h : hd e = a e
    · exact Or.inl ⟨h, by simp [tl', h]⟩
    · exact Or.inr ⟨(hMh e e.2).resolve_left h, by simp [tl', h]⟩
  have hcnt : ∀ (P : Fin p.length → Prop) [DecidablePred P], #{e : M | P e} = #{e ∈ M | P e} := by
    intro P _
    rw [card_filter, card_filter, ← sum_coe_sort M fun e => if P e then 1 else 0]
  have hdeg : ∀ v, #{e | hd' e = v} + #{e | tl' e = v} = dg a b M v := by
    intro v
    unfold dg
    rw [← hcnt fun e => a e = v, ← hcnt fun e => b e = v, card_filter, card_filter, card_filter,
      card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  obtain ⟨A, hA1, hA2⟩ := exists_A hd' tl' (fun v => by rw [hcnt fun e => hd e = v]; exact hM2 v)
    (fun v => by rw [hdeg]; exact hMe v)
  have hMc' : Conn hd' tl' univ := by
    intro X h1 h2
    obtain ⟨e, he, hc⟩ := hMc X h1 h2
    refine ⟨⟨e, he⟩, mem_univ _, ?_⟩
    rcases hends ⟨e, he⟩ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; exact hc
    · rw [h3, h4]; exact fun h => hc h.symm
  have hsing : ∀ x : V, ({x} : Finset V) ≠ univ := fun x h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this; omega
  have hcut : ∀ x, ∃ e : M, hd' e = x ∨ tl' e = x := by
    intro x
    obtain ⟨e, _, he⟩ := hMc' {x} ⟨x, mem_singleton_self x⟩ (hsing x)
    refine ⟨e, ?_⟩
    simp only [mem_singleton] at he
    tauto
  haveI : Nonempty M := ⟨(hcut u).choose⟩
  obtain ⟨L, l1, l2, l3⟩ := exists_circuit (A := A) (fun v => by rw [hdeg]; exact hMe v) hA2 hMc'
  have hnext : ∀ d ∈ L, ∃ d' ∈ L, src hd' tl' (rev d) = src hd' tl' d' := by
    intro d hdL
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hdL
    have hrot : Cl (Nx hd' tl' A) (d :: (y ++ x)) := by
      have := Cl.rotate l1; simpa using this
    rcases hcase : y ++ x with _ | ⟨z, rest⟩
    · rw [hcase] at hrot
      exact ⟨d, by simp, (hrot.2 d (by simp) d (by simp)).1⟩
    · rw [hcase] at hrot
      refine ⟨z, ?_, (List.isChain_cons_cons.1 hrot.1).1.1⟩
      have hz : z ∈ y ++ x := by rw [hcase]; simp
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
  have hall : ∀ x, ∃ d ∈ L, src hd' tl' d = x := by
    intro x
    obtain ⟨e, he⟩ := hcut x
    obtain ⟨⟨e', t⟩, hdL, rfl⟩ := List.mem_map.1 (l3 e)
    obtain ⟨d', hd'L, hdd⟩ := hnext _ hdL
    have hx : src hd' tl' (e', t) = x ∨ src hd' tl' (rev (e', t)) = x := by
      cases t <;> simp [src, rev] <;> tauto
    rcases hx with h | h
    · exact ⟨_, hdL, h⟩
    · exact ⟨d', hd'L, hdd.symm.trans h⟩
  obtain ⟨T, t1, t2, t3⟩ := core hA1 l1 l2 hall hV
  refine ⟨T, t1, fun x y hxy => ?_, t3.trans ?_⟩
  · obtain ⟨v, k, hk, rfl, rfl, hv⟩ := t2 x y hxy
    have hadj : ∀ i, S.Adj (v i) (v (i + 1)) := by
      intro i
      obtain ⟨e, he⟩ := hv i
      have := hab e
      rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h3, h4, h1, h2] <;> first | exact this | exact this.symm
    have hw : ∀ k, ∃ q : S.Walk (v 0) (v k), q.length = k := by
      intro k
      induction k with
      | zero => exact ⟨.nil, rfl⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        exact ⟨q.concat (hadj k), by rw [SimpleGraph.Walk.length_concat, hq]⟩
    obtain ⟨q, hq⟩ := hw k
    exact ⟨q, hq.le.trans hk⟩
  · have h1 : (L.map fun d => dist (hd' d.1) (tl' d.1)).sum = ∑ e : M, dist (hd' e) (tl' e) := by
      have : (L.map Prod.fst).toFinset = univ :=
        eq_univ_iff_forall.2 fun e => List.mem_toFinset.2 (l3 e)
      rw [← this, List.sum_toFinset _ l2, List.map_map]; rfl
    have h2 : ∑ e : M, dist (hd' e) (tl' e) = ∑ e ∈ M, dist (a e) (b e) := by
      rw [← sum_coe_sort M fun e => dist (a e) (b e)]
      refine sum_congr rfl fun e _ => ?_
      rcases hends e with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4]
      · rw [h3, h4, dist_comm]
    have h3 : ∑ e ∈ M, dist (a e) (b e) ≤ ∑ e, dist (a e) (b e) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => dist_nonneg
    have h4 : ∀ {x y : V} (q : S.Walk x y), (q.darts.map fun d => dist d.fst d.snd).sum =
        ∑ i ∈ range q.length, dist (q.getVert i) (q.getVert (i + 1)) := by
      intro x y q
      induction q with
      | nil => simp
      | cons h q ih =>
        rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih,
          SimpleGraph.Walk.length_cons, sum_range_succ']
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, zero_add]
        ring
    rw [h1, h2, h4, ← Fin.sum_univ_eq_sum_range (fun i => dist (p.getVert i) (p.getVert (i + 1)))]
    exact h3

/-- **Spanners.** If any two points are joined in `S` by a walk of length at most `t` times their
distance, the cube of `S` contains, for every tour, one at most `t` times as long. -/
theorem cube_spanner (S : SimpleGraph V) {t : ℝ}
    (hS : ∀ x y, ∃ q : S.Walk x y, (q.darts.map fun d => dist d.fst d.snd).sum ≤ t * dist x y)
    {T₀ : Finset (Sym2 V)} (hT : IsTour T₀) :
    ∃ T, IsTour T ∧ (∀ x y, s(x, y) ∈ T → ∃ q : S.Walk x y, q.length ≤ 3) ∧
      length T ≤ t * length T₀ := by
  classical
  obtain ⟨n, hn0, f, hn, rfl⟩ := hT
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr f, ZMod.card]
  have hw : ∀ k : ℕ, ∃ q : S.Walk (f 0) (f (k : ZMod n)), (∀ i ≤ k, f (i : ZMod n) ∈ q.support) ∧
      (q.darts.map fun d => dist d.fst d.snd).sum ≤
        ∑ i ∈ range k, t * dist (f (i : ZMod n)) (f ((i : ZMod n) + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨(SimpleGraph.Walk.nil : S.Walk (f 0) (f 0)).copy rfl (by simp), fun i hi => ?_, ?_⟩
      · obtain rfl : i = 0 := by omega
        simp
      · simp
    | succ k ih =>
      obtain ⟨q, q1, q2⟩ := ih
      obtain ⟨r, hr⟩ := hS (f (k : ZMod n)) (f ((k : ZMod n) + 1))
      refine ⟨(q.append r).copy rfl (by push_cast; rfl), fun i hi => ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_append_iff]
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact Or.inl (q1 i (by omega))
        · obtain rfl : i = k + 1 := by omega
          right
          have : ((k + 1 : ℕ) : ZMod n) = (k : ZMod n) + 1 := by push_cast; rfl
          rw [this]
          exact SimpleGraph.Walk.end_mem_support r
      · rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append,
          sum_range_succ]
        linarith
  obtain ⟨q, q1, q2⟩ := hw n
  obtain ⟨T, t1, t2, t3⟩ := cube_tour S (by omega) (q.copy rfl (by simp)) (fun x => by
    rw [SimpleGraph.Walk.support_copy]
    have := q1 (f.symm x).val (ZMod.val_lt _).le
    rwa [ZMod.natCast_val, ZMod.cast_id, Equiv.apply_symm_apply] at this)
  refine ⟨T, t1, t2, t3.trans ?_⟩
  rw [SimpleGraph.Walk.darts_copy]
  refine q2.trans (le_of_eq ?_)
  rw [← mul_sum, length_tour hn f]
  congr 1
  exact sum_nbij' (fun i : ℕ => (i : ZMod n)) ZMod.val (fun _ _ => mem_univ _)
    (fun z _ => mem_range.2 (ZMod.val_lt z))
    (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z)
    (fun _ _ => rfl)

end Final

end Cube

end TourSuperclass

#print axioms TourSuperclass.Cube.cube_tour
#print axioms TourSuperclass.Cube.cube_spanner
