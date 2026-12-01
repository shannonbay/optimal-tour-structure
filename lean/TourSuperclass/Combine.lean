import TourSuperclass.Barrier

/-!
Section 4 of `open/edge_addition/BARRIER.md`: from a sparse graph that contains a near-optimal linear
forest one reads off a short list of formulas that contains a satisfiable one, if there is one.

The two published ingredients are hypotheses here: a graph that is a union of induced matchings (`RS`),
and an encoding of the formulas by constraints with outputs that has a gap (`Enc` and `IsEnc`).
Running times are not modelled. The selector is an explicit function of the algorithm's output.
-/

open Finset

namespace TourSuperclass

namespace Barrier

set_option linter.unusedSectionVars false

/-- A graph on `m` vertices that contains `k` disjoint induced matchings. The `r`-th one matches the
vertices of `S r` by `mate r`. -/
structure RS (k m : ℕ) where
  adj : Fin m → Fin m → Prop
  symm : ∀ i j, adj i j → adj j i
  S : Fin k → Finset (Fin m)
  mate : Fin k → Fin m → Fin m
  mate_mem : ∀ r, ∀ i ∈ S r, mate r i ∈ S r
  mate_mate : ∀ r, ∀ i ∈ S r, mate r (mate r i) = i
  mate_adj : ∀ r, ∀ i ∈ S r, adj i (mate r i)
  induced : ∀ r, ∀ i ∈ S r, ∀ j ∈ S r, adj i j → j = mate r i
  disjoint : ∀ r r', ∀ i, i ∈ S r → i ∈ S r' → mate r i = mate r' i → r = r'

/-- A formula whose outputs are `w` copies of each of `m` bits. -/
structure Enc (m : ℕ) where
  ι : Type
  κ : Type
  ν : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  [fν : Fintype ν]
  [dν : DecidableEq ν]
  [dκ : DecidableEq κ]
  s : Sys ι κ ν
  w : ℕ
  o : Fin m → Fin w → ι
  o_out : ∀ i j, s.kind (o i j) = .out
  o_surj : ∀ x, s.kind x = .out → ∃ i j, o i j = x
  o_inj : ∀ i j i' j', s.var (o i j) = s.var (o i' j') → i = i' ∧ j = j'

attribute [instance] Enc.fι Enc.dι Enc.fν Enc.dν Enc.dκ

variable {k m : ℕ}

/-- The edges of the copies of the graph: one copy for every `j` and each of the two slots. -/
def Enc.X (E : Enc m) (R : RS k m) (x y : Vx E.ι) : Prop :=
  ∃ i i' j, ∃ p : Fin 4, (p = 1 ∨ p = 2) ∧ x = bv (E.o i j) p ∧ y = bv (E.o i' j) p ∧ R.adj i i'

/-- The edges of the whole graph. -/
def Enc.F (E : Enc m) (R : RS k m) (x y : Vx E.ι) : Prop := Adj E.s x y ∨ E.X R x y

/-- A linear forest of the whole graph (with degrees at most those needed). -/
def Enc.Forest (E : Enc m) (R : RS k m) (L : Finset (Sym2 (Vx E.ι))) : Prop :=
  (∀ x y, s(x, y) ∈ L → E.F R x y) ∧ (∀ x, dg L x ≤ need E.s x) ∧ Acyc L

/-- The copies of the edges of the `r`-th matching, counted once at each end. -/
def Enc.ends (E : Enc m) (R : RS k m) (r : Fin k) : Finset (Fin m × Fin E.w × Fin 4) :=
  R.S r ×ˢ (univ ×ˢ {1, 2})

/-- The edge of the `r`-th matching at that end. -/
def Enc.ed (E : Enc m) (R : RS k m) (r : Fin k) (t : Fin m × Fin E.w × Fin 4) : Sym2 (Vx E.ι) :=
  s(bv (E.o t.1 t.2.1) t.2.2, bv (E.o (R.mate r t.1) t.2.1) t.2.2)

/-- The selector: the matchings of which at least half is contained in `G`. -/
def Enc.sel (E : Enc m) (R : RS k m) (G : Finset (Sym2 (Vx E.ι))) : Finset (Fin k) :=
  {r | E.w * #(R.S r) ≤ #{t ∈ E.ends R r | E.ed R r t ∈ G}}

/-- The encoding represents the formulas: `D` bounds occurrences; for a satisfiable formula `r` the
indicator of `S r` on the outputs extends to a satisfying assignment; and an assignment that violates
at most `z` clauses agrees, up to `e` outputs, with `S r` for a satisfiable `r`. -/
structure IsEnc (E : Enc m) (R : RS k m) (good : Fin k → Prop) (D z e : ℕ) : Prop where
  occ : ∀ v, #{i | E.s.var i = v} ≤ D
  complete : ∀ r, good r → ∃ a : E.ν → Bool,
    (∀ i, E.s.kind i ≠ .out → ClauseSat E.s a i) ∧
    ∀ i j, a (E.s.var (E.o i j)) = decide (i ∈ R.S r)
  sound : ∀ (a : E.ν → Bool) (C : Finset E.κ), #C ≤ z →
    (∀ i, E.s.kind i ≠ .out → E.s.cl i ∉ C → ClauseSat E.s a i) →
    ∃ r, good r ∧ #{t : Fin m × Fin E.w | a (E.s.var (E.o t.1 t.2)) ≠ decide (t.1 ∈ R.S r)} ≤ e

variable {E : Enc m} {R : RS k m}

lemma Enc.o_eq {i i' : Fin m} {j j' : Fin E.w} (h : E.o i j = E.o i' j') : i = i' ∧ j = j' :=
  E.o_inj i j i' j' (by rw [h])

lemma Enc.bv_eq {i i' : Fin m} {j j' : Fin E.w} {p p' : Fin 4}
    (h : bv (E.o i j) p = bv (E.o i' j') p') : i = i' ∧ j = j' ∧ p = p' := by
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := E.o_eq h.1
  exact ⟨h1, h2, h.2⟩

lemma Enc.X_slot {x y : Vx E.ι} (h : E.X R x y) : Slot E.s x ∧ Slot E.s y := by
  obtain ⟨i, i', j, p, hp, rfl, rfl, _⟩ := h
  exact ⟨⟨E.o_out i j, hp⟩, ⟨E.o_out i' j, hp⟩⟩

/-- **Completeness.** If some formula is satisfiable, there is a linear forest without excess. -/
theorem combine_complete {good : Fin k → Prop} {D z e : ℕ} (hE : IsEnc E R good D z e) {r : Fin k}
    (hr : good r) : ∃ L, E.Forest R L ∧ excess E.s L = 0 := by
  obtain ⟨a, ha1, ha2⟩ := hE.complete r hr
  let Mx : Vx E.ι → Vx E.ι → Prop := fun x y => ∃ i j, ∃ p : Fin 4, (p = 1 ∨ p = 2) ∧ i ∈ R.S r ∧
    x = bv (E.o i j) p ∧ y = bv (E.o (R.mate r i) j) p
  have hMX : ∀ x y, Mx x y → E.X R x y := by
    rintro x y ⟨i, j, p, hp, hi, rfl, rfl⟩
    exact ⟨i, _, j, p, hp, rfl, rfl, R.mate_adj r i hi⟩
  obtain ⟨L, h1, h2, h3⟩ := interface_complete a ha1 Mx
    (by
      rintro x y ⟨i, j, p, hp, hi, rfl, rfl⟩
      exact ⟨R.mate r i, j, p, hp, R.mate_mem r i hi, rfl, by rw [R.mate_mate r i hi]⟩)
    (fun x y h => (Enc.X_slot (hMX x y h)).1)
    (by
      rintro x p ⟨hk, hp⟩ hax
      obtain ⟨i, j, rfl⟩ := E.o_surj x hk
      rw [ha2] at hax
      have hi : i ∈ R.S r := by simpa using hax
      refine ⟨bv (E.o (R.mate r i) j) p, fun y => ⟨?_, ?_⟩⟩
      · rintro ⟨i', j', p', _, _, h1, rfl⟩
        obtain ⟨rfl, rfl, rfl⟩ := Enc.bv_eq h1
        rfl
      · rintro rfl
        exact ⟨i, j, p, hp, hi, rfl, rfl⟩)
    (by
      rintro x p y hax ⟨i, j, p', _, hi, h1, _⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
      rw [h1.1, ha2] at hax
      simp [hi] at hax)
  refine ⟨L, ⟨fun x y hxy => ?_, fun x => (h2 x).le, h3⟩, ?_⟩
  · rcases (h1 x y).1 hxy with h | ⟨v, h⟩ | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨_, v, h⟩)
    · exact Or.inr (hMX x y h)
  · unfold excess
    exact sum_eq_zero fun x _ => by rw [h2 x]; omega

/-- **Near-optimal forests contain most of the matching of a satisfiable formula.** -/
theorem combine_sound {good : Fin k → Prop} {D z e : ℕ} (hE : IsEnc E R good D z e)
    {L : Finset (Sym2 (Vx E.ι))} (hL : E.Forest R L) (hx : 2 * D * excess E.s L ≤ z) :
    ∃ r, good r ∧ #{t ∈ E.ends R r | E.ed R r t ∉ L} ≤ 6 * (2 * excess E.s L + e) := by
  classical
  obtain ⟨hL1, hL2, hL3⟩ := hL
  obtain ⟨a, B, hB, ⟨C, hC, hCs⟩, hout⟩ := interface_sound (X := E.X R) hL1
    (fun x y h => (Enc.X_slot h).1) (fun x y h => (Enc.X_slot h).2) hL2 hL3 hE.occ
  obtain ⟨r, hr, he⟩ := hE.sound a C (hC.trans hx) hCs
  refine ⟨r, hr, ?_⟩
  -- exceptional outputs
  let Bad : Finset (Fin m × Fin E.w) := {t | E.s.var (E.o t.1 t.2) ∈ B}
  let Dis : Finset (Fin m × Fin E.w) := {t | a (E.s.var (E.o t.1 t.2)) ≠ decide (t.1 ∈ R.S r)}
  let Exc := Bad ∪ Dis
  have hBad : #Bad ≤ #B := by
    refine card_le_card_of_injOn (fun t => E.s.var (E.o t.1 t.2)) (fun t ht => ?_) ?_
    · exact (mem_filter.1 ht).2
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      obtain ⟨h1, h2⟩ := E.o_inj _ _ _ _ h
      simp only at h1 h2
      rw [h1, h2]
  have hExc : #Exc ≤ 2 * excess E.s L + e := by
    have := card_union_le Bad Dis
    have h2 : #Dis ≤ e := he
    show #(Bad ∪ Dis) ≤ _
    omega
  -- an unexceptional output has its outside edges as it should
  have hok : ∀ t ∉ Exc, ∀ p : Fin 4, (p = 1 ∨ p = 2) →
      (t.1 ∉ R.S r → ∀ y, s(bv (E.o t.1 t.2) p, y) ∈ L → ¬ E.X R (bv (E.o t.1 t.2) p) y) ∧
      (t.1 ∈ R.S r → ∃ y, s(bv (E.o t.1 t.2) p, y) ∈ L ∧ E.X R (bv (E.o t.1 t.2) p) y) := by
    intro t ht p hp
    have h1 : E.s.var (E.o t.1 t.2) ∉ B := fun h =>
      ht (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
    have h2 : a (E.s.var (E.o t.1 t.2)) = decide (t.1 ∈ R.S r) := by
      by_contra h
      exact ht (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
    obtain ⟨g1, g2⟩ := hout _ (E.o_out t.1 t.2) h1 p hp
    constructor
    · intro hn
      exact g1 (by rw [h2]; simpa using hn)
    · intro hn
      obtain ⟨y, hy⟩ := g2 (by rw [h2]; simpa using hn)
      exact ⟨y, (hy y).2 rfl⟩
  let W1 : Finset (Fin m × Fin E.w × Fin 4) :=
    (Exc ×ˢ ({1, 2} : Finset (Fin 4))).image fun t => (t.1.1, t.1.2, t.2)
  let W2 : Finset (Fin m × Fin E.w × Fin 4) :=
    (Exc ×ˢ ({1, 2} : Finset (Fin 4))).biUnion fun t =>
      ({i | s(bv (E.o t.1.1 t.1.2) t.2, bv (E.o i t.1.2) t.2) ∈ L} : Finset (Fin m)).image
        fun i => (i, t.1.2, t.2)
  have hprod : #(Exc ×ˢ ({1, 2} : Finset (Fin 4))) = 2 * #Exc := by
    rw [card_product]
    have : #({1, 2} : Finset (Fin 4)) = 2 := by decide
    rw [this, mul_comm]
  have hW1 : #W1 ≤ 2 * #Exc := by
    rw [← hprod]; exact card_image_le
  have hW2 : #W2 ≤ 4 * #Exc := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g := fun _ => 2) fun t _ => ?_).trans ?_
    · refine card_image_le.trans ?_
      have : dg L (bv (E.o t.1.1 t.1.2) t.2) ≤ 2 := hL2 (bv (E.o t.1.1 t.1.2) t.2)
      refine le_trans ?_ this
      unfold dg
      refine card_le_card_of_injOn (fun i => bv (E.o i t.1.2) t.2) (fun i hi => ?_) ?_
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩)
      · intro i _ i' _ h
        exact (Enc.bv_eq h).1
    · rw [sum_const, hprod, smul_eq_mul]; omega
  have hsub : ({t ∈ E.ends R r | E.ed R r t ∉ L} : Finset _) ⊆ W1 ∪ W2 := by
    rintro ⟨i, j, p⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨hi, h3⟩ := mem_product.1 h1
    obtain ⟨_, hp⟩ := mem_product.1 h3
    simp only at hi hp
    have hp' : p = 1 ∨ p = 2 := by simpa using hp
    by_cases hexc : (i, j) ∈ Exc
    · exact mem_union_left _ (mem_image.2 ⟨((i, j), p), mem_product.2 ⟨hexc, hp⟩, rfl⟩)
    · obtain ⟨y, hy1, hy2⟩ := (hok (i, j) hexc p hp').2 hi
      obtain ⟨i1, i2, j', p', _, e1, rfl, hadj⟩ := id hy2
      obtain ⟨rfl, rfl, rfl⟩ := Enc.bv_eq e1
      by_cases hexc2 : (i2, j) ∈ Exc
      · refine mem_union_right _ (mem_biUnion.2 ⟨((i2, j), p), mem_product.2 ⟨hexc2, hp⟩, ?_⟩)
        refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        rw [Sym2.eq_swap]; exact hy1
      · exfalso
        have hi2 : i2 ∈ R.S r := by
          by_contra hn
          refine (hok (i2, j) hexc2 p hp').1 hn (bv (E.o i j) p) ?_ ?_
          · rw [Sym2.eq_swap]; exact hy1
          · exact ⟨i2, i, j, p, hp', rfl, rfl, R.symm _ _ hadj⟩
        have := R.induced r i hi i2 hi2 hadj
        rw [this] at hy1
        exact h2 hy1
  have h1 := card_le_card hsub
  have h2 := card_union_le W1 W2
  omega

/-- **The selector keeps a satisfiable formula.** -/
theorem sel_good {good : Fin k → Prop} {D z e : ℕ} (hE : IsEnc E R good D z e)
    {G L : Finset (Sym2 (Vx E.ι))} (hL : E.Forest R L) (hLG : L ⊆ G)
    (hx : 2 * D * excess E.s L ≤ z)
    (hS : ∀ r, 6 * (2 * excess E.s L + e) ≤ E.w * #(R.S r)) : ∃ r ∈ E.sel R G, good r := by
  obtain ⟨r, hr, hmiss⟩ := combine_sound hE hL hx
  refine ⟨r, mem_filter.2 ⟨mem_univ _, ?_⟩, hr⟩
  have hends : #(E.ends R r) = 2 * (E.w * #(R.S r)) := by
    unfold Enc.ends
    rw [card_product, card_product, card_univ, Fintype.card_fin]
    have : #({1, 2} : Finset (Fin 4)) = 2 := by decide
    rw [this]; ring
  have h1 : #{t ∈ E.ends R r | E.ed R r t ∈ L} + #{t ∈ E.ends R r | ¬ E.ed R r t ∈ L} =
      #(E.ends R r) := card_filter_add_card_filter_not _
  have h2 : #{t ∈ E.ends R r | E.ed R r t ∈ L} ≤ #{t ∈ E.ends R r | E.ed R r t ∈ G} :=
    card_le_card fun t ht => mem_filter.2 ⟨(mem_filter.1 ht).1, hLG (mem_filter.1 ht).2⟩
  have h3 := hS r
  omega

/-- **The selector is short.** -/
theorem sel_card {G : Finset (Sym2 (Vx E.ι))} {σ : ℕ} (hσ : ∀ r, σ ≤ E.w * #(R.S r)) :
    #(E.sel R G) * σ ≤ 2 * #G := by
  classical
  let T : Finset ((_ : Fin k) × (Fin m × Fin E.w × Fin 4)) :=
    (E.sel R G).sigma fun r => {t ∈ E.ends R r | E.ed R r t ∈ G}
  have h1 : #(E.sel R G) * σ ≤ #T := by
    rw [card_sigma, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun r hr => (hσ r).trans (mem_filter.1 hr).2
  refine h1.trans ?_
  refine card_le_mul_card_image_of_maps_to
    (f := fun u : (_ : Fin k) × (Fin m × Fin E.w × Fin 4) => E.ed R u.1 u.2)
    (fun u hu => by
      have h := (mem_sigma.1 hu).2
      simp only [mem_filter] at h
      exact h.2) 2 fun x _ => ?_
  by_cases hne : ({u ∈ T | E.ed R u.1 u.2 = x} : Finset _).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨⟨r, i, j, p⟩, hu⟩ := hne
  obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
  have hi : i ∈ R.S r := (mem_product.1 (mem_filter.1 (mem_sigma.1 hu1).2).1).1
  have hsub : ({u ∈ T | E.ed R u.1 u.2 = x} : Finset _) ⊆
      {⟨r, i, j, p⟩, ⟨r, R.mate r i, j, p⟩} := by
    rintro ⟨r', i', j', p'⟩ hv
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    have hi' : i' ∈ R.S r' := (mem_product.1 (mem_filter.1 (mem_sigma.1 hv1).2).1).1
    have heq : E.ed R r' (i', j', p') = E.ed R r (i, j, p) := hv2.trans hu2.symm
    unfold Enc.ed at heq
    simp only at heq
    rcases Sym2.eq_iff.1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Enc.bv_eq e1
      have := (Enc.bv_eq e2).1
      have := R.disjoint r' r i' hi' hi this
      subst this
      simp
    · obtain ⟨h1, rfl, rfl⟩ := Enc.bv_eq e1
      have h2 := (Enc.bv_eq e2).1
      have hm : i' ∈ R.S r := by rw [h1]; exact R.mate_mem r i hi
      have hmm : R.mate r i' = i := by rw [h1]; exact R.mate_mate r i hi
      have := R.disjoint r' r i' hi' hm (by rw [h2, hmm])
      subst this
      rw [h1]
      simp
  refine (card_le_card hsub).trans card_le_two

/-- **The constants.** Given absolute constants `A`, `D`, `ρ`, `ζ` for the encodings and the induced
matchings, there is `δ > 0` such that for every `C` there is a bound `K` with the following property.
Let `N` be the number of vertices. If a graph `G` with at most `C N` edges contains a linear forest with
excess at most `δ N`, then the selector returns at most `K` formulas, one of which is satisfiable.

The order of quantifiers is the point: `δ` does not depend on `C`. -/
theorem barrier_constants {A ρ ζ : ℝ} {D : ℕ} (hA : 0 < A) (hD : 0 < D) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 < C → ∃ K : ℕ,
      ∀ (k m : ℕ) (R : RS k m) (E : Enc m) (good : Fin k → Prop) (z e : ℕ)
        (G L : Finset (Sym2 (Vx E.ι))), IsEnc E R good D z e →
        0 < m → 0 < E.w → (Fintype.card (Vx E.ι) : ℝ) ≤ A * (m * E.w) →
        (∀ r, ρ * m ≤ #(R.S r)) → ζ * Fintype.card (Vx E.ι) ≤ z → (e : ℝ) ≤ ρ / 12 * (m * E.w) →
        E.Forest R L → L ⊆ G → (excess E.s L : ℝ) ≤ δ * Fintype.card (Vx E.ι) →
        (#G : ℝ) ≤ C * Fintype.card (Vx E.ι) →
        #(E.sel R G) ≤ K ∧ ∃ r ∈ E.sel R G, good r := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨min (ζ / (2 * D)) (ρ / (24 * A)), lt_min (by positivity) (by positivity), fun C hC => ?_⟩
  refine ⟨⌈2 * C * A / ρ⌉₊, ?_⟩
  intro k m R E good z e G L hE hm hw hN hS hz he hL hLG hx hG
  set N : ℝ := ((Fintype.card (Vx E.ι) : ℕ) : ℝ) with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hmw : (0 : ℝ) < m * E.w := by
    have h1 : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : (0 : ℝ) < E.w := by exact_mod_cast hw
    positivity
  have hx1 : (excess E.s L : ℝ) ≤ ζ / (2 * D) * N :=
    hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0)
  have hx2 : (excess E.s L : ℝ) ≤ ρ / (24 * A) * N :=
    hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have hwS : ∀ r, ρ * (m * E.w) ≤ ((E.w * #(R.S r) : ℕ) : ℝ) := fun r => by
    push_cast
    have := mul_le_mul_of_nonneg_left (hS r) (Nat.cast_nonneg (α := ℝ) E.w)
    nlinarith
  constructor
  · -- the selector is short
    have h1 := sel_card (E := E) (R := R) (G := G) (σ := ⌈ρ * (m * E.w)⌉₊) fun r =>
      Nat.ceil_le.2 (hwS r)
    have h2 : (#(E.sel R G) : ℝ) * (ρ * (m * E.w)) ≤ 2 * (C * (A * (m * E.w))) := by
      have h3 : (#(E.sel R G) : ℝ) * ⌈ρ * (m * E.w)⌉₊ ≤ 2 * #G := by exact_mod_cast h1
      have h4 : (#(E.sel R G) : ℝ) * (ρ * (m * E.w)) ≤ #(E.sel R G) * ⌈ρ * (m * E.w)⌉₊ :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      have h5 : C * N ≤ C * (A * (m * E.w)) := mul_le_mul_of_nonneg_left hN hC.le
      linarith
    have h3 : (#(E.sel R G) : ℝ) ≤ 2 * C * A / ρ := by
      rw [le_div_iff₀ hρ]
      have : (#(E.sel R G) * ρ) * (m * E.w) ≤ (2 * C * A) * (m * E.w) := by nlinarith
      exact le_of_mul_le_mul_right this hmw
    exact_mod_cast h3.trans (Nat.le_ceil _)
  · -- and contains a satisfiable formula
    refine sel_good hE hL hLG ?_ fun r => ?_
    · have : (2 * D * excess E.s L : ℝ) ≤ z := by
        have h1 : (2 * D : ℝ) * excess E.s L ≤ 2 * D * (ζ / (2 * D) * N) :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
        have h2 : (2 * D : ℝ) * (ζ / (2 * D) * N) = ζ * N := by field_simp
        linarith
      exact_mod_cast this
    · have h1 : ρ / (24 * A) * N ≤ ρ / (24 * A) * (A * (m * E.w)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      have h2 : ρ / (24 * A) * (A * (m * E.w)) = ρ / 24 * (m * E.w) := by field_simp
      have h3 : (6 * (2 * excess E.s L + e) : ℝ) ≤ ρ * (m * E.w) := by nlinarith
      have h4 := h3.trans (hwS r)
      exact_mod_cast h4

/-- **Sparse graphs give selectors.** Let `enc` encode `k` formulas of type `Φ` and let `alg` return, for
every encoding, a graph with at most `C N` edges that contains a linear forest with excess at most
`δ N` whenever there is one without excess. With `δ` and `K` from `barrier_constants`, composing the two
gives a function that returns at most `K` of the formulas, including a satisfiable one if there is
any. -/
theorem selector_of_sparse {A ρ ζ : ℝ} {D : ℕ} (hA : 0 < A) (hD : 0 < D) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 < C → ∃ K : ℕ,
      ∀ (k m : ℕ) (R : RS k m) (Φ : Type) (sat : Φ → Prop) (enc : (Fin k → Φ) → Enc m)
        (alg : (E : Enc m) → Finset (Sym2 (Vx E.ι))),
        0 < m → (∀ r, ρ * m ≤ #(R.S r)) →
        (∀ φ, ∃ z e : ℕ, IsEnc (enc φ) R (fun r => sat (φ r)) D z e ∧ 0 < (enc φ).w ∧
          (Fintype.card (Vx (enc φ).ι) : ℝ) ≤ A * (m * (enc φ).w) ∧
          ζ * Fintype.card (Vx (enc φ).ι) ≤ z ∧ (e : ℝ) ≤ ρ / 12 * (m * (enc φ).w)) →
        (∀ φ, (#(alg (enc φ)) : ℝ) ≤ C * Fintype.card (Vx (enc φ).ι)) →
        (∀ φ, (∃ L, (enc φ).Forest R L ∧ excess (enc φ).s L = 0) →
          ∃ L, (enc φ).Forest R L ∧ L ⊆ alg (enc φ) ∧
            (excess (enc φ).s L : ℝ) ≤ δ * Fintype.card (Vx (enc φ).ι)) →
        ∀ φ, (∃ r, sat (φ r)) →
          #((enc φ).sel R (alg (enc φ))) ≤ K ∧ ∃ r ∈ (enc φ).sel R (alg (enc φ)), sat (φ r) := by
  obtain ⟨δ, hδ, h⟩ := barrier_constants hA hD hρ hζ
  refine ⟨δ, hδ, fun C hC => ?_⟩
  obtain ⟨K, hK⟩ := h C hC
  refine ⟨K, ?_⟩
  intro k m R Φ sat enc alg hm hS henc hsize halg φ ⟨r, hr⟩
  obtain ⟨z, e, hE, hw, hN, hz, he⟩ := henc φ
  obtain ⟨L, hL, hLG, hx⟩ := halg φ (combine_complete hE hr)
  exact hK k m R (enc φ) _ z e _ L hE hm hw hN hS hz he hL hLG hx (hsize φ)

end Barrier

end TourSuperclass

#print axioms TourSuperclass.Barrier.barrier_constants
#print axioms TourSuperclass.Barrier.selector_of_sparse
