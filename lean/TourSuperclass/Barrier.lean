import TourSuperclass.ForestTour

/-!
The interface lemma and the selector lemma of `open/edge_addition/BARRIER.md`.

A CNF formula is given by its occurrences of literals. `nxt` goes round the literals of a clause, and
`vnxt` round the blocks of a variable. A block has four vertices. An output of a variable is a block
whose middle edge is missing; its two middle vertices are the slots.
-/

open Finset

namespace TourSuperclass

namespace Barrier

set_option linter.unusedSectionVars false

/-- A positive literal, a negative literal, or an output. -/
inductive Kind
  | pos
  | neg
  | out
  deriving DecidableEq

/-- A CNF formula with outputs. -/
structure Sys (ι κ ν : Type*) where
  kind : ι → Kind
  cl : ι → κ
  var : ι → ν
  nxt : ι ≃ ι
  vnxt : ι ≃ ι
  nxt_out : ∀ i, kind i = .out → nxt i = i
  nxt_lit : ∀ i, kind i ≠ .out → kind (nxt i) ≠ .out
  nxt_cl : ∀ i, cl (nxt i) = cl i
  nxt_trans : ∀ i j, kind i ≠ .out → kind j ≠ .out → cl i = cl j → ∃ k : ℕ, (nxt^[k]) i = j
  vnxt_var : ∀ i, var (vnxt i) = var i
  vnxt_trans : ∀ i j, var i = var j → ∃ k : ℕ, (vnxt^[k]) i = j
  one_out : ∀ i j, kind i = .out → kind j = .out → var i = var j → i = j

/-- Block vertices, leaves, middle vertices. -/
abbrev Vx (ι : Type*) := (ι × Fin 4) ⊕ ((ι × Fin 4) ⊕ ι)

abbrev bv {ι : Type*} (i : ι) (a : Fin 4) : Vx ι := .inl (i, a)
abbrev lf {ι : Type*} (i : ι) (a : Fin 4) : Vx ι := .inr (.inl (i, a))
abbrev md {ι : Type*} (i : ι) : Vx ι := .inr (.inr i)

variable {ι κ ν : Type*} (s : Sys ι κ ν)

/-- Position of `p` in a block. -/
def pp : Kind → Fin 4
  | .pos => 0
  | .neg => 1
  | .out => 0

/-- Position of `q` in a block. -/
def qq : Kind → Fin 4
  | .pos => 1
  | .neg => 2
  | .out => 0

/-- The vertex has a leaf. -/
def tailed : Kind → Fin 4 → Bool
  | .pos, a => a = 2 ∨ a = 3
  | .neg, a => a = 0 ∨ a = 3
  | .out, _ => true

lemma tailed_qq {k : Kind} (h : k ≠ .out) : tailed k (qq k) = false := by
  cases k <;> simp [tailed, qq] at h ⊢

lemma pp_ne_qq {k : Kind} (h : k ≠ .out) : pp k ≠ qq k := by
  cases k <;> simp [pp, qq] at h ⊢

/-- Edges used whatever the assignment. -/
inductive Fx : Vx ι → Vx ι → Prop
  | leaf (i a) : tailed (s.kind i) a = true → Fx (bv i a) (lf i a)
  | mq (i) : s.kind i ≠ .out → Fx (bv i (qq (s.kind i))) (md i)
  | mp (i) : s.kind i ≠ .out → Fx (bv (s.nxt i) (pp (s.kind (s.nxt i)))) (md i)

/-- The edges of a variable used when it is false, and those used when it is true. -/
inductive Vr : Bool → ν → Vx ι → Vx ι → Prop
  | f1 (i) : Vr false (s.var i) (bv i 0) (bv i 1)
  | f2 (i) : Vr false (s.var i) (bv i 2) (bv i 3)
  | t1 (i) : s.kind i ≠ .out → Vr true (s.var i) (bv i 1) (bv i 2)
  | t2 (i) : Vr true (s.var i) (bv i 3) (bv (s.vnxt i) 0)

def FxS (x y : Vx ι) : Prop := Fx s x y ∨ Fx s y x

def VrS (t : Bool) (v : ν) (x y : Vx ι) : Prop := Vr s t v x y ∨ Vr s t v y x

/-- Edges of `J`. -/
def Adj (x y : Vx ι) : Prop := FxS s x y ∨ ∃ t v, VrS s t v x y

/-- The slots. -/
def Slot : Vx ι → Prop
  | .inl (i, a) => s.kind i = .out ∧ (a = 1 ∨ a = 2)
  | _ => False

/-- The degree every vertex should have. -/
def need : Vx ι → ℕ
  | .inl _ => 2
  | .inr (.inl (i, a)) => if tailed (s.kind i) a = true then 1 else 0
  | .inr (.inr i) => if s.kind i = .out then 0 else 2

/-- The edge to the leaf or the middle vertex. -/
def fx (i : ι) (a : Fin 4) : Vx ι :=
  if tailed (s.kind i) a = true then lf i a
  else if a = qq (s.kind i) then md i else md (s.nxt.symm i)

/-- The neighbour along the F-edge. -/
def fn (i : ι) (a : Fin 4) : Vx ι := bv i (![1, 0, 3, 2] a)

/-- The neighbour along the T-edge. -/
def tn (i : ι) (a : Fin 4) : Vx ι :=
  if a = 0 then bv (s.vnxt.symm i) 3 else if a = 1 then bv i 2 else if a = 2 then bv i 1
  else bv (s.vnxt i) 0

variable {s}

lemma symm_lit {i : ι} (h : s.kind i ≠ .out) : s.kind (s.nxt.symm i) ≠ .out := by
  intro h'
  have := s.nxt_out _ h'
  rw [Equiv.apply_symm_apply] at this
  exact h (this ▸ h')

lemma symm_cl (i : ι) : s.cl (s.nxt.symm i) = s.cl i := by
  have := s.nxt_cl (s.nxt.symm i)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma fxs_bv {i : ι} {a : Fin 4} {y : Vx ι} : FxS s (bv i a) y ↔ y = fx s i a := by
  constructor
  · rintro (h | h)
    · cases h with
      | leaf _ _ h => simp [fx, h]
      | mq _ h =>
        rw [fx, tailed_qq h]
        simp
      | mp j h =>
        have h' := s.nxt_lit j h
        have h1 : tailed (s.kind (s.nxt j)) (pp (s.kind (s.nxt j))) = false := by
          cases hk : s.kind (s.nxt j) <;> simp_all [tailed, pp]
        have h2 : pp (s.kind (s.nxt j)) ≠ qq (s.kind (s.nxt j)) := by
          cases hk : s.kind (s.nxt j) <;> simp_all [pp, qq]
        simp [fx, h1, h2]
    · cases h
  · rintro rfl
    left
    unfold fx
    split_ifs with h1 h2
    · exact Fx.leaf i a h1
    · subst h2
      refine Fx.mq i fun h => ?_
      rw [h] at h1; simp [tailed] at h1
    · have hk : s.kind i ≠ .out := fun h => by rw [h] at h1; simp [tailed] at h1
      have ha : a = pp (s.kind i) := by
        cases hk' : s.kind i <;> rw [hk'] at h1 h2 hk <;> fin_cases a <;> simp_all [tailed, pp, qq]
      have := Fx.mp (s := s) (s.nxt.symm i) (symm_lit hk)
      rw [Equiv.apply_symm_apply] at this
      rw [ha]; exact this

lemma fxs_lf {i : ι} {a : Fin 4} {y : Vx ι} :
    FxS s (lf i a) y ↔ y = bv i a ∧ tailed (s.kind i) a = true := by
  constructor
  · rintro (h | h)
    · cases h
    · cases h with
      | leaf _ _ h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact Or.inr (Fx.leaf i a h)

lemma fxs_md {i : ι} {y : Vx ι} : FxS s (md i) y ↔ s.kind i ≠ .out ∧
    (y = bv i (qq (s.kind i)) ∨ y = bv (s.nxt i) (pp (s.kind (s.nxt i)))) := by
  constructor
  · rintro (h | h)
    · cases h
    · cases h with
      | mq _ h => exact ⟨h, Or.inl rfl⟩
      | mp _ h => exact ⟨h, Or.inr rfl⟩
  · rintro ⟨h, rfl | rfl⟩
    · exact Or.inr (Fx.mq i h)
    · exact Or.inr (Fx.mp i h)

lemma vrs_false {i : ι} {a : Fin 4} {v : ν} {y : Vx ι} :
    VrS s false v (bv i a) y ↔ v = s.var i ∧ y = fn i a := by
  constructor
  · rintro (h | h) <;> cases h <;> simp [fn]
  · rintro ⟨rfl, rfl⟩
    fin_cases a
    · exact Or.inl (Vr.f1 i)
    · exact Or.inr (Vr.f1 i)
    · exact Or.inl (Vr.f2 i)
    · exact Or.inr (Vr.f2 i)

lemma vrs_true {i : ι} {a : Fin 4} {v : ν} {y : Vx ι} :
    VrS s true v (bv i a) y ↔ v = s.var i ∧ y = tn s i a ∧ ¬ Slot s (bv i a) := by
  constructor
  · rintro (h | h)
    · cases h with
      | t1 _ h => simp [tn, Slot, h]
      | t2 _ => simp [tn, Slot]
    · cases h with
      | t1 _ h => simp [tn, Slot, h]
      | t2 j => simp [tn, Slot, s.vnxt_var]
  · rintro ⟨rfl, rfl, h⟩
    fin_cases a
    · have := Vr.t2 (s := s) (s.vnxt.symm i)
      have hv := s.vnxt_var (s.vnxt.symm i)
      rw [Equiv.apply_symm_apply] at this hv
      rw [← hv] at this
      exact Or.inr this
    · exact Or.inl (Vr.t1 i fun hk => h ⟨hk, Or.inl rfl⟩)
    · exact Or.inr (Vr.t1 i fun hk => h ⟨hk, Or.inr rfl⟩)
    · exact Or.inl (Vr.t2 i)

lemma vrs_bv {t : Bool} {v : ν} {x y : Vx ι} (h : VrS s t v x y) :
    (∃ i a, x = bv i a) ∧ ∃ j b, y = bv j b := by
  rcases h with h | h <;> cases h <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

lemma fx_ne {i : ι} {a : Fin 4} {j : ι} {b : Fin 4} : fx s i a ≠ bv j b := by
  unfold fx; split_ifs <;> simp

lemma fn_ne_tn {i : ι} {a : Fin 4} : fn i a ≠ tn s i a := by
  fin_cases a <;> simp [fn, tn]

/-! ### Linear forests -/

variable [Fintype ι] [DecidableEq ι]

/-- Degree in an edge set. -/
def dg (L : Finset (Sym2 (Vx ι))) (x : Vx ι) : ℕ := #{y | s(x, y) ∈ L}

/-- Every nonempty set has a vertex with at most one neighbour in it: no cycles. -/
def Acyc (L : Finset (Sym2 (Vx ι))) : Prop :=
  ∀ T : Finset (Vx ι), T.Nonempty → ∃ x ∈ T, #{y ∈ T | s(x, y) ∈ L} ≤ 1

/-- Excess: how much the degrees fall short. -/
def excess (s : Sys ι κ ν) (L : Finset (Sym2 (Vx ι))) : ℕ := ∑ x, (need s x - dg L x)

lemma acyc_of_isAcyclic {L : Finset (Sym2 (Vx ι))}
    (h : (SimpleGraph.fromEdgeSet (L : Set (Sym2 (Vx ι)))).IsAcyclic) (hl : ∀ x ∈ L, ¬ x.IsDiag) :
    Acyc L := by
  have e : missing Lᶜ = SimpleGraph.fromEdgeSet (L : Set (Sym2 (Vx ι))) := by
    unfold missing
    congr 1
    ext x; simp
  have hF := fo_of_acyclic (H := Lᶜ) (by rw [e]; exact h)
  intro T hT
  obtain ⟨x, hx, h1⟩ := hF.low (subset_univ T) hT
  refine ⟨x, hx, le_trans (card_le_card fun y hy => ?_) h1⟩
  obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
  refine Winding.mem_nb.2 ⟨hy1, fun e => hl _ hy2 (Sym2.mk_isDiag_iff.2 e.symm), ?_⟩
  simpa using hy2

lemma isAcyclic_of_acyc {L : Finset (Sym2 (Vx ι))} (h : Acyc L) :
    (SimpleGraph.fromEdgeSet (L : Set (Sym2 (Vx ι)))).IsAcyclic := by
  classical
  intro u p hp
  obtain ⟨x, hx, h1⟩ := h p.support.toFinset ⟨u, by simp⟩
  rw [List.mem_toFinset] at hx
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hx
  have h3 : p.toSubgraph.neighborSet x ⊆
      (({y ∈ p.support.toFinset | s(x, y) ∈ L} : Finset (Vx ι)) : Set (Vx ι)) := by
    intro y hy
    have hy' : p.toSubgraph.Adj x y := hy
    have hadj := hy'.adj_sub
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    have hv : y ∈ p.support := by
      have := p.toSubgraph.edge_vert hy'.symm
      rwa [SimpleGraph.Walk.mem_verts_toSubgraph] at this
    simp only [coe_filter, Set.mem_ofPred_eq, List.mem_toFinset]
    exact ⟨hv, by simpa using hadj.1⟩
  have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
  rw [h2, Set.ncard_coe_finset] at h4
  omega

/-- A literal is true. -/
def Lit (s : Sys ι κ ν) (a : ν → Bool) (i : ι) : Prop :=
  (s.kind i = .pos ∧ a (s.var i) = true) ∨ (s.kind i = .neg ∧ a (s.var i) = false)

/-- The clause of the literal `i` is satisfied. -/
def ClauseSat (s : Sys ι κ ν) (a : ν → Bool) (i : ι) : Prop :=
  ∃ j, s.kind j ≠ .out ∧ s.cl j = s.cl i ∧ Lit s a j

/-! ### Soundness -/

section Sound

variable {L : Finset (Sym2 (Vx ι))} {X : Vx ι → Vx ι → Prop}

/-- All neighbours of a block vertex. -/
lemma nbr_bv (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    {i : ι} {a : Fin 4} {y : Vx ι} (h : s(bv i a, y) ∈ L) :
    y = fx s i a ∨ y = fn i a ∨ (y = tn s i a ∧ ¬ Slot s (bv i a)) ∨
      (X (bv i a) y ∧ Slot s (bv i a)) := by
  rcases hL _ _ h with (h | ⟨t, v, h⟩) | h
  · exact Or.inl (fxs_bv.1 h)
  · cases t
    · exact Or.inr (Or.inl (vrs_false.1 h).2)
    · exact Or.inr (Or.inr (Or.inl (vrs_true.1 h).2))
  · exact Or.inr (Or.inr (Or.inr ⟨h, hX _ _ h⟩))

lemma full_lf (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    {i : ι} {a : Fin 4} (ht : tailed (s.kind i) a = true) (hd : need s (lf i a) ≤ dg L (lf i a)) :
    s(bv i a, lf i a) ∈ L := by
  have h1 : 0 < dg L (lf i a) := by
    simp only [need, ht, ite_true] at hd; omega
  obtain ⟨y, hy⟩ := card_pos.1 h1
  have hy' := (mem_filter.1 hy).2
  rcases hL _ _ hy' with (h | ⟨t, v, h⟩) | h
  · obtain ⟨rfl, _⟩ := fxs_lf.1 h
    rwa [Sym2.eq_swap]
  · obtain ⟨⟨_, _, h⟩, _⟩ := vrs_bv h
    simp at h
  · exact (hX _ _ h).elim

lemma full_md (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    {i : ι} (hk : s.kind i ≠ .out) (hd : need s (md i) ≤ dg L (md i)) :
    s(bv i (qq (s.kind i)), md i) ∈ L ∧ s(bv (s.nxt i) (pp (s.kind (s.nxt i))), md i) ∈ L := by
  have h1 : 2 ≤ dg L (md i) := by simpa only [need, hk, ite_false] using hd
  have hsub : ({y | s(md i, y) ∈ L} : Finset (Vx ι)) ⊆
      {bv i (qq (s.kind i)), bv (s.nxt i) (pp (s.kind (s.nxt i)))} := by
    intro y hy
    rcases hL _ _ (mem_filter.1 hy).2 with (h | ⟨t, v, h⟩) | h
    · simpa using (fxs_md.1 h).2
    · obtain ⟨⟨_, _, h⟩, _⟩ := vrs_bv h
      simp at h
    · exact (hX _ _ h).elim
  have heq := eq_of_subset_of_card_le hsub (card_le_two.trans h1)
  constructor
  · have : bv i (qq (s.kind i)) ∈ ({y | s(md i, y) ∈ L} : Finset (Vx ι)) := by rw [heq]; simp
    rw [Sym2.eq_swap]; exact (mem_filter.1 this).2
  · have : bv (s.nxt i) (pp (s.kind (s.nxt i))) ∈ ({y | s(md i, y) ∈ L} : Finset (Vx ι)) := by
      rw [heq]; simp
    rw [Sym2.eq_swap]; exact (mem_filter.1 this).2

/-- No excess near the variable of `i`. -/
def Clean (s : Sys ι κ ν) (L : Finset (Sym2 (Vx ι))) (v : ν) : Prop :=
  ∀ i, s.var i = v → (∀ a, need s (bv i a) ≤ dg L (bv i a)) ∧ (∀ a, need s (lf i a) ≤ dg L (lf i a)) ∧
    need s (md i) ≤ dg L (md i) ∧ need s (md (s.nxt.symm i)) ≤ dg L (md (s.nxt.symm i))

lemma clean_fx (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    {i : ι} (hc : Clean s L (s.var i)) (a : Fin 4) : s(bv i a, fx s i a) ∈ L := by
  obtain ⟨_, h2, h3, h4⟩ := hc i rfl
  unfold fx
  split_ifs with h5 h6
  · exact full_lf hL hX h5 (h2 a)
  · have hk : s.kind i ≠ .out := fun h => by rw [h] at h5; simp [tailed] at h5
    rw [h6]; exact (full_md hL hX hk h3).1
  · have hk : s.kind i ≠ .out := fun h => by rw [h] at h5; simp [tailed] at h5
    have ha : a = pp (s.kind i) := by
      cases hk' : s.kind i <;> rw [hk'] at h5 h6 hk <;> fin_cases a <;> simp_all [tailed, pp, qq]
    have := (full_md hL hX (symm_lit hk) h4).2
    rw [Equiv.apply_symm_apply] at this
    rw [ha]; exact this

/-- At a clean vertex that is not a slot, exactly one of the two variable edges is used. -/
lemma clean_one (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    (hd : ∀ x, dg L x ≤ need s x) {i : ι} (hc : Clean s L (s.var i)) {a : Fin 4}
    (hs : ¬ Slot s (bv i a)) : s(bv i a, fn i a) ∈ L ↔ ¬ s(bv i a, tn s i a) ∈ L := by
  have h1 := clean_fx hL hX hc a
  have h2 : dg L (bv i a) = 2 := le_antisymm (hd (bv i a)) ((hc i rfl).1 a)
  have n1 : fx s i a ≠ fn i a := fx_ne
  have n2 : fx s i a ≠ tn s i a := by
    intro h
    unfold tn at h
    split_ifs at h <;> exact fx_ne h
  constructor
  · intro hf ht
    have : ({fx s i a, fn i a, tn s i a} : Finset (Vx ι)) ⊆ ({y | s(bv i a, y) ∈ L} : Finset (Vx ι)) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_filter.2 ⟨mem_univ _, h1⟩
      · exact mem_filter.2 ⟨mem_univ _, hf⟩
      · exact mem_filter.2 ⟨mem_univ _, ht⟩
    have h3 := card_le_card this
    rw [card_insert_of_notMem (by simp [n1, n2]), card_pair fn_ne_tn] at h3
    unfold dg at h2; omega
  · intro ht
    by_contra hf
    have : ({y | s(bv i a, y) ∈ L} : Finset (Vx ι)) ⊆ {fx s i a} := by
      intro y hy
      have hy' := (mem_filter.1 hy).2
      rcases nbr_bv hL hX hy' with rfl | rfl | ⟨rfl, _⟩ | ⟨_, h⟩
      · simp
      · exact absurd hy' hf
      · exact absurd hy' ht
      · exact absurd h hs
    have h3 := card_le_card this
    rw [card_singleton] at h3
    unfold dg at h2; omega

/-- The F-edges of a block are used together, and with the next block. -/
lemma clean_step (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    (hd : ∀ x, dg L x ≤ need s x) {i : ι} (hc : Clean s L (s.var i)) :
    (s(bv i 2, bv i 3) ∈ L ↔ s(bv (s.vnxt i) 0, bv (s.vnxt i) 1) ∈ L) ∧
      (s.kind i ≠ .out → (s(bv i 0, bv i 1) ∈ L ↔ s(bv i 2, bv i 3) ∈ L)) := by
  constructor
  · have h1 := clean_one hL hX hd hc (a := 3) (by simp [Slot])
    have h2 := clean_one hL hX hd (i := s.vnxt i) (by rw [s.vnxt_var]; exact hc) (a := 0) (by simp [Slot])
    simp only [fn, tn] at h1 h2
    simp at h1 h2
    have e1 : s(bv i 3, bv i 2) = s(bv i 2, bv i 3) := Sym2.eq_swap
    have e2 : s(bv (s.vnxt i) 0, bv i 3) = s(bv i 3, bv (s.vnxt i) 0) := Sym2.eq_swap
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
  · intro hk
    have h1 := clean_one hL hX hd hc (a := 1) (by simp [Slot, hk])
    have h2 := clean_one hL hX hd hc (a := 2) (by simp [Slot, hk])
    simp only [fn, tn] at h1 h2
    simp at h1 h2
    have e1 : s(bv i 1, bv i 0) = s(bv i 0, bv i 1) := Sym2.eq_swap
    have e2 : s(bv i 2, bv i 1) = s(bv i 1, bv i 2) := Sym2.eq_swap
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]

/-- All F-edges of a clean variable are used, or none. -/
lemma clean_const (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    (hd : ∀ x, dg L x ≤ need s x) {i : ι} (hc : Clean s L (s.var i)) :
    ∃ t : Bool, ∀ j, s.var j = s.var i →
      (s(bv j 0, bv j 1) ∈ L ↔ t = false) ∧ (s(bv j 2, bv j 3) ∈ L ↔ t = false) := by
  classical
  -- start at the output, if there is one
  obtain ⟨o, ho, hout⟩ : ∃ o, s.var o = s.var i ∧ ∀ j, s.var j = s.var i → j ≠ o → s.kind j ≠ .out := by
    by_cases h : ∃ o, s.var o = s.var i ∧ s.kind o = .out
    · obtain ⟨o, h1, h2⟩ := h
      exact ⟨o, h1, fun j hj hjo hk => hjo (s.one_out j o hk h2 (hj.trans h1.symm))⟩
    · exact ⟨i, rfl, fun j hj _ hk => h ⟨j, hj, hk⟩⟩
  refine ⟨decide (¬ s(bv o 2, bv o 3) ∈ L), ?_⟩
  have hvar : ∀ k : ℕ, s.var ((s.vnxt^[k]) o) = s.var i := by
    intro k
    induction k with
    | zero => exact ho
    | succ k ih => rw [Function.iterate_succ_apply', s.vnxt_var, ih]
  have hit : ∀ k : ℕ, s(bv ((s.vnxt^[k + 1]) o) 0, bv ((s.vnxt^[k + 1]) o) 1) ∈ L ↔
      s(bv o 2, bv o 3) ∈ L := by
    intro k
    induction k with
    | zero => exact (clean_step hL hX hd (i := o) (by rw [ho]; exact hc)).1.symm
    | succ k ih =>
      rw [Function.iterate_succ_apply' _ (k + 1)]
      set j := (s.vnxt^[k + 1]) o with hj
      have hcj : Clean s L (s.var j) := by rw [hj, hvar]; exact hc
      have h := clean_step hL hX hd hcj
      by_cases hjo : j = o
      · rw [← h.1, hjo]
      · rw [← h.1, ← h.2 (hout j (hvar _) hjo), ih]
  have h0 : s(bv o 0, bv o 1) ∈ L ↔ s(bv o 2, bv o 3) ∈ L := by
    obtain ⟨k, hk⟩ := s.vnxt_trans (s.vnxt o) o (s.vnxt_var o)
    have := hit k
    rwa [Function.iterate_succ_apply, hk] at this
  intro j hj
  obtain ⟨k, rfl⟩ := s.vnxt_trans o j (ho.trans hj.symm)
  have key : s(bv ((s.vnxt^[k]) o) 0, bv ((s.vnxt^[k]) o) 1) ∈ L ↔ s(bv o 2, bv o 3) ∈ L := by
    cases k with
    | zero => exact h0
    | succ k => exact hit k
  have key2 : s(bv ((s.vnxt^[k]) o) 2, bv ((s.vnxt^[k]) o) 3) ∈ L ↔ s(bv o 2, bv o 3) ∈ L := by
    rw [(clean_step hL hX hd (i := (s.vnxt^[k]) o) (by rw [hvar]; exact hc)).1,
      ← Function.iterate_succ_apply' s.vnxt k o]
    exact hit k
  simp only [decide_not, Bool.not_eq_false', decide_eq_true_eq]
  exact ⟨key, key2⟩

/-- **Soundness.** -/
theorem interface_sound [Fintype ν] [DecidableEq ν] [DecidableEq κ]
    (hL : ∀ x y, s(x, y) ∈ L → Adj s x y ∨ X x y) (hX : ∀ x y, X x y → Slot s x)
    (hX2 : ∀ x y, X x y → Slot s y) (hd : ∀ x, dg L x ≤ need s x) (hA : Acyc L) {D : ℕ} (hD : ∀ v, #{i | s.var i = v} ≤ D) :
    ∃ (a : ν → Bool) (B : Finset ν), #B ≤ 2 * excess s L ∧
      (∃ C : Finset κ, #C ≤ 2 * D * excess s L ∧
        ∀ i, s.kind i ≠ .out → s.cl i ∉ C → ClauseSat s a i) ∧
      ∀ i, s.kind i = .out → s.var i ∉ B → ∀ p : Fin 4, (p = 1 ∨ p = 2) →
        (a (s.var i) = false → ∀ y, s(bv i p, y) ∈ L → ¬ X (bv i p) y) ∧
        (a (s.var i) = true → ∃ y, ∀ z, (s(bv i p, z) ∈ L ∧ X (bv i p) z) ↔ z = y) := by
  classical
  let Bad : Finset (Vx ι) := {x | dg L x < need s x}
  have hBad : #Bad ≤ excess s L := by
    unfold excess
    rw [card_eq_sum_ones]
    refine (sum_le_sum (g := fun x => need s x - dg L x) fun x hx => ?_).trans
      (sum_le_sum_of_subset (subset_univ _))
    have := (mem_filter.1 hx).2
    omega
  let f1 : Vx ι → ν := fun x => match x with
    | .inl (i, _) => s.var i
    | .inr (.inl (i, _)) => s.var i
    | .inr (.inr i) => s.var i
  let f2 : Vx ι → ν := fun x => match x with
    | .inl (i, _) => s.var i
    | .inr (.inl (i, _)) => s.var i
    | .inr (.inr i) => s.var (s.nxt i)
  let B : Finset ν := Bad.image f1 ∪ Bad.image f2
  have hBc : #B ≤ 2 * excess s L := by
    have h1 := card_union_le (Bad.image f1) (Bad.image f2)
    have h2 := card_image_le (s := Bad) (f := f1)
    have h3 := card_image_le (s := Bad) (f := f2)
    show #(Bad.image f1 ∪ Bad.image f2) ≤ _
    omega
  have hclean : ∀ v, v ∉ B → Clean s L v := by
    intro v hv i hi
    have key : ∀ x, (f1 x = v ∨ f2 x = v) → need s x ≤ dg L x := by
      intro x hx
      by_contra hlt
      have hxB : x ∈ Bad := mem_filter.2 ⟨mem_univ _, not_le.1 hlt⟩
      rcases hx with h | h
      · exact hv (mem_union_left _ (mem_image.2 ⟨x, hxB, h⟩))
      · exact hv (mem_union_right _ (mem_image.2 ⟨x, hxB, h⟩))
    refine ⟨fun a => key _ (Or.inl hi), fun a => key _ (Or.inl hi), key _ (Or.inl hi), key _ (Or.inr ?_)⟩
    show s.var (s.nxt (s.nxt.symm i)) = v
    rw [Equiv.apply_symm_apply]; exact hi
  -- the assignment
  have hval : ∀ v, ∃ t : Bool, v ∉ B → ∀ j, s.var j = v →
      (s(bv j 0, bv j 1) ∈ L ↔ t = false) ∧ (s(bv j 2, bv j 3) ∈ L ↔ t = false) := by
    intro v
    by_cases hv : v ∈ B
    · exact ⟨true, fun h => absurd hv h⟩
    by_cases hi : ∃ i, s.var i = v
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨t, ht⟩ := clean_const hL hX hd (hclean _ hv)
      exact ⟨t, fun _ j hj => ht j hj⟩
    · exact ⟨true, fun _ j hj => absurd ⟨j, hj⟩ hi⟩
  choose a ha using hval
  refine ⟨a, B, hBc, ⟨({i | s.var i ∈ B} : Finset ι).image s.cl, ?_, fun i hk hi => ?_⟩, ?_⟩
  · refine card_image_le.trans ?_
    have h1 : #({i | s.var i ∈ B} : Finset ι) = ∑ v ∈ B, #{i | s.var i = v} := by
      rw [card_eq_sum_card_fiberwise (f := s.var) (s := ({i | s.var i ∈ B} : Finset ι)) (t := B)
        (fun i hi => by simpa using hi)]
      refine sum_congr rfl fun v hv => ?_
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h ▸ hv, h⟩
    rw [h1]
    refine (sum_le_sum fun v _ => hD v).trans ?_
    rw [sum_const, smul_eq_mul]
    calc #B * D ≤ 2 * excess s L * D := Nat.mul_le_mul_right D hBc
      _ = 2 * D * excess s L := by ring
  · -- a clause that is not satisfied closes up
    by_contra hno
    have hB : ∀ j, s.cl j = s.cl i → s.var j ∉ B := fun j hj hjB =>
      hi (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hjB⟩, hj⟩)
    have hfalse : ∀ j, s.kind j ≠ .out → s.cl j = s.cl i → ¬ Lit s a j := fun j h1 h2 h3 =>
      hno ⟨j, h1, h2, h3⟩
    -- the edge `p q` is used
    have hpq : ∀ j, s.kind j ≠ .out → s.cl j = s.cl i →
        s(bv j (pp (s.kind j)), bv j (qq (s.kind j))) ∈ L := by
      intro j h1 h2
      have hf := hfalse j h1 h2
      have hvj := ha _ (hB j h2) j rfl
      have hcl := hclean _ (hB j h2)
      cases hk' : s.kind j with
      | pos =>
        have : a (s.var j) = false := by
          by_contra h
          exact hf (Or.inl ⟨hk', by simpa using h⟩)
        exact hvj.1.2 this
      | neg =>
        have : a (s.var j) = true := by
          by_contra h
          exact hf (Or.inr ⟨hk', by simpa using h⟩)
        have h3 : ¬ s(bv j 0, bv j 1) ∈ L := fun h => by
          have h' := hvj.1.1 h
          rw [this] at h'; cases h'
        have h4 := clean_one hL hX hd hcl (a := 1) (by simp [Slot, hk'])
        simp only [fn, tn] at h4
        simp at h4
        have e1 : s(bv j 1, bv j 0) = s(bv j 0, bv j 1) := Sym2.eq_swap
        rw [e1] at h4
        by_contra h5
        exact h3 (h4.2 h5)
      | out => exact absurd hk' h1
    let T : Finset (Vx ι) := {x | match x with
      | .inl (j, p) => s.kind j ≠ .out ∧ s.cl j = s.cl i ∧ (p = pp (s.kind j) ∨ p = qq (s.kind j))
      | .inr (.inl _) => False
      | .inr (.inr j) => s.kind j ≠ .out ∧ s.cl j = s.cl i}
    have hTb : ∀ j p, bv j p ∈ T ↔ (s.kind j ≠ .out ∧ s.cl j = s.cl i ∧
        (p = pp (s.kind j) ∨ p = qq (s.kind j))) := fun j p => by simp [T]
    have hTm : ∀ j, md j ∈ T ↔ (s.kind j ≠ .out ∧ s.cl j = s.cl i) := fun j => by simp [T]
    have hTl : ∀ j p, lf j p ∉ T := fun j p => by simp [T]
    obtain ⟨x, hx, h1⟩ := hA T ⟨md i, (hTm i).2 ⟨hk, rfl⟩⟩
    have two : ∀ y z, y ≠ z → y ∈ T → z ∈ T → s(x, y) ∈ L → s(x, z) ∈ L → False := by
      intro y z hyz hy hz h2 h3
      have : ({y, z} : Finset (Vx ι)) ⊆ {w ∈ T | s(x, w) ∈ L} := fun w hw => by
        rcases mem_insert.1 hw with rfl | hw
        · exact mem_filter.2 ⟨hy, h2⟩
        · rw [mem_singleton.1 hw]; exact mem_filter.2 ⟨hz, h3⟩
      have := card_le_card this
      rw [card_pair hyz] at this
      omega
    have hpqne : ∀ k : Kind, k ≠ .out → pp k ≠ qq k := by
      intro k hk; cases k <;> simp [pp, qq] at hk ⊢
    have hmid : ∀ j, s.kind j ≠ .out → s.cl j = s.cl i →
        s(bv j (qq (s.kind j)), md j) ∈ L ∧ s(bv (s.nxt j) (pp (s.kind (s.nxt j))), md j) ∈ L :=
      fun j h1 h2 => full_md hL hX h1 ((hclean _ (hB j h2)) j rfl).2.2.1
    rcases x with ⟨j, p⟩ | ⟨j, p⟩ | j
    · obtain ⟨g1, g2, g3⟩ := (hTb j p).1 hx
      rcases g3 with rfl | rfl
      · -- at `p`
        refine two (bv j (qq (s.kind j))) (md (s.nxt.symm j)) (by simp)
          ((hTb _ _).2 ⟨g1, g2, Or.inr rfl⟩) ((hTm _).2 ⟨symm_lit g1, (symm_cl j).trans g2⟩)
          (hpq j g1 g2) ?_
        have := (hmid _ (symm_lit g1) ((symm_cl j).trans g2)).2
        rwa [Equiv.apply_symm_apply] at this
      · refine two (bv j (pp (s.kind j))) (md j) (by simp) ((hTb _ _).2 ⟨g1, g2, Or.inl rfl⟩)
          ((hTm _).2 ⟨g1, g2⟩) ?_ (hmid j g1 g2).1
        have := hpq j g1 g2
        rwa [Sym2.eq_swap] at this
    · exact hTl j p hx
    · obtain ⟨g1, g2⟩ := (hTm j).1 hx
      have h3 := hmid j g1 g2
      refine two (bv j (qq (s.kind j))) (bv (s.nxt j) (pp (s.kind (s.nxt j)))) ?_
        ((hTb _ _).2 ⟨g1, g2, Or.inr rfl⟩)
        ((hTb _ _).2 ⟨s.nxt_lit j g1, (s.nxt_cl j).trans g2, Or.inl rfl⟩) ?_ ?_
      · intro h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        have h4 := h.2
        rw [← h.1] at h4
        exact hpqne _ g1 h4.symm
      · rw [Sym2.eq_swap]; exact h3.1
      · rw [Sym2.eq_swap]; exact h3.2
  · -- outputs
    intro i hk hiB p hp
    have hcl := hclean _ hiB
    have hvi := ha _ hiB i rfl
    have hfxL := clean_fx hL hX hcl p
    have hdeg : dg L (bv i p) = 2 := le_antisymm (hd (bv i p)) ((hcl i rfl).1 p)
    have hslot : Slot s (bv i p) := ⟨hk, hp⟩
    have hfn : s(bv i p, fn i p) ∈ L ↔ a (s.var i) = false := by
      rcases hp with rfl | rfl
      · have e : s(bv i 1, fn i 1) = s(bv i 0, bv i 1) := by
          simp [fn, Sym2.eq_swap]
        rw [e]; exact hvi.1
      · have e : s(bv i 2, fn i 2) = s(bv i 2, bv i 3) := by simp [fn]
        rw [e]; exact hvi.2
    have hN : ∀ y, s(bv i p, y) ∈ L → y = fx s i p ∨ y = fn i p ∨ X (bv i p) y := by
      intro y hy
      rcases nbr_bv hL hX hy with h | h | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hslot h
      · exact Or.inr (Or.inr h)
    have hne : fx s i p ≠ fn i p := fx_ne
    have hfxS : ¬ Slot s (fx s i p) := by
      unfold fx; split_ifs <;> exact fun h => h
    have hfnS : ¬ Slot s (fn i p) := by
      rcases hp with rfl | rfl
      · rintro ⟨_, h⟩; revert h; decide
      · rintro ⟨_, h⟩; revert h; decide
    have hfxm : fx s i p ∈ ({y | s(bv i p, y) ∈ L} : Finset (Vx ι)) :=
      mem_filter.2 ⟨mem_univ _, hfxL⟩
    constructor
    · intro hav y hy hyX
      have hf := hfn.2 hav
      have : ({fx s i p, fn i p, y} : Finset (Vx ι)) ⊆ ({y | s(bv i p, y) ∈ L} : Finset (Vx ι)) := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hfxm
        · exact mem_filter.2 ⟨mem_univ _, hf⟩
        · exact mem_filter.2 ⟨mem_univ _, hy⟩
      have h3 := card_le_card this
      have y1 : fx s i p ≠ y := fun h => hfxS (h ▸ hX2 _ _ hyX)
      have y2 : fn i p ≠ y := fun h => hfnS (h ▸ hX2 _ _ hyX)
      rw [card_insert_of_notMem (by simp [hne, y1]), card_pair y2] at h3
      unfold dg at hdeg
      omega
    · intro hav
      have hf : ¬ s(bv i p, fn i p) ∈ L := fun h => by
        have := hfn.1 h
        rw [hav] at this; cases this
      have hcard : #(({y | s(bv i p, y) ∈ L} : Finset (Vx ι)).erase (fx s i p)) = 1 := by
        rw [card_erase_of_mem hfxm]
        unfold dg at hdeg; omega
      obtain ⟨y, hy⟩ := card_eq_one.1 hcard
      refine ⟨y, fun z => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
      · have : z ∈ ({y | s(bv i p, y) ∈ L} : Finset (Vx ι)).erase (fx s i p) :=
          mem_erase.2 ⟨fun h => hfxS (h ▸ hX2 _ _ h2), mem_filter.2 ⟨mem_univ _, h1⟩⟩
        rw [hy] at this
        exact mem_singleton.1 this
      · rintro rfl
        have : z ∈ ({y | s(bv i p, y) ∈ L} : Finset (Vx ι)).erase (fx s i p) := by rw [hy]; simp
        obtain ⟨h1, h2⟩ := mem_erase.1 this
        have h3 := (mem_filter.1 h2).2
        rcases hN z h3 with h | h | h
        · exact absurd h h1
        · exact absurd (h ▸ h3) hf
        · exact ⟨h3, h⟩

end Sound

/-! ### Completeness -/

set_option maxHeartbeats 1600000 in
/-- **Completeness.** If `a` satisfies the formula and `Mx` matches the slots of the true outputs
perfectly, the edges of `a` together with `Mx` are a linear forest without excess. -/
theorem interface_complete (a : ν → Bool) (hsat : ∀ i, s.kind i ≠ .out → ClauseSat s a i)
    (Mx : Vx ι → Vx ι → Prop) (hsym : ∀ x y, Mx x y → Mx y x)
    (hslot : ∀ x y, Mx x y → Slot s x)
    (hM1 : ∀ i p, Slot s (bv i p) → a (s.var i) = true → ∃ y, ∀ z, Mx (bv i p) z ↔ z = y)
    (hM2 : ∀ i p y, a (s.var i) = false → ¬ Mx (bv i p) y) :
    ∃ L : Finset (Sym2 (Vx ι)),
      (∀ x y, s(x, y) ∈ L ↔ FxS s x y ∨ (∃ v, VrS s (a v) v x y) ∨ Mx x y) ∧
      (∀ x, dg L x = need s x) ∧ Acyc L := by
  classical
  let R : Vx ι → Vx ι → Prop := fun x y => FxS s x y ∨ (∃ v, VrS s (a v) v x y) ∨ Mx x y
  have hRs : ∀ x y, R x y ↔ R y x := by
    have : ∀ x y, R x y → R y x := by
      rintro x y (h | ⟨v, h⟩ | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨v, h.symm⟩)
      · exact Or.inr (Or.inr (hsym _ _ h))
    exact fun x y => ⟨this x y, this y x⟩
  let L := edgesOf R hRs
  have hLm : ∀ x y, s(x, y) ∈ L ↔ R x y := fun x y => mem_edgesOf x y
  -- the second neighbour of a block vertex
  have hbv : ∀ i p, ∃ y, (∀ z, s(bv i p, z) ∈ L ↔ z = fx s i p ∨ z = y) ∧ ∃ j b, y = bv j b := by
    intro i p
    cases hav : a (s.var i) with
    | false =>
      refine ⟨fn i p, fun z => ?_, i, _, rfl⟩
      rw [hLm]
      constructor
      · rintro (h | ⟨v, h⟩ | h)
        · exact Or.inl (fxs_bv.1 h)
        · cases hv : a v with
          | false => rw [hv] at h; exact Or.inr (vrs_false.1 h).2
          | true =>
            rw [hv] at h
            have := (vrs_true.1 h).1
            rw [this, hav] at hv; cases hv
        · exact absurd h (hM2 i p z hav)
      · rintro (rfl | rfl)
        · exact Or.inl (fxs_bv.2 rfl)
        · exact Or.inr (Or.inl ⟨s.var i, by rw [hav]; exact vrs_false.2 ⟨rfl, rfl⟩⟩)
    | true =>
      by_cases hs : Slot s (bv i p)
      · obtain ⟨y, hy⟩ := hM1 i p hs hav
        refine ⟨y, fun z => ?_, ?_⟩
        · rw [hLm]
          constructor
          · rintro (h | ⟨v, h⟩ | h)
            · exact Or.inl (fxs_bv.1 h)
            · exfalso
              cases hv : a v with
              | false =>
                rw [hv] at h
                have := (vrs_false.1 h).1
                rw [this, hav] at hv; cases hv
              | true => rw [hv] at h; exact (vrs_true.1 h).2.2 hs
            · exact Or.inr ((hy z).1 h)
          · rintro (rfl | rfl)
            · exact Or.inl (fxs_bv.2 rfl)
            · exact Or.inr (Or.inr ((hy z).2 rfl))
        · have := hslot _ _ (hsym _ _ ((hy y).2 rfl))
          rcases y with ⟨j, b⟩ | y
          · exact ⟨j, b, rfl⟩
          · exact this.elim
      · refine ⟨tn s i p, fun z => ?_, ?_⟩
        · rw [hLm]
          constructor
          · rintro (h | ⟨v, h⟩ | h)
            · exact Or.inl (fxs_bv.1 h)
            · cases hv : a v with
              | false =>
                rw [hv] at h
                have := (vrs_false.1 h).1
                rw [this, hav] at hv; cases hv
              | true => rw [hv] at h; exact Or.inr (vrs_true.1 h).2.1
            · exact absurd (hslot _ _ h) hs
          · rintro (rfl | rfl)
            · exact Or.inl (fxs_bv.2 rfl)
            · exact Or.inr (Or.inl ⟨s.var i, by rw [hav]; exact vrs_true.2 ⟨rfl, rfl, hs⟩⟩)
        · unfold tn; split_ifs <;> exact ⟨_, _, rfl⟩
  have hlf : ∀ i p z, s(lf i p, z) ∈ L ↔ z = bv i p ∧ tailed (s.kind i) p = true := by
    intro i p z
    rw [hLm]
    constructor
    · rintro (h | ⟨v, h⟩ | h)
      · exact fxs_lf.1 h
      · obtain ⟨⟨_, _, h⟩, _⟩ := vrs_bv h
        simp at h
      · exact (hslot _ _ h).elim
    · exact fun h => Or.inl (fxs_lf.2 h)
  have hmd : ∀ i z, s(md i, z) ∈ L ↔ s.kind i ≠ .out ∧
      (z = bv i (qq (s.kind i)) ∨ z = bv (s.nxt i) (pp (s.kind (s.nxt i)))) := by
    intro i z
    rw [hLm]
    constructor
    · rintro (h | ⟨v, h⟩ | h)
      · exact fxs_md.1 h
      · obtain ⟨⟨_, _, h⟩, _⟩ := vrs_bv h
        simp at h
      · exact (hslot _ _ h).elim
    · exact fun h => Or.inl (fxs_md.2 h)
  refine ⟨L, hLm, fun x => ?_, fun T hT => ?_⟩
  · unfold dg
    rcases x with ⟨i, p⟩ | ⟨i, p⟩ | i
    · obtain ⟨y, hy, j, b, rfl⟩ := hbv i p
      have : ({z | s(bv i p, z) ∈ L} : Finset (Vx ι)) = {fx s i p, bv j b} := by
        ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hy z
      rw [this, card_pair fx_ne]
      rfl
    · by_cases ht : tailed (s.kind i) p = true
      · have : ({z | s(lf i p, z) ∈ L} : Finset (Vx ι)) = {bv i p} := by
          ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton, hlf, ht, and_true]
        rw [this, card_singleton]
        simp [need, ht]
      · have : ({z | s(lf i p, z) ∈ L} : Finset (Vx ι)) = ∅ := by
          ext z; simp only [mem_filter, mem_univ, true_and, hlf, notMem_empty, iff_false]
          exact fun h => ht h.2
        rw [this, card_empty]
        simp [need, ht]
    · by_cases hk : s.kind i = .out
      · have : ({z | s(md i, z) ∈ L} : Finset (Vx ι)) = ∅ := by
          ext z; simp [hmd, hk]
        rw [this, card_empty]
        simp [need, hk]
      · have : ({z | s(md i, z) ∈ L} : Finset (Vx ι)) =
            {bv i (qq (s.kind i)), bv (s.nxt i) (pp (s.kind (s.nxt i)))} := by
          ext z; simp [hmd, hk]
        rw [this, card_pair]
        · simp [need, hk]
        · intro h
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h
          have h4 := h.2
          rw [← h.1] at h4
          exact pp_ne_qq hk h4.symm
  · -- no cycles
    by_contra hno
    push Not at hno
    have two : ∀ x ∈ T, ∀ y, (∀ z, s(x, z) ∈ L → z = y) → False := by
      intro x hx y hy
      have h1 := hno x hx
      have : ({z ∈ T | s(x, z) ∈ L} : Finset (Vx ι)) ⊆ {y} := fun z hz =>
        mem_singleton.2 (hy z (mem_filter.1 hz).2)
      have := card_le_card this
      rw [card_singleton] at this
      omega
    have both : ∀ x ∈ T, ∀ y z, (∀ w, s(x, w) ∈ L → w = y ∨ w = z) → y ∈ T ∧ z ∈ T := by
      intro x hx y z h
      have h1 := hno x hx
      have hsub : ({w ∈ T | s(x, w) ∈ L} : Finset (Vx ι)) ⊆ {y, z} := fun w hw => by
        simpa using h w (mem_filter.1 hw).2
      have heq := eq_of_subset_of_card_le hsub (card_le_two.trans h1)
      constructor
      · have : y ∈ ({w ∈ T | s(x, w) ∈ L} : Finset (Vx ι)) := by rw [heq]; simp
        exact (mem_filter.1 this).1
      · have : z ∈ ({w ∈ T | s(x, w) ∈ L} : Finset (Vx ι)) := by rw [heq]; simp
        exact (mem_filter.1 this).1
    have noLf : ∀ i p, lf i p ∉ T := fun i p h => two _ h (bv i p) fun z hz => ((hlf i p z).1 hz).1
    have noTail : ∀ i p, tailed (s.kind i) p = true → bv i p ∉ T := by
      intro i p ht h
      obtain ⟨y, hy, _⟩ := hbv i p
      have := (both _ h (fx s i p) y fun w hw => (hy w).1 hw).1
      rw [fx, ite_eq_left ht] at this
      exact noLf _ _ this
    have noOut : ∀ i, s.kind i = .out → md i ∉ T := by
      intro i hk h
      have h1 := hno _ h
      have : ({z ∈ T | s(md i, z) ∈ L} : Finset (Vx ι)) = ∅ := by
        ext z; simp [hmd, hk]
      rw [this, card_empty] at h1
      omega
    -- from `q` to the next `q`, with a false literal
    have step : ∀ i, s.kind i ≠ .out → bv i (qq (s.kind i)) ∈ T →
        ¬ Lit s a i ∧ bv (s.nxt i) (qq (s.kind (s.nxt i))) ∈ T := by
      intro i hk h
      -- from `p` or `q` the variable edge must lead to the partner
      have inner : ∀ j, s.kind j ≠ .out → (bv j (pp (s.kind j)) ∈ T ∨ bv j (qq (s.kind j)) ∈ T) →
          ¬ Lit s a j ∧ bv j (pp (s.kind j)) ∈ T ∧ bv j (qq (s.kind j)) ∈ T := by
        intro j hj hT'
        have key : ∀ p, bv j p ∈ T → (a (s.var j) = false → fn j p ∈ T) ∧
            (a (s.var j) = true → tn s j p ∈ T) := by
          intro p hp
          have hns : ¬ Slot s (bv j p) := fun h => hj h.1
          constructor
          · intro hav
            have := both _ hp (fx s j p) (fn j p) fun w hw => by
              rcases (hLm _ _).1 hw with h | ⟨v, h⟩ | h
              · exact Or.inl (fxs_bv.1 h)
              · cases hv : a v with
                | false => rw [hv] at h; exact Or.inr (vrs_false.1 h).2
                | true =>
                  rw [hv] at h
                  have := (vrs_true.1 h).1
                  rw [this, hav] at hv; cases hv
              · exact absurd (hslot _ _ h) hns
            exact this.2
          · intro hav
            have := both _ hp (fx s j p) (tn s j p) fun w hw => by
              rcases (hLm _ _).1 hw with h | ⟨v, h⟩ | h
              · exact Or.inl (fxs_bv.1 h)
              · cases hv : a v with
                | false =>
                  rw [hv] at h
                  have := (vrs_false.1 h).1
                  rw [this, hav] at hv; cases hv
                | true => rw [hv] at h; exact Or.inr (vrs_true.1 h).2.1
              · exact absurd (hslot _ _ h) hns
            exact this.2
        cases hk' : s.kind j with
        | out => exact absurd hk' hj
        | pos =>
          rw [hk'] at hT'
          cases hav : a (s.var j) with
          | false =>
            have g : bv j 0 ∈ T ∧ bv j 1 ∈ T := by
              rcases hT' with h | h
              · exact ⟨h, (key 0 h).1 hav⟩
              · exact ⟨(key 1 h).1 hav, h⟩
            refine ⟨?_, g⟩
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · rw [hav] at h; cases h
            · rw [hk'] at h; cases h
          | true =>
            exfalso
            rcases hT' with h | h
            · have := (key 0 h).2 hav
              refine noTail (s.vnxt.symm j) 3 ?_ this
              cases s.kind (s.vnxt.symm j) <;> simp [tailed]
            · have := (key 1 h).2 hav
              exact noTail j 2 (by rw [hk']; rfl) this
        | neg =>
          rw [hk'] at hT'
          cases hav : a (s.var j) with
          | true =>
            have g : bv j 1 ∈ T ∧ bv j 2 ∈ T := by
              rcases hT' with h | h
              · exact ⟨h, (key 1 h).2 hav⟩
              · exact ⟨(key 2 h).2 hav, h⟩
            refine ⟨?_, g⟩
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · rw [hk'] at h; cases h
            · rw [hav] at h; cases h
          | false =>
            exfalso
            rcases hT' with h | h
            · have := (key 1 h).1 hav
              exact noTail j 0 (by rw [hk']; rfl) this
            · have := (key 2 h).1 hav
              exact noTail j 3 (by rw [hk']; rfl) this
      refine ⟨(inner i hk (Or.inr h)).1, ?_⟩
      obtain ⟨y, hy, _⟩ := hbv i (qq (s.kind i))
      have h1 := (both _ h (fx s i (qq (s.kind i))) y fun w hw => (hy w).1 hw).1
      have h2 : fx s i (qq (s.kind i)) = md i := by
        rw [fx, tailed_qq hk]
        simp
      rw [h2] at h1
      have h3 := (both _ h1 _ _ fun w hw => ((hmd i w).1 hw).2).2
      exact (inner _ (s.nxt_lit i hk) (Or.inl h3)).2.2
    have walk : ∀ i, s.kind i ≠ .out → bv i (qq (s.kind i)) ∈ T → False := by
      intro i hk h
      obtain ⟨j, hj1, hj2, hj3⟩ := hsat i hk
      obtain ⟨k, rfl⟩ := s.nxt_trans i j hk hj1 hj2.symm
      have : ∀ k : ℕ, s.kind ((s.nxt^[k]) i) ≠ .out ∧
          bv ((s.nxt^[k]) i) (qq (s.kind ((s.nxt^[k]) i))) ∈ T := by
        intro k
        induction k with
        | zero => exact ⟨hk, h⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨s.nxt_lit _ ih.1, (step _ ih.1 ih.2).2⟩
      exact (step _ (this k).1 (this k).2).1 hj3
    have viaMd : ∀ i, md i ∈ T → False := by
      intro i h
      have hk : s.kind i ≠ .out := fun hk => noOut i hk h
      exact walk i hk (both _ h _ _ fun w hw => ((hmd i w).1 hw).2).1
    obtain ⟨x, hx⟩ := hT
    rcases x with ⟨i, p⟩ | ⟨i, p⟩ | i
    · by_cases ht : tailed (s.kind i) p = true
      · exact noTail i p ht hx
      · obtain ⟨y, hy, _⟩ := hbv i p
        have := (both _ hx (fx s i p) y fun w hw => (hy w).1 hw).1
        unfold fx at this
        rw [ite_eq_right ht] at this
        split_ifs at this
        · exact viaMd _ this
        · exact viaMd _ this
    · exact noLf i p hx
    · exact viaMd i hx

/-! ### Selectors -/

section Selector

variable {α : Type*}

/-- Apply a selector to the first `k` members as long as there are at least `k`. -/
def prune (sel : List α → List α) (k : ℕ) : ℕ → List α → List α
  | 0, l => l
  | n + 1, l => if l.length < k then l else prune sel k n (sel (l.take k) ++ l.drop k)

lemma prune_spec {sel : List α → List α} {k : ℕ} (hk : 1 ≤ k) {good : α → Prop}
    (h1 : ∀ l, l.length = k → (sel l).length < k)
    (h2 : ∀ l, l.length = k → (∃ x ∈ l, good x) → ∃ x ∈ sel l, good x)
    (h3 : ∀ l, l.length = k → sel l ⊆ l) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → (prune sel k n l).length < k ∧
      ((∃ x ∈ prune sel k n l, good x) ↔ ∃ x ∈ l, good x) ∧ prune sel k n l ⊆ l := by
  intro n
  induction n with
  | zero =>
    intro l hl
    exact ⟨show l.length < k by omega, by simp [prune], List.Subset.refl l⟩
  | succ n ih =>
    intro l hl
    simp only [prune]
    split_ifs with hlt
    · exact ⟨hlt, Iff.rfl, List.Subset.refl l⟩
    · have hlen : (l.take k).length = k := by rw [List.length_take]; omega
      have hs := h1 _ hlen
      obtain ⟨p1, p2, p3⟩ := ih (sel (l.take k) ++ l.drop k) (by
        rw [List.length_append, List.length_drop]; omega)
      have hsub : sel (l.take k) ++ l.drop k ⊆ l := by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact List.mem_of_mem_take (h3 _ hlen h)
        · exact List.mem_of_mem_drop h
      refine ⟨p1, ⟨fun h => ?_, fun ⟨x, hx, hg⟩ => ?_⟩, fun x hx => hsub (p3 hx)⟩
      · obtain ⟨x, hx, hg⟩ := p2.1 h
        exact ⟨x, hsub hx, hg⟩
      · rw [p2]
        rw [← List.take_append_drop k l] at hx
        rcases List.mem_append.1 hx with h | h
        · obtain ⟨y, hy, hyg⟩ := h2 _ hlen ⟨x, h, hg⟩
          exact ⟨y, List.mem_append_left _ hy, hyg⟩
        · exact ⟨x, List.mem_append_right _ h, hg⟩

/-- Extend all prefixes by one bit and prune, `n` times. -/
def search (sel : List (List Bool) → List (List Bool)) (k : ℕ) : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let l := (search sel k n).flatMap fun p => [p ++ [false], p ++ [true]]
    prune sel k l.length l

/-- **Selectors solve SAT.** Suppose `sel`, given `k` prefixes, returns fewer than `k` of them, and
keeps one that extends to a solution whenever one does. Then extending and pruning `n` times finds
fewer than `k` strings of length `n` (or the empty string), one of which is a solution if there is any.
Every pruning step works on at most `2 k` prefixes. -/
theorem selector_search {n : ℕ} (φ : List Bool → Prop) (sel : List (List Bool) → List (List Bool))
    {k : ℕ} (hk : 2 ≤ k) (h1 : ∀ l, l.length = k → (sel l).length < k)
    (h2 : ∀ l, l.length = k → (∃ p ∈ l, ∃ q, (p ++ q).length = n ∧ φ (p ++ q)) →
      ∃ p ∈ sel l, ∃ q, (p ++ q).length = n ∧ φ (p ++ q))
    (h3 : ∀ l, l.length = k → sel l ⊆ l) :
    (∀ m, (search sel k m).length < k) ∧ (∀ m, ∀ p ∈ search sel k m, p.length = m) ∧
      ((∃ p ∈ search sel k n, φ p) ↔ ∃ q : List Bool, q.length = n ∧ φ q) := by
  let good : List Bool → Prop := fun p => ∃ q, (p ++ q).length = n ∧ φ (p ++ q)
  have hspec := fun l => prune_spec (good := good) (by omega) h1 h2 h3 l.length l le_rfl
  have hlen : ∀ m, (search sel k m).length < k := by
    intro m
    cases m with
    | zero => simp [search]; omega
    | succ m => exact (hspec _).1
  have hm : ∀ m, ∀ p ∈ search sel k m, p.length = m := by
    intro m
    induction m with
    | zero => intro p hp; simp [search] at hp; simp [hp]
    | succ m ih =>
      intro p hp
      have := (hspec _).2.2 hp
      obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 this
      have hql := ih q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl <;> simp [hql]
  have hgood : ∀ m, m ≤ n → ((∃ p ∈ search sel k m, good p) ↔ ∃ q : List Bool, q.length = n ∧ φ q) := by
    intro m
    induction m with
    | zero => intro _; simp [search, good]
    | succ m ih =>
      intro hmn
      rw [← ih (by omega)]
      refine ((hspec _).2.1).trans ⟨?_, ?_⟩
      · rintro ⟨p, hp, q, hq1, hq2⟩
        obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.1 hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · exact ⟨r, hr, [false] ++ q, by simpa using hq1, by simpa using hq2⟩
        · exact ⟨r, hr, [true] ++ q, by simpa using hq1, by simpa using hq2⟩
      · rintro ⟨r, hr, q, hq1, hq2⟩
        have hrl := hm m r hr
        cases q with
        | nil => simp at hq1; omega
        | cons b q =>
          refine ⟨r ++ [b], List.mem_flatMap.2 ⟨r, hr, by cases b <;> simp⟩, q, ?_, ?_⟩
          · simpa using hq1
          · simpa using hq2
  refine ⟨hlen, hm, ?_⟩
  rw [← hgood n le_rfl]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, [], by simpa using hm n p hp, by simpa using h⟩
  · rintro ⟨p, hp, q, hq1, hq2⟩
    have := hm n p hp
    have hq : q = [] := by
      rw [List.length_append] at hq1
      exact List.length_eq_zero_iff.1 (by omega)
    subst hq
    exact ⟨p, hp, by simpa using hq2⟩

end Selector

end Barrier

end TourSuperclass

#print axioms TourSuperclass.Barrier.interface_sound
#print axioms TourSuperclass.Barrier.interface_complete
#print axioms TourSuperclass.Barrier.selector_search
