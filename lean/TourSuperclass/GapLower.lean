import TourSuperclass.Gap

/-!
Lower bound of `open/gap_bound/GAP_BOUND.md`: for every `k ≥ 3` there are metric spaces with a
unique optimal `G'_k` in which every tour costs nearly `k - 1` times some tour of the space.
-/

open Finset

namespace TourSuperclass

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge set of a symmetric relation. -/
def edgesOf (adj : V → V → Prop) (hs : ∀ a b, adj a b ↔ adj b a) [DecidableRel adj] :
    Finset (Sym2 V) :=
  univ.filter fun x => Sym2.lift ⟨fun a b => decide (adj a b), fun a b => by simp [hs a b]⟩ x

variable {adj : V → V → Prop} {hs : ∀ a b, adj a b ↔ adj b a} [DecidableRel adj]

@[simp] lemma mem_edgesOf (a b : V) : s(a, b) ∈ edgesOf adj hs ↔ adj a b := by
  simp [edgesOf]

lemma deg_eq_card {H : Finset (Sym2 V)} (u : V) : deg H u = #{v | s(u, v) ∈ H} := by
  unfold deg
  symm
  refine card_bij (fun v _ => s(u, v)) (fun v hv => ?_) (fun a _ b _ h => Sym2.congr_right.1 h)
    (fun x hx => ?_)
  · exact mem_filter.2 ⟨(mem_filter.1 hv).2, Sym2.mem_mk_left _ _⟩
  · obtain ⟨hxH, hu⟩ := mem_filter.1 hx
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 hu
    exact ⟨v, mem_filter.2 ⟨mem_univ _, hxH⟩, rfl⟩

/-- A tour from a cyclic listing by `Fin n`. -/
lemma tour_of_fin {n : ℕ} (hn : 3 ≤ n) (e : Fin n ≃ V) :
    IsTour (univ.image fun t : Fin n =>
      s(e t, e ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m + 1, inferInstance, e, hn, ?_⟩
  refine image_congr fun t _ => ?_
  have : (⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = t + 1 := by
    apply Fin.ext
    simp [Fin.val_add]
  show s(e t, e _) = s(e t, e _)
  rw [this]
  rfl

end Graph

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
  {adj : V → V → Prop} [DecidableRel adj] (hs : ∀ a b, adj a b ↔ adj b a)
  (hirr : ∀ a, ¬ adj a a) (S : Finset V) {D : ℝ} (hD : 1 ≤ D)
  (hd : ∀ a b : V, a ≠ b →
    dist a b = (if (a ∈ S ↔ b ∈ S) then 1 else D) + (if adj a b then 0 else 1))

/-- Number of long edges (between `S` and its complement) at `u`. -/
def longDeg (S : Finset V) (H : Finset (Sym2 V)) (u : V) : ℕ := #{v | v ∉ S ∧ s(u, v) ∈ H}

/-- Number of long edges, as a property of unordered pairs. -/
def isLong (S : Finset V) (x : Sym2 V) : Bool :=
  Sym2.lift ⟨fun a b => decide ¬ (a ∈ S ↔ b ∈ S), fun a b => by simp [iff_comm]⟩ x

omit [Fintype V] [MetricSpace V] in
@[simp] lemma isLong_mk (S : Finset V) (a b : V) :
    isLong S s(a, b) = true ↔ ¬ (a ∈ S ↔ b ∈ S) := by simp [isLong]

omit [MetricSpace V] in
lemma card_long (S : Finset V) (H : Finset (Sym2 V)) :
    #{x ∈ H | isLong S x = true} = ∑ u ∈ S, longDeg S H u := by
  unfold longDeg
  rw [← card_sigma S fun u => ({v | v ∉ S ∧ s(u, v) ∈ H} : Finset V)]
  symm
  refine card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp [h.2.2, h.1, h.2.1]
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' heq
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h h'
    rcases Sym2.eq_iff.1 heq with ⟨a, b⟩ | ⟨a, b⟩
    · simp only at a b
      subst a; subst b; rfl
    · simp only at a b
      subst a
      exact absurd h.1 h'.2.1
  · intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      obtain ⟨hH, hl⟩ := mem_filter.1 hx
      rw [isLong_mk] at hl
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun hb => hl (by simp [ha, hb])
        exact ⟨⟨a, b⟩, by simp [ha, hb, hH], rfl⟩
      · have hb : b ∈ S := by
          by_contra hb
          exact hl (by simp [ha, hb])
        refine ⟨⟨b, a⟩, ?_, Sym2.eq_swap⟩
        simp only [mem_sigma, mem_filter, mem_univ, true_and]
        exact ⟨hb, ha, by rwa [Sym2.eq_swap]⟩

include hd in
lemma len_eq {x : Sym2 V} (hx : ¬ x.IsDiag) :
    len x = 1 + (D - 1) * (if isLong S x = true then 1 else 0) +
      (if x ∈ edgesOf adj hs then 0 else 1) := by
  induction x using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hx (Sym2.mk_isDiag_iff.2 h)
    rw [len_mk, hd a b hab]
    simp only [isLong_mk, mem_edgesOf]
    by_cases h1 : (a ∈ S ↔ b ∈ S) <;> by_cases h2 : adj a b <;> simp [h1, h2]

include hd in
lemma length_eq {H : Finset (Sym2 V)} (hH : ∀ x ∈ H, ¬ x.IsDiag) :
    length H = #H + (D - 1) * (∑ u ∈ S, longDeg S H u : ℕ) + #(H \ edgesOf adj hs) := by
  unfold length
  rw [sum_congr rfl fun x hx => len_eq hs S hd (hH x hx), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← card_long, sdiff_eq_filter, card_filter, card_filter]
  push_cast
  congr 1
  · simp
  · refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ edgesOf adj hs <;> simp [h]

include hD hd hirr in
/-- `F` is the unique optimal `G'_k`. -/
lemma unique_opt {k : ℕ} (hk : 2 ≤ k) (hS : #S + 1 = k)
    (hdeg : ∀ v, #{w | adj v w} = k) (hlong : ∀ u ∈ S, #{v | v ∉ S ∧ adj u v} ≤ 2)
    (htour : ∃ T, IsTour T ∧ T ⊆ edgesOf adj hs) :
    Feasible k (edgesOf adj hs) ∧ ∀ H : Finset (Sym2 V), Feasible k H → H ≠ edgesOf adj hs →
      length (edgesOf adj hs) < length H := by
  set F := edgesOf adj hs with hFdef
  have hFl : ∀ x ∈ F, ¬ x.IsDiag := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      intro h
      rw [hFdef, mem_edgesOf, Sym2.mk_isDiag_iff.1 h] at hx
      exact hirr b hx
  have hFd : ∀ v, deg F v = k := by
    intro v
    rw [deg_eq_card, ← hdeg v]
    simp [hFdef]
  refine ⟨⟨hFl, htour, fun v => (hFd v).ge⟩, fun H hH hne => ?_⟩
  have hLH : 2 * #S ≤ ∑ u ∈ S, longDeg S H u := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    have h1 := hH.2.2 u
    rw [deg_eq_card] at h1
    have h2 : ({v | s(u, v) ∈ H} : Finset V) ⊆
        ({v | v ∉ S ∧ s(u, v) ∈ H} : Finset V) ∪ S.erase u := by
      intro v hv
      have hv' := (mem_filter.1 hv).2
      by_cases hvS : v ∈ S
      · refine mem_union_right _ (mem_erase.2 ⟨fun h => ?_, hvS⟩)
        exact hH.1 _ hv' (Sym2.mk_isDiag_iff.2 h.symm)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvS, hv'⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [card_erase_of_mem hu] at h3
    have h4 := card_pos.2 ⟨u, hu⟩
    unfold longDeg
    omega
  have hLF : ∑ u ∈ S, longDeg S F u ≤ 2 * #S := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    unfold longDeg
    simpa [hFdef] using hlong u hu
  have cH : k * Fintype.card V ≤ 2 * #H := by
    rw [← sum_deg hH.1, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun v _ => hH.2.2 v
  have cF : 2 * #F = k * Fintype.card V := by
    rw [← sum_deg hFl, sum_congr rfl fun v _ => hFd v, sum_const, card_univ, smul_eq_mul, mul_comm]
  have hstrict : #F + 1 ≤ #H + #(H \ F) := by
    by_cases hsub : H ⊆ F
    · have := eq_of_subset_of_card_le hsub (by omega)
      exact absurd this hne
    · have : 0 < #(H \ F) := card_pos.2 (sdiff_nonempty.2 hsub)
      omega
  rw [length_eq hs S hd hFl, length_eq hs S hd hH.1, ← hFdef, Finset.sdiff_self, card_empty]
  have e1 : (#F : ℝ) + 1 ≤ #H + #(H \ F) := by exact_mod_cast hstrict
  have e2 : ((∑ u ∈ S, longDeg S F u : ℕ) : ℝ) ≤ (∑ u ∈ S, longDeg S H u : ℕ) := by
    exact_mod_cast hLF.trans hLH
  have e3 := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ D - 1)
  push_cast at e3 ⊢
  linarith

include hD hd hirr in
/-- If `F` has no edges between different parts, a tour in `F` enters and leaves every part. -/
lemma tour_expensive {s : ℕ} (part : V → Fin s)
    (hpart : ∀ a b, a ∉ S → b ∉ S → adj a b → part a = part b)
    (hX : ∀ i, ∃ v, v ∉ S ∧ part v = i) (hSne : S.Nonempty)
    {T : Finset (Sym2 V)} (hT : IsTour T) (hTF : T ⊆ edgesOf adj hs) :
    2 * s * D ≤ length T := by
  obtain ⟨n, _, f, hn, rfl⟩ := hT
  let g : Fin s → V → ℝ := fun i v => if v ∉ S ∧ part v = i then 1 else 0
  have hlen : length (univ.image (fun i : ZMod n => s(f i, f (i + 1)))) =
      ∑ i, dist (f i) (f (i + 1)) := by
    unfold length
    rw [sum_image fun a _ b _ h => edge_inj hn f h]
    simp
  rw [hlen]
  have hadj : ∀ t, adj (f t) (f (t + 1)) := fun t =>
    (mem_edgesOf (hs := hs) _ _).1 (hTF (mem_image_of_mem _ (mem_univ t)))
  have hstep : ∀ a b, adj a b → D * ∑ i, dist (g i a) (g i b) ≤ dist a b := by
    intro a b hab
    have hne : a ≠ b := fun h => hirr b (h ▸ hab)
    have hsame : (a ∈ S ↔ b ∈ S) → ∑ i, dist (g i a) (g i b) = 0 := by
      intro h
      refine sum_eq_zero fun i _ => ?_
      by_cases ha : a ∈ S
      · simp [g, ha, h.1 ha]
      · have hb : b ∉ S := fun hb => ha (h.2 hb)
        simp [g, ha, hb, hpart a b ha hb hab]
    have hdiff : ¬ (a ∈ S ↔ b ∈ S) → ∑ i, dist (g i a) (g i b) ≤ 1 := by
      intro h
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun hb => h (by simp [ha, hb])
        rw [sum_eq_single (part b)]
        · simp [g, ha, hb]
        · intro i _ hi
          simp [g, ha, Ne.symm hi]
        · simp
      · have hb : b ∈ S := by
          by_contra hb
          exact h (by simp [ha, hb])
        rw [sum_eq_single (part a)]
        · simp [g, ha, hb]
        · intro i _ hi
          simp [g, hb, Ne.symm hi]
        · simp
    rw [hd a b hne]
    by_cases h : (a ∈ S ↔ b ∈ S)
    · rw [hsame h]; simp [h, hab]
    · have := mul_le_mul_of_nonneg_left (hdiff h) (by linarith : (0 : ℝ) ≤ D)
      simp only [h, hab, ite_true, ite_false]
      linarith
  obtain ⟨u, hu⟩ := hSne
  calc 2 * (s : ℝ) * D = D * ∑ _i : Fin s, (2 : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ D * ∑ i, ∑ t, dist (g i (f t)) (g i (f (t + 1))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by linarith)
        obtain ⟨v, hv, hvi⟩ := hX i
        have := cyclic_variation (fun t => g i (f t)) (f.symm v) (f.symm u)
        simp only [Equiv.apply_symm_apply] at this
        have e1 : g i v = 1 := by simp [g, hv, hvi]
        have e2 : g i u = 0 := by simp [g, hu]
        rw [e1, e2] at this
        linarith
    _ = ∑ t, D * ∑ i, dist (g i (f t)) (g i (f (t + 1))) := by rw [sum_comm, mul_sum]
    _ ≤ ∑ t, dist (f t) (f (t + 1)) := sum_le_sum fun t _ => hstep _ _ (hadj t)

include hD hd in
/-- Visiting `S` first and then everything else gives a cheap tour. -/
lemma cheap_tour (hV : 3 ≤ Fintype.card V) (hS1 : 1 ≤ #S) (hS2 : #S < Fintype.card V) :
    ∃ C : Finset (Sym2 V), IsTour C ∧ length C ≤ 2 * Fintype.card V + 2 * (D - 1) := by
  set n := Fintype.card V with hn
  have hc : #S + (n - #S) = n := by omega
  have e1 : Fin #S ≃ {v // v ∈ S} := (S.equivFin).symm
  have e2 : Fin (n - #S) ≃ {v // v ∉ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe])).symm
  let e : Fin n ≃ V := (finCongr hc.symm).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S))))
  have hmem : ∀ t : Fin n, e t ∈ S ↔ t.val < #S := by
    intro t
    obtain ⟨t', rfl⟩ := (finCongr hc).surjective t
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective t'
    rcases x with x | x
    · have : e (finCongr hc (finSumFinEquiv (Sum.inl x))) = (e1 x : V) := by simp [e]
      rw [this]
      simp [(e1 x).2]
    · have : e (finCongr hc (finSumFinEquiv (Sum.inr x))) = (e2 x : V) := by simp [e]
      rw [this]
      simp [(e2 x).2]
  refine ⟨_, tour_of_fin hV e, ?_⟩
  let nx : Fin n → Fin n := fun t => ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hbound : ∀ a b : V, dist a b ≤ 2 + (D - 1) * (if (a ∈ S ↔ b ∈ S) then 0 else 1) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [hd a b hab]
      by_cases h1 : (a ∈ S ↔ b ∈ S) <;> by_cases h2 : adj a b <;> simp [h1, h2] <;> linarith
  have hcount : #{t : Fin n | ¬ (e t ∈ S ↔ e (nx t) ∈ S)} ≤ 2 := by
    have : ({t : Fin n | ¬ (e t ∈ S ↔ e (nx t) ∈ S)} : Finset (Fin n)) ⊆
        {⟨#S - 1, by omega⟩, ⟨n - 1, by omega⟩} := by
      intro t ht
      have h := (mem_filter.1 ht).2
      rw [hmem, hmem] at h
      simp only [mem_insert, mem_singleton, Fin.ext_iff]
      simp only [nx] at h
      by_contra hcon
      push Not at hcon
      have ht' := t.2
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    exact (card_le_card this).trans card_le_two
  calc length (univ.image fun t : Fin n => s(e t, e (nx t)))
      ≤ ∑ t : Fin n, len s(e t, e (nx t)) := by
        unfold length
        exact sum_image_le_of_nonneg (fun x _ => len_nonneg x)
    _ ≤ ∑ t : Fin n, (2 + (D - 1) * (if (e t ∈ S ↔ e (nx t) ∈ S) then 0 else 1)) :=
        sum_le_sum fun t _ => hbound _ _
    _ = 2 * n + (D - 1) * #{t : Fin n | ¬ (e t ∈ S ↔ e (nx t) ∈ S)} := by
        rw [sum_add_distrib, ← mul_sum, card_filter]
        push_cast
        congr 1
        · simp [mul_comm]
        · congr 1
          refine sum_congr rfl fun t _ => ?_
          by_cases h : (e t ∈ S ↔ e (nx t) ∈ S) <;> simp [h]
    _ ≤ 2 * n + 2 * (D - 1) := by
        have : (#{t : Fin n | ¬ (e t ∈ S ↔ e (nx t) ∈ S)} : ℝ) ≤ 2 := by exact_mod_cast hcount
        nlinarith

end Abstract

/-- Points of the construction: block `i`, position `j`. Position 0 is `u_i`; positions
`1, …, k+1` are the part `X_i`, with `a_i` at 1 and `b_i` at `k+1`. -/
@[ext] structure Pt (k : ℕ) where
  i : Fin (k - 1)
  j : Fin (k + 2)
deriving DecidableEq

namespace Pt

variable {k : ℕ}

def equivProd : Pt k ≃ Fin (k - 1) × Fin (k + 2) :=
  ⟨fun p => (p.i, p.j), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Pt k) := Fintype.ofEquiv _ equivProd.symm

lemma card_eq : Fintype.card (Pt k) = (k - 1) * (k + 2) := by
  rw [Fintype.card_congr equivProd]; simp

/-- Directed version of the edges of `F`. -/
def rel (p q : Pt k) : Prop :=
  (p.j.val = 0 ∧ q.j.val = 0 ∧ p.i ≠ q.i) ∨
  (p.i = q.i ∧ 1 ≤ p.j.val ∧ p.j.val < q.j.val ∧ ¬ (p.j.val = 1 ∧ q.j.val = k + 1)) ∨
  (p.i = q.i ∧ p.j.val = 0 ∧ q.j.val = 1) ∨
  (p.j.val = k + 1 ∧ q.j.val = 0 ∧ q.i.val = (p.i.val + 1) % (k - 1))

instance : DecidableRel (rel (k := k)) := fun p q => by unfold rel; infer_instance

def adj (p q : Pt k) : Prop := rel p q ∨ rel q p

instance : DecidableRel (adj (k := k)) := fun p q => by unfold adj; infer_instance

lemma adj_symm (p q : Pt k) : adj p q ↔ adj q p := or_comm

lemma adj_irrefl (p : Pt k) : ¬ adj p p := by
  simp only [adj, or_self, rel]
  omega

def S (k : ℕ) : Finset (Pt k) := {p | p.j.val = 0}

@[simp] lemma mem_S (p : Pt k) : p ∈ S k ↔ p.j.val = 0 := by simp [S]

lemma card_S : #(S k) = k - 1 := by
  rw [← Fintype.card_fin (k - 1), ← card_univ]
  symm
  refine card_bij (fun i _ => (⟨i, 0⟩ : Pt k)) (by simp) (fun a _ b _ h => by simpa using h) ?_
  rintro ⟨i, j⟩ h
  refine ⟨i, mem_univ _, ?_⟩
  ext
  · rfl
  · simpa using (mem_S _).1 h |>.symm

/-- Successor and predecessor of a block index. -/
def nxt (i : Fin (k - 1)) : Fin (k - 1) := ⟨(i.val + 1) % (k - 1), Nat.mod_lt _ (by have := i.2; omega)⟩
def prv (i : Fin (k - 1)) : Fin (k - 1) :=
  ⟨if i.val = 0 then k - 2 else i.val - 1, by have := i.2; split_ifs <;> omega⟩

lemma nxt_eq_iff (i i' : Fin (k - 1)) : i'.val = (i.val + 1) % (k - 1) ↔ i = prv i' := by
  have h1 := i.2
  have h2 := i'.2
  rw [Fin.ext_iff]
  simp only [prv]
  by_cases h : i.val + 1 = k - 1
  · rw [h, Nat.mod_self]; split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

lemma long_nbrs (hk : 3 ≤ k) (i : Fin (k - 1)) :
    ({v | v ∉ S k ∧ adj ⟨i, 0⟩ v} : Finset (Pt k)) =
      {⟨i, ⟨1, by omega⟩⟩, ⟨prv i, ⟨k + 1, by omega⟩⟩} := by
  ext ⟨i', j'⟩
  simp only [mem_filter, mem_univ, true_and, mem_S, mem_insert, mem_singleton, Pt.mk.injEq,
    adj, rel, nxt_eq_iff, Fin.val_zero, Fin.ext_iff]
  have := j'.2
  constructor
  · rintro ⟨h0, h⟩
    rcases h with (h | h | h | h) | (h | h | h | h) <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩

lemma degree_S (hk : 3 ≤ k) (i : Fin (k - 1)) : #{w | adj (⟨i, 0⟩ : Pt k) w} = k := by
  have h : ({w | adj (⟨i, 0⟩ : Pt k) w} : Finset (Pt k)) =
      (S k).erase ⟨i, 0⟩ ∪ ({v | v ∉ S k ∧ adj ⟨i, 0⟩ v} : Finset (Pt k)) := by
    ext ⟨i', j'⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase, mem_S, ne_eq, Pt.mk.injEq]
    by_cases hj : j'.val = 0
    · have hj0 : j' = 0 := Fin.ext hj
      subst hj0
      have e1 : adj (⟨i, 0⟩ : Pt k) ⟨i', 0⟩ ↔ i ≠ i' := by
        simp only [adj, rel, Fin.val_zero]
        constructor
        · rintro ((h | h | h | h) | (h | h | h | h))
          · exact h.2.2
          · omega
          · omega
          · omega
          · exact Ne.symm h.2.2
          · omega
          · omega
          · omega
        · exact fun h => Or.inl (Or.inl ⟨trivial, trivial, h⟩)
      rw [e1]
      simp [eq_comm]
    · simp [hj]
  rw [h, card_union_of_disjoint, card_erase_of_mem (by simp), card_S, long_nbrs hk,
    card_pair (by simp [Fin.ext_iff]; omega)]
  · omega
  · rw [disjoint_left]
    intro p hp hq
    exact (mem_filter.1 hq).2.1 (mem_of_mem_erase hp)

lemma degree_X (hk : 3 ≤ k) (i : Fin (k - 1)) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    #{w | adj (⟨i, j⟩ : Pt k) w} = k := by
  have hj2 := j.2
  -- replace `b` in the neighbourhood of `a` by `u_i`, and `a` in that of `b` by `u_{i+1}`
  let φ : Fin (k + 2) → Pt k := fun t =>
    if j.val = 1 ∧ t.val = k + 1 then ⟨i, 0⟩
    else if j.val = k + 1 ∧ t.val = 1 then ⟨nxt i, 0⟩ else ⟨i, t⟩
  have h : ({w | adj (⟨i, j⟩ : Pt k) w} : Finset (Pt k)) =
      ((univ.erase (0 : Fin (k + 2))).erase j).image φ := by
    ext ⟨i', j'⟩
    have hj' := j'.2
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true, ne_eq, φ]
    constructor
    · intro h
      by_cases hz : j'.val = 0
      · have hz0 : j' = 0 := Fin.ext hz
        subst hz0
        rcases h with (h | h | h | h) | (h | h | h | h) <;>
          simp only [Fin.val_zero, Fin.ext_iff] at h
        · omega
        · omega
        · omega
        · refine ⟨⟨1, by omega⟩, ⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩, ?_⟩
          rw [ite_eq_right (by simp; omega), ite_eq_left ⟨h.1, rfl⟩]
          ext
          · simp [nxt, h.2.2]
          · rfl
        · omega
        · omega
        · refine ⟨⟨k + 1, by omega⟩, ⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩, ?_⟩
          rw [ite_eq_left ⟨h.2.2, rfl⟩]
          ext
          · exact h.1.symm
          · rfl
        · omega
      · refine ⟨j', ⟨?_, fun h0 => hz (by simp [h0])⟩, ?_⟩
        · rintro rfl
          rcases h with (h | h | h | h) | (h | h | h | h) <;> simp only at h <;> omega
        · rcases h with (h | h | h | h) | (h | h | h | h) <;> simp only at h
          · omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), h.1]
          · omega
          · omega
          · omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), h.1]
          · omega
          · omega
    · rintro ⟨t, ⟨htj, ht0⟩, he⟩
      have ht2 := t.2
      have htj' : t.val ≠ j.val := fun h => htj (Fin.ext h)
      have ht0' : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
      split_ifs at he with h1 h2
      · obtain ⟨rfl, rfl⟩ := Pt.mk.injEq .. ▸ he
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1.1⟩)))
      · obtain ⟨rfl, rfl⟩ := Pt.mk.injEq .. ▸ he
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h2.1, rfl, rfl⟩)))
      · obtain ⟨rfl, rfl⟩ := Pt.mk.injEq .. ▸ he
        rcases Nat.lt_or_gt_of_ne htj' with hlt | hgt
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega, hlt, by simp only; omega⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, by simp only; omega, hgt, by simp only; omega⟩))
  rw [h, card_image_of_injOn, card_erase_of_mem (by simp [Fin.ext_iff, hj]),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · omega
  · intro t ht t' ht' heq
    have a0 : t.val ≠ 0 := fun h => by
      have := (mem_erase.1 (mem_erase.1 ht).2).1
      exact this (Fin.ext h)
    have b0 : t'.val ≠ 0 := fun h => by
      have := (mem_erase.1 (mem_erase.1 ht').2).1
      exact this (Fin.ext h)
    apply Fin.ext
    simp only [φ] at heq
    split_ifs at heq <;> simp only [Pt.mk.injEq, Fin.ext_iff, Fin.val_zero] at heq <;> omega

lemma degree (hk : 3 ≤ k) (p : Pt k) : #{w | adj p w} = k := by
  obtain ⟨i, j⟩ := p
  by_cases hj : j.val = 0
  · have : j = 0 := Fin.ext hj
    subst this
    exact degree_S hk i
  · exact degree_X hk i j hj

/-- Listing the blocks one after another gives a tour inside `F`. -/
lemma tour_in (hk : 3 ≤ k) : ∃ T, IsTour T ∧ T ⊆ edgesOf (adj (k := k)) adj_symm := by
  let e : Fin ((k - 1) * (k + 2)) ≃ Pt k := finProdFinEquiv.symm.trans equivProd.symm
  have hn : 3 ≤ (k - 1) * (k + 2) := by
    calc 3 ≤ 1 * (k + 2) := by omega
      _ ≤ (k - 1) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨_, tour_of_fin hn e, fun x hx => ?_⟩
  obtain ⟨t, _, rfl⟩ := mem_image.1 hx
  rw [mem_edgesOf]
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  have h1 : e (finProdFinEquiv (i, j)) = ⟨i, j⟩ := by simp [e, equivProd]
  rw [h1]
  have hi := i.2
  have hj := j.2
  by_cases hlast : j.val + 1 < k + 2
  · have : (⟨((finProdFinEquiv (i, j)).val + 1) % ((k - 1) * (k + 2)),
        Nat.mod_lt _ (by omega)⟩ : Fin ((k - 1) * (k + 2))) =
        finProdFinEquiv (i, ⟨j.val + 1, hlast⟩) := by
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val]
      rw [Nat.mod_eq_of_lt]
      · ring
      · calc j.val + (k + 2) * i.val + 1 < (k + 2) * (i.val + 1) := by rw [mul_add]; omega
          _ ≤ (k + 2) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (k - 1) * (k + 2) := mul_comm _ _
    rw [this]
    have h2 : e (finProdFinEquiv (i, ⟨j.val + 1, hlast⟩)) = ⟨i, ⟨j.val + 1, hlast⟩⟩ := by
      simp [e, equivProd]
    rw [h2]
    left
    by_cases h0 : j.val = 0
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h0, by simp [h0]⟩))
    · exact Or.inr (Or.inl ⟨rfl, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  · have : (⟨((finProdFinEquiv (i, j)).val + 1) % ((k - 1) * (k + 2)),
        Nat.mod_lt _ (by omega)⟩ : Fin ((k - 1) * (k + 2))) =
        finProdFinEquiv (nxt i, 0) := by
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val, nxt, Fin.val_zero]
      have : j.val + (k + 2) * i.val + 1 = (k + 2) * (i.val + 1) := by rw [mul_add]; omega
      rw [this, mul_comm (k - 1) (k + 2), Nat.mul_mod_mul_left, zero_add]
    rw [this]
    have h2 : e (finProdFinEquiv (nxt i, 0)) = ⟨nxt i, 0⟩ := by simp [e, equivProd]
    rw [h2]
    left
    exact Or.inr (Or.inr (Or.inr ⟨by simp only; omega, rfl, rfl⟩))

/-- Cost of a pair of distinct points. -/
noncomputable def cost (D : ℝ) (p q : Pt k) : ℝ :=
  (if (p ∈ S k ↔ q ∈ S k) then 1 else D) + (if adj p q then 0 else 1)

lemma cost_comm (D : ℝ) (p q : Pt k) : cost D p q = cost D q p := by
  unfold cost
  simp only [adj_symm p q, iff_comm (a := p ∈ S k)]

/-- The metric of the construction. -/
@[instance_reducible] noncomputable def metric (D : ℝ) (hD : 1 ≤ D) : MetricSpace (Pt k) where
  dist p q := if p = q then 0 else cost D p q
  dist_self p := by simp
  dist_comm p q := by simp only [cost_comm D p q, eq_comm]
  dist_triangle p q r := by
    have pos : ∀ a b : Pt k, 1 ≤ cost D a b := by
      intro a b; unfold cost; split_ifs <;> linarith
    by_cases h1 : p = r
    · subst h1
      have := pos p q
      have := pos q p
      simp only [ite_true]
      split_ifs <;> linarith
    by_cases h2 : p = q
    · subst h2; simp
    by_cases h3 : q = r
    · subst h3; simp
    simp only [h1, h2, h3, ite_false]
    unfold cost
    by_cases a : p ∈ S k <;> by_cases b : q ∈ S k <;> by_cases c : r ∈ S k <;>
      simp only [a, b, c, iff_true, iff_false, not_true, not_false_iff, ite_true, ite_false] <;>
      split_ifs <;> linarith
  eq_of_dist_eq_zero {p q} h := by
    by_contra hne
    have h' : (if p = q then 0 else cost D p q) = 0 := h
    rw [ite_eq_right hne] at h'
    unfold cost at h'
    split_ifs at h' <;> linarith

end Pt

/-- **Lower bound.** For every `k ≥ 3` and `δ > 0` there is a metric on `(k-1)(k+2)` points with
a unique optimal `G'_k`, such that every tour inside it costs at least `k - 1 - δ` times
some tour `C`. -/
theorem gap_lower {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MetricSpace V)
      (F C : Finset (Sym2 V)),
      Fintype.card V = (k - 1) * (k + 2) ∧ Feasible k F ∧
      (∀ H : Finset (Sym2 V), Feasible k H → H ≠ F → length F < length H) ∧ IsTour C ∧
      ∀ T : Finset (Sym2 V), IsTour T → T ⊆ F → ((k : ℝ) - 1 - δ) * length C ≤ length T := by
  set N : ℝ := (((k - 1) * (k + 2) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set D : ℝ := 1 + k * N / δ with hDdef
  have hq : 0 ≤ k * N / δ := div_nonneg (mul_nonneg (by linarith) hN0) hδ.le
  have hD : 1 ≤ D := by linarith
  letI : MetricSpace (Pt k) := Pt.metric D hD
  have hd : ∀ a b : Pt k, a ≠ b → dist a b =
      (if (a ∈ Pt.S k ↔ b ∈ Pt.S k) then 1 else D) + (if Pt.adj a b then 0 else 1) :=
    fun a b h => ite_eq_right h
  obtain ⟨h1, h2⟩ := unique_opt Pt.adj_symm Pt.adj_irrefl (Pt.S k) hD hd (k := k) (by omega)
    (by rw [Pt.card_S]; omega) (Pt.degree hk) (by
      rintro ⟨i, j⟩ hu
      have : j = 0 := Fin.ext ((Pt.mem_S _).1 hu)
      subst this
      rw [Pt.long_nbrs hk]
      exact card_le_two) (Pt.tour_in hk)
  have hbig : k + 2 ≤ (k - 1) * (k + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hbig2 : (k - 1) * 2 ≤ (k - 1) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨C, hC, hCl⟩ := cheap_tour (Pt.S k) hD hd (by rw [Pt.card_eq]; omega)
    (by rw [Pt.card_S]; omega) (by rw [Pt.card_S, Pt.card_eq]; omega)
  refine ⟨Pt k, inferInstance, inferInstance, inferInstance, _, C, Pt.card_eq, h1, h2, hC,
    fun T hT hTF => ?_⟩
  have hexp := tour_expensive Pt.adj_symm Pt.adj_irrefl (Pt.S k) hD hd (fun p => p.i)
    (by
      intro a b ha hb hab
      rw [Pt.mem_S] at ha hb
      rcases hab with (h | h | h | h) | (h | h | h | h)
      · exact absurd h.1 ha
      · exact h.1
      · exact h.1
      · exact absurd h.2.1 hb
      · exact absurd h.1 hb
      · exact h.1.symm
      · exact h.1.symm
      · exact absurd h.2.1 ha)
    (fun i => ⟨⟨i, ⟨1, by omega⟩⟩, by simp, rfl⟩)
    ⟨⟨⟨0, by omega⟩, 0⟩, by simp⟩ hT hTF
  rw [Pt.card_eq, ← hN] at hCl
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hexp
  have hC0 : 0 ≤ length C := sum_nonneg fun x _ => len_nonneg x
  have hδD : δ * (D - 1) = k * N := by
    rw [hDdef]; field_simp; ring
  by_cases hneg : (k : ℝ) - 1 - δ ≤ 0
  · have : ((k : ℝ) - 1 - δ) * length C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hC0
    have : 0 ≤ 2 * ((k : ℝ) - 1) * D := by
      apply mul_nonneg <;> linarith
    linarith
  · push Not at hneg
    have h3 := mul_le_mul_of_nonneg_left hCl hneg.le
    nlinarith

end TourSuperclass

#print axioms TourSuperclass.gap_lower
