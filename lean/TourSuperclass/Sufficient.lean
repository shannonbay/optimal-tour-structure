import TourSuperclass.Augment
import TourSuperclass.Blocks
import TourSuperclass.Half
import TourSuperclass.TwoSum

/-!
Which classes of graphs have one good tour for every weighting (`open/edge_addition/UNIVERSAL.md`, "Which graphs
have one good tour"). The structure theorem of Ding for graphs without a large `K(2, n)` minor is a hypothesis
(`DingStructure`). It is needed only to find the tour; the other directions do not use it.
-/

open Finset

namespace TourSuperclass

open Winding Added

namespace Universal

/-! ### Transport -/

/-- An isomorphic graph is a minor. -/
lemma HasModel.of_iso {V K : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : SimpleGraph K}
    (e : G ≃g S) : HasModel G S := by
  refine ⟨e, fun x y h => ?_, fun k l h => ?_, e.surjective⟩
  · obtain rfl := e.injective h
    exact ⟨.nil, by simp⟩
  · exact ⟨e.symm k, e.symm l, e.apply_symm_apply k, e.apply_symm_apply l, e.symm.map_rel_iff.2 h⟩

/-- An isomorphic graph has as good an order. -/
lemma KLe.of_iso {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
    {S : SimpleGraph K} (e : G ≃g S) {k : ℕ} (h : KLe S k) : KLe G k := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map e.symm, h1.map e.symm.injective,
    fun x => List.mem_map.2 ⟨e x, h2 _, e.symm_apply_apply x⟩, fun A hA => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : K → V, φ = e.symm ∧ Model S G φ := by
    refine ⟨e.symm, rfl, fun x y h => ?_, fun k l h => ?_, e.symm.surjective⟩
    · obtain rfl := e.symm.injective h
      exact ⟨.nil, by simp⟩
    · exact ⟨e k, e l, e.symm_apply_apply k, e.symm_apply_apply l, e.map_rel_iff.2 h⟩
  have hb := hφ.2.bond hA
  rw [← crossings_congr e.symm (univ.filter fun x => φ x ∈ A) A l fun z _ => by simp [hφ.1]]
  exact h3 _ hb

/-- `K(2, t)` is a minor of `K(2, t')` if `t ≤ t'`: the other leaves are put into a hub. -/
lemma model_K2 {t t' : ℕ} (h : t ≤ t') : HasModel (K2 t') (K2 t) := by
  let ψ : W t' → W t := Sum.elim (fun i => if hi : i.val < t then .inl ⟨i, hi⟩ else .inr true) .inr
  have hl : ∀ i : Fin t', ψ (.inl i) = if hi : i.val < t then .inl ⟨i, hi⟩ else .inr true := fun _ => rfl
  have hr : ∀ b, ψ (.inr b) = .inr b := fun _ => rfl
  -- every vertex has a walk inside its fibre to a fixed one
  have key : ∀ x : W t', ψ x = .inr true → ∃ q : (K2 t').Walk x (.inr true),
      ∀ d ∈ q.darts, ψ d.fst = .inr true ∧ ψ d.snd = .inr true := by
    rintro (i | b) hx
    · refine ⟨.cons (adj_lh i true) .nil, fun d hd => ?_⟩
      simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd
      subst hd
      exact ⟨hx, hr true⟩
    · rw [hr] at hx
      obtain rfl := Sum.inr_injective hx
      exact ⟨.nil, by simp⟩
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : ψ x = .inr true
    · obtain ⟨q, hq⟩ := key x hx
      obtain ⟨r, hr⟩ := key y (hxy ▸ hx)
      refine ⟨q.append r.reverse, fun d hd => ?_⟩
      rw [SimpleGraph.Walk.darts_append, List.mem_append, SimpleGraph.Walk.mem_darts_reverse] at hd
      rw [hx]
      rcases hd with hd | hd
      · exact hq d hd
      · exact (hr _ hd).symm
    · have : x = y := by
        rcases x with i | b <;> rcases y with j | c
        · rw [hl] at hx hxy
          rw [hl] at hxy
          by_cases hi : i.val < t
          · rw [dite_eq_left hi] at hxy
            by_cases hj : j.val < t
            · rw [dite_eq_left hj] at hxy
              have := congrArg Fin.val (Sum.inl_injective hxy)
              exact congrArg _ (Fin.ext this)
            · rw [dite_eq_right hj] at hxy
              exact absurd hxy (by simp)
          · rw [dite_eq_right hi] at hx
            exact absurd rfl hx
        · rw [hl, hr] at hxy
          rw [hl] at hx
          by_cases hi : i.val < t
          · rw [dite_eq_left hi] at hxy
            exact absurd hxy (by simp)
          · rw [dite_eq_right hi] at hx
            exact absurd rfl hx
        · have hx' := hx
          rw [hxy, hl] at hx'
          rw [hr, hl] at hxy
          by_cases hj : j.val < t
          · rw [dite_eq_left hj] at hxy
            exact absurd hxy (by simp)
          · rw [dite_eq_right hj] at hx'
            exact absurd rfl hx'
        · rw [hr, hr] at hxy
          rw [Sum.inr_injective hxy]
      subst this
      exact ⟨.nil, by simp⟩
  · have hleaf : ∀ i : Fin t, ψ (.inl ⟨i, i.2.trans_le h⟩) = .inl i := fun i => by
      rw [hl, dite_eq_left i.2]
    rintro (i | b) (j | c) hkl
    · simp [K2] at hkl
    · exact ⟨_, _, hleaf i, hr c, adj_lh _ c⟩
    · exact ⟨_, _, hr b, hleaf j, (adj_lh _ b).symm⟩
    · simp [K2] at hkl
  · rintro (i | b)
    · exact ⟨.inl ⟨i, i.2.trans_le h⟩, by rw [hl, dite_eq_left i.2]⟩
    · exact ⟨.inr b, rfl⟩

/-- A graph with a `K(2, t')` minor has a `K(2, t)` minor if `t ≤ t'`. -/
lemma HasModel.K2_mono {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V} {t t' : ℕ} (h : t ≤ t')
    (hS : HasModel S (K2 t')) : HasModel S (K2 t) := hS.trans (model_K2 h)

/-- The reference cycle of a type-I graph, as an order. -/
lemma typeOne_kLe {n : ℕ} {S : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hS : TypeOne S) {l : ℕ} (hl : 2 ≤ l)
    (hX : ¬ HasModel S (XL l)) : KLe S (levels 2 l + 4) := by
  classical
  obtain ⟨hT, hb⟩ := typeOne_bond hn hS hl hX
  refine ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange, fun A hA => le_trans ?_ (hb A hA)⟩
  have nd : ((carcs (List.finRange n)).map fun p => s(p.1, p.2)).Nodup := by
    refine Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_)
    have h1 := hT.card
    rw [Fintype.card_fin] at h1
    refine (show _ = #(refCycle n) from rfl).trans (h1.trans ?_)
    simp only [Multiset.coe_card, List.length_map]
    rw [length_carcs, List.length_finRange]
  unfold crossings cross refCycle edgeSet
  rw [List.countP_eq_length_filter, ← List.length_map (f := fun p : Fin n × Fin n => s(p.1, p.2))]
  rw [← List.toFinset_card_of_nodup (nd.sublist (List.Sublist.map _ List.filter_sublist))]
  refine card_le_card fun e he => ?_
  simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at he ⊢
  obtain ⟨⟨a, b⟩, ⟨hp, hab⟩, rfl⟩ := he
  refine ⟨⟨(a, b), hp, rfl⟩, ?_⟩
  simp only at hab
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · simp [ha, hb] at hab
  · exact ⟨⟨a, by simp, ha⟩, b, by simp, hb⟩
  · exact ⟨⟨b, by simp, hb⟩, a, by simp, ha⟩
  · simp [ha, hb] at hab

/-! ### The structure theorem -/

/-- `Built m k G`: the graph `G` is built in `k` rounds of 2-sums from type-I graphs and from augmentations of
graphs on at most `m` vertices. In each round, single ones of these are summed to what was built before. All
summands are 2-connected and have at least four vertices. -/
inductive Built (m : ℕ) : ℕ → ∀ {V : Type} [Fintype V], SimpleGraph V → Prop
  | typeOne {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {S : SimpleGraph (Fin n)} (two : TwoConn G)
      (three : 3 ≤ n) (one : TypeOne S) (iso : Nonempty (G ≃g S)) : Built m 0 G
  | augment {V : Type} [Fintype V] {G : SimpleGraph V} (two : TwoConn G) (aug : Nonempty (Augmentation G m)) :
      Built m 0 G
  | step {k : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} (before : Built m k G) : Built m (k + 1) G
  | sum {k : ℕ} {V V₀ ι : Type} {U : ι → Type} [Fintype V] [Fintype V₀] [Fintype ι] [∀ i, Fintype (U i)]
      {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {P : ∀ i, SimpleGraph (U i)}
      (central : Built m k G₀) (satellite : ∀ i, Built m 0 (P i))
      (two₀ : TwoConn G₀) (four₀ : 4 ≤ Fintype.card V₀)
      (two : ∀ i, TwoConn (P i)) (four : ∀ i, 4 ≤ Fintype.card (U i))
      (sum : Nonempty (TwoSum G G₀ P)) : Built m (k + 1) G

/-- **Hypothesis, not proved here.** For every `n` there is an `m` such that all 2-connected graphs without a
`K(2, n)` minor are built in `m` rounds of 2-sums from type-I graphs and from augmentations of graphs on at most
`m` vertices. This is what the proof in G. Ding, "Graphs without large K2,n-minors" (arXiv:1702.01355), gives (his
Section 2 and Theorem 5.1). It is not the literal statement of his Theorem 1.5: there the summands need not be
2-connected, nor have four vertices. -/
def DingStructure : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V),
    TwoConn S → ¬ HasModel S (K2 n) → Built m m S

/-- Small `n` add nothing to the hypothesis: it is enough that it holds for arbitrarily large `n`. -/
theorem dingStructure_of_large
    (h : ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V),
      TwoConn S → ¬ HasModel S (K2 n) → Built m m S) : DingStructure := by
  intro n₀
  obtain ⟨n, hn, m, hm⟩ := h n₀
  exact ⟨m, fun V _ _ S hS hK => hm V S hS fun h => hK (h.K2_mono hn)⟩

/-! ### Built graphs have a good order -/

/-- **Built graphs.** A graph built in `r` rounds without a `K(2, t)` minor and without a crossed ladder with
`l` columns as a minor has an order that crosses every bond a bounded number of times. -/
theorem kLe_of_built : ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ (m r l t : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), 2 ≤ l → Built m r G → ¬ HasModel G (XL l) → ¬ HasModel G (K2 t) →
      KLe G (f m r l t) := by
  classical
  obtain ⟨K, hK⟩ := augment_kLe.{0}
  let f : ℕ → ℕ → ℕ → ℕ → ℕ := fun m r l t =>
    Nat.rec (max (levels 2 l + 4) (K m l)) (fun _ x => x + t * x) r
  have fs : ∀ m r l t, f m (r + 1) l t = f m r l t + t * f m r l t := fun _ _ _ _ => rfl
  have f0 : ∀ m r l t, f m 0 l t ≤ f m r l t := fun m r l t => by
    induction r with
    | zero => exact le_rfl
    | succ r ih => rw [fs]; omega
  refine ⟨f, fun m r l t V iV dV G hl hG => ?_⟩
  induction hG with
  | typeOne two three one iso =>
    intro hX _
    obtain ⟨e⟩ := iso
    exact (KLe.of_iso e (typeOne_kLe three one hl fun h => hX ((HasModel.of_iso e).trans h))).mono
      (le_max_left _ _)
  | augment two aug =>
    intro hX _
    exact (hK m l _ hl two.conn aug hX).mono (le_max_right _ _)
  | step before ih =>
    intro hX hT
    refine (ih _ hX hT).mono ?_
    rw [fs]
    omega
  | sum central satellite two₀ four₀ two four sum ih ih' =>
    intro hX hT
    obtain ⟨h⟩ := sum
    have m₀ := twoSum_model₀ h two four
    have mi := fun i => twoSum_model h two₀ two four four₀ i
    have k₀ := ih inferInstance (fun q => hX (m₀.trans q)) fun q => hT (m₀.trans q)
    have ki := fun i => ih' i inferInstance (fun q => hX ((mi i).trans q)) fun q => hT ((mi i).trans q)
    rw [fs]
    exact twoSum_kLe (t := t + 1) h (by omega) two₀ two four (fun q => hT (q.K2_mono (by omega))) k₀
      fun i => (ki i).mono (f0 _ _ _ _)

/-- **Sufficiency, given Ding's structure theorem.** Connected graphs without a `K(2, t)` minor and without a
crossed ladder with `l` columns as a minor have an order that crosses every bond a bounded number of times. -/
theorem kLe_of_ding (D : DingStructure) : ∀ t l : ℕ, 2 ≤ l → ∃ k, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (S : SimpleGraph V), S.Connected → ¬ HasModel S (K2 t) → ¬ HasModel S (XL l) → KLe S k := by
  intro t l hl
  obtain ⟨f, hf⟩ := kLe_of_built
  obtain ⟨m, hm⟩ := D t
  refine ⟨max 2 (f m m l t), fun V _ _ S hS hK hX => ?_⟩
  refine kLe_of_blocks hS (le_max_left _ _) fun X h2 hMod => ?_
  have hK' := fun q => hK (hMod.trans q)
  exact (hf m m l t _ hl (hm _ _ h2 hK') (fun q => hX (hMod.trans q)) hK').mono (le_max_right _ _)

/-! ### The characterization -/

/-- **One tour for every weighting.** Given Ding's structure theorem, the following are equivalent for a class of
connected graphs with at least three vertices: for some constant `c`, every graph of the class has one tour that
is within a factor `c` of every tour, for every weighting; for some `k`, every graph of the class has a tour that
crosses every bond at most `k` times; for some `t` and `l`, no graph of the class has a `K(2, t)` minor or a
crossed ladder with `l` columns as a minor. -/
theorem one_tour_iff (D : DingStructure) (𝒞 : ∀ V : Type, [Fintype V] → SimpleGraph V → Prop)
    (h𝒞 : ∀ (V : Type) [Fintype V] (S : SimpleGraph V), 𝒞 V S → S.Connected ∧ 3 ≤ Fintype.card V) :
    List.TFAE [
      ∃ c : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V), 𝒞 V S →
        ∃ C : Finset (Sym2 V), IsTour C ∧ ∀ M : PseudoMetricSpace V, GraphMetric S M →
          ∀ T : Finset (Sym2 V), IsTour T → @length V M C ≤ c * @length V M T,
      ∃ k : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V), 𝒞 V S →
        ∃ C : Finset (Sym2 V), IsTour C ∧ ∀ A, Bond S A → cross C A ≤ k,
      ∃ t l : ℕ, 2 ≤ l ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V), 𝒞 V S →
        ¬ HasModel S (K2 t) ∧ ¬ HasModel S (XL l)] := by
  tfae_have 1 → 2 := by
    rintro ⟨c, hc⟩
    refine ⟨⌈|c| * 2⌉₊, fun V _ _ S hS => ?_⟩
    obtain ⟨C, hC, h⟩ := hc V S hS
    refine ⟨C, hC, fun A hA => ?_⟩
    obtain ⟨M, hM, hlen, T, hT, hT2⟩ := bond_lower (h𝒞 V S hS).2 hA C
    have h1 := h M hM T hT
    have h0 : 0 ≤ @length V M T := by
      let := M
      exact sum_nonneg fun e _ => len_nonneg e
    have h2 : c * @length V M T ≤ |c| * 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self c) h0).trans (mul_le_mul_of_nonneg_left hT2 (abs_nonneg c))
    rw [hlen] at h1
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)
  tfae_have 2 → 3 := by
    rintro ⟨k, hk⟩
    refine ⟨k + 2, k + 2, by omega, fun V _ _ S hS => ?_⟩
    obtain ⟨C, hC, h⟩ := hk V S hS
    constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨A, hA, hAk⟩ := cross_K2 (by omega) hφ hC
      have := h A hA
      omega
    · rintro ⟨φ, hφ⟩
      obtain ⟨A, hA, hAk⟩ := cross_XL (by omega) hφ hC
      have := h A hA
      omega
  tfae_have 3 → 1 := by
    rintro ⟨t, l, hl, h⟩
    obtain ⟨k, hk⟩ := kLe_of_ding D t l hl
    refine ⟨(k : ℝ) / 2, fun V _ _ S hS => ?_⟩
    obtain ⟨hc, h3⟩ := h𝒞 V S hS
    obtain ⟨hK, hX⟩ := h V S hS
    obtain ⟨C, hC, hb⟩ := (hk V S hc hK hX).tour h3
    exact ⟨C, hC, fun M hM T hT => bond_half hb M hM hT⟩
  tfae_finish

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.dingStructure_of_large
#print axioms TourSuperclass.Universal.kLe_of_built
#print axioms TourSuperclass.Universal.kLe_of_ding
#print axioms TourSuperclass.Universal.one_tour_iff
