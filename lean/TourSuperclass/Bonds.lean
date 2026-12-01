import TourSuperclass.Universal

/-!
One tour for every weighting (`open/edge_addition/UNIVERSAL.md`): what matters is how often it crosses the
bonds of the graph, the cuts with two connected sides.
-/

open Finset

namespace TourSuperclass

open Winding Added

namespace Universal

set_option linter.unusedSectionVars false

/-- One step inside `A`. -/
def Step {V : Type*} (S : SimpleGraph V) (A : Finset V) (x y : V) : Prop := S.Adj x y ∧ y ∈ A

/-- A cut with two connected sides, joined by an edge. -/
structure Bond {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V) (A : Finset V) : Prop where
  left : ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (Step S A) x y
  right : ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, Relation.ReflTransGen (Step S Aᶜ) x y
  adj : ∃ a ∈ A, ∃ b ∈ Aᶜ, S.Adj a b

open Classical in
/-- How often the tour `C` crosses the cut `A`. -/
noncomputable def cross {V : Type*} (C : Finset (Sym2 V)) (A : Finset V) : ℕ :=
  #{e ∈ C | (∃ u ∈ e, u ∈ A) ∧ ∃ u ∈ e, u ∉ A}

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}

/-- The cut metric of `A`. -/
def side (A : Finset V) (x : V) : Pt := if x ∈ A then (0, 0) else (1, 0)

abbrev cutM (A : Finset V) : PseudoMetricSpace V := pull (side A)

lemma cutM_dist (A : Finset V) (x y : V) :
    (cutM A).dist x y = if (x ∈ A ↔ y ∈ A) then 0 else 1 := by
  rw [pull_dist]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [side, hx, hy, D]

lemma walk_of_steps {A : Finset V} {x y : V} (h : Relation.ReflTransGen (Step S A) x y) (B : Finset V)
    (hx : x ∈ A) (hB : ∀ u ∈ A, ∀ v ∈ A, (u ∈ B ↔ v ∈ B)) :
    y ∈ A ∧ ∃ q : S.Walk x y, (q.darts.map fun d => (cutM B).dist d.fst d.snd).sum = 0 := by
  induction h with
  | refl => exact ⟨hx, .nil, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, q, hq⟩ := ih
    refine ⟨hbc.2, q.concat hbc.1, ?_⟩
    rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.map_append, List.sum_append, hq,
      zero_add, List.map_singleton, List.sum_singleton, cutM_dist, ite_eq_left (hB b hb c hbc.2)]

lemma Bond.graphMetric {A : Finset V} (h : Bond S A) : GraphMetric S (cutM A) := by
  have hA : ∀ u ∈ A, ∀ v ∈ A, (u ∈ A ↔ v ∈ A) := fun u hu v hv => by simp [hu, hv]
  have hAc : ∀ u ∈ Aᶜ, ∀ v ∈ Aᶜ, (u ∈ A ↔ v ∈ A) := fun u hu v hv => by
    rw [mem_compl] at hu hv; simp [hu, hv]
  obtain ⟨a, ha, b, hb, hab⟩ := h.adj
  have hb' : b ∉ A := mem_compl.1 hb
  have e1 : (cutM A).dist a b = 1 := by rw [cutM_dist]; simp [ha, hb']
  have e2 : (cutM A).dist b a = 1 := by rw [cutM_dist]; simp [ha, hb']
  intro x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · obtain ⟨_, q, hq⟩ := walk_of_steps (h.left x hx y hy) A hx hA
    exact ⟨q, by rw [hq, cutM_dist]; simp [hx, hy]⟩
  · obtain ⟨_, q, hq⟩ := walk_of_steps (h.left x hx a ha) A hx hA
    obtain ⟨_, q', hq'⟩ := walk_of_steps (h.right b hb y (mem_compl.2 hy)) A hb hAc
    refine ⟨q.append (.cons hab q'), ?_⟩
    rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, hq, hq', cutM_dist A x y]
    simp only [e1]
    simp [hx, hy]
  · obtain ⟨_, q, hq⟩ := walk_of_steps (h.right x (mem_compl.2 hx) b hb) A (mem_compl.2 hx) hAc
    obtain ⟨_, q', hq'⟩ := walk_of_steps (h.left a ha y hy) A ha hA
    refine ⟨q.append (.cons hab.symm q'), ?_⟩
    rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, hq, hq', cutM_dist A x y]
    simp only [e2]
    simp [hx, hy]
  · obtain ⟨_, q, hq⟩ := walk_of_steps (h.right x (mem_compl.2 hx) y (mem_compl.2 hy)) A (mem_compl.2 hx) hAc
    exact ⟨q, by rw [hq, cutM_dist]; simp [hx, hy]⟩

open Classical in
lemma cut_len (A : Finset V) (e : Sym2 V) :
    @len V (cutM A) e = if (∃ u ∈ e, u ∈ A) ∧ ∃ u ∈ e, u ∉ A then 1 else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    show (cutM A).dist a b = _
    rw [cutM_dist]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]

lemma cut_length (A : Finset V) (C : Finset (Sym2 V)) : @length V (cutM A) C = cross C A := by
  unfold cross
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun e _ => cut_len A e

/-- A tour that crosses the cut twice. -/
lemma exists_two (hV : 3 ≤ Fintype.card V) (A : Finset V) {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ T, IsTour T ∧ @length V (cutM A) T ≤ 2 := by
  letI := cutM A
  have hd : ∀ x y : V, dist x y = if (x ∈ A ↔ y ∈ A) then 0 else 1 := cutM_dist A
  have piece : ∀ (L : List V) (x y : V), (∀ z ∈ L, (z ∈ A ↔ x ∈ A)) →
      cost (fun x y : V => dist x y) (arcs x L y) ≤ 1 := by
    intro L
    induction L with
    | nil =>
      intro x y _
      simp only [arcs, cost_cons, cost_nil, add_zero, hd]
      split_ifs <;> norm_num
    | cons z L ih =>
      intro x y h
      have hz := h z (by simp)
      have := ih z y fun w hw => (h w (List.mem_cons_of_mem _ hw)).trans hz.symm
      simp only [arcs, cost_cons, hd, ite_eq_left hz.symm, zero_add] at this ⊢
      exact this
  let L₁ : List V := univ.toList.filter fun x => x ∈ A ∧ x ≠ a
  let L₂ : List V := univ.toList.filter fun x => x ∉ A ∧ x ≠ b
  have h1 : ∀ x, x ∈ L₁ ↔ x ∈ A ∧ x ≠ a := fun x => by simp [L₁]
  have h2 : ∀ x, x ∈ L₂ ↔ x ∉ A ∧ x ≠ b := fun x => by simp [L₂]
  have hnd : ((a :: L₁) ++ (b :: L₂)).Nodup := by
    refine (List.nodup_cons.2 ⟨fun h => ((h1 _).1 h).2 rfl, (nodup_toList _).filter _⟩).append
      (List.nodup_cons.2 ⟨fun h => ((h2 _).1 h).2 rfl, (nodup_toList _).filter _⟩) ?_
    intro z hz hz'
    have g1 : z ∈ A := by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact ((h1 z).1 hz).1
    have g2 : z ∉ A := by
      rcases List.mem_cons.1 hz' with rfl | hz'
      · exact hb
      · exact ((h2 z).1 hz').1
    exact g2 g1
  have hmem : ∀ x, x ∈ (a :: L₁) ++ (b :: L₂) := by
    intro x
    rw [List.mem_append, List.mem_cons, List.mem_cons, h1, h2]
    by_cases hx : x ∈ A
    · by_cases hxa : x = a
      · exact Or.inl (Or.inl hxa)
      · exact Or.inl (Or.inr ⟨hx, hxa⟩)
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · exact Or.inr (Or.inr ⟨hx, hxb⟩)
  have h3 : 3 ≤ ((a :: L₁) ++ (b :: L₂)).length := by
    have e1 : ((a :: L₁) ++ (b :: L₂)).toFinset = univ :=
      eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem x)
    rw [← List.toFinset_card_of_nodup hnd, e1, card_univ]
    exact hV
  refine ⟨edgeSet (carcs ((a :: L₁) ++ (b :: L₂))), tour_of_list hnd hmem h3, (length_edgeSet _).trans ?_⟩
  show cost _ (arcs a (L₁ ++ b :: L₂) a) ≤ 2
  rw [amid, cost_append]
  have g1 := piece L₁ a b fun z hz => by simp [((h1 z).1 hz).1, ha]
  have g2 := piece L₂ b a fun z hz => by simp [((h2 z).1 hz).1, hb]
  linarith

/-- **Lower bound.** A bond that `C` crosses `k` times gives a weighting for which `C` has length `k`
and some tour has length at most `2`. -/
theorem bond_lower (hV : 3 ≤ Fintype.card V) {A : Finset V} (h : Bond S A) (C : Finset (Sym2 V)) :
    ∃ M : PseudoMetricSpace V, GraphMetric S M ∧ @length V M C = cross C A ∧
      ∃ T, IsTour T ∧ @length V M T ≤ 2 := by
  obtain ⟨a, ha, b, hb, _⟩ := h.adj
  exact ⟨cutM A, h.graphMetric, cut_length A C, exists_two hV A ha (mem_compl.1 hb)⟩

end Basic

/-! ### The upper bound -/

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}

/-- A closed walk in `S` along a tour. -/
lemma closed_walk [M : PseudoMetricSpace V] (hS : GraphMetric S M) {T₀ : Finset (Sym2 V)} (hT : IsTour T₀) :
    ∃ (u : V) (q : S.Walk u u), (∀ x, x ∈ q.support) ∧
      (q.darts.map fun d => dist d.fst d.snd).sum ≤ length T₀ := by
  obtain ⟨n, hn0, f, hn, rfl⟩ := hT
  have hw : ∀ k : ℕ, ∃ q : S.Walk (f 0) (f (k : ZMod n)), (∀ i ≤ k, f (i : ZMod n) ∈ q.support) ∧
      (q.darts.map fun d => dist d.fst d.snd).sum ≤
        ∑ i ∈ range k, dist (f (i : ZMod n)) (f ((i : ZMod n) + 1)) := by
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
        exact add_le_add q2 hr
  obtain ⟨q, q1, q2⟩ := hw n
  refine ⟨f 0, q.copy rfl (by simp), fun x => ?_, ?_⟩
  · rw [SimpleGraph.Walk.support_copy]
    have := q1 (f.symm x).val (ZMod.val_lt _).le
    rwa [ZMod.natCast_val, ZMod.cast_id, Equiv.apply_symm_apply] at this
  · rw [SimpleGraph.Walk.darts_copy, length_tour hn f]
    refine q2.trans (le_of_eq ?_)
    exact sum_nbij' (fun i : ℕ => (i : ZMod n)) ZMod.val (fun _ _ => mem_univ _)
      (fun z _ => mem_range.2 (ZMod.val_lt z))
      (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z)
      (fun _ _ => rfl)

/-- **Upper bound.** A tour that crosses every bond at most `k` times is within a factor `k` of every
tour, for every weighting. -/
theorem bond_upper {k : ℕ} {C : Finset (Sym2 V)} (hk : ∀ A, Bond S A → cross C A ≤ k)
    (M : PseudoMetricSpace V) (hM : GraphMetric S M) {T₀ : Finset (Sym2 V)} (hT₀ : IsTour T₀) :
    @length V M C ≤ k * @length V M T₀ := by
  classical
  letI := M
  obtain ⟨u, p, hp, hpl⟩ := closed_walk hM hT₀
  -- a spanning tree inside the walk
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges}
  have hGS : G ≤ S := by
    intro x y h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    exact p.adj_of_mem_edges h.1
  have hGr : ∀ {x y : V} (q : S.Walk x y), (∀ e ∈ q.edges, e ∈ p.edges) → ∀ z ∈ q.support, G.Reachable x z := by
    intro x y q
    induction q with
    | nil =>
      intro _ z hz
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
    | @cons x w y h q ih =>
      intro hq z hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact SimpleGraph.Reachable.refl _
      · have hxw : G.Adj x w := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨hq _ (by simp), h.ne⟩
        exact hxw.reachable.trans (ih (fun e he => hq e (by simp [he])) z hz)
  have hGc : G.Connected := by
    haveI : Nonempty V := ⟨u⟩
    refine ⟨fun x y => ?_⟩
    exact (hGr p (fun _ h => h) x (hp x)).symm.trans (hGr p (fun _ h => h) y (hp y))
  obtain ⟨R, hRG, hR⟩ := hGc.exists_isTree_le
  -- the cut of an edge of the tree
  let a : Sym2 V → V := fun e => (Quot.out e).1
  let b : Sym2 V → V := fun e => (Quot.out e).2
  have hab : ∀ e, s(a e, b e) = e := fun e => Quot.out_eq e
  let A : Sym2 V → Finset V := fun e => univ.filter fun v => (R.deleteEdges {e}).Reachable (a e) v
  have hA : ∀ e v, v ∈ A e ↔ (R.deleteEdges {e}).Reachable (a e) v := fun e v => by simp [A]
  have hor : ∀ e, ∀ v, (R.deleteEdges {e}).Reachable (a e) v ∨ (R.deleteEdges {e}).Reachable (b e) v := by
    intro e v
    obtain ⟨w⟩ := hR.connected.preconnected (a e) v
    have : ∀ {x y : V} (w : R.Walk x y),
        ((R.deleteEdges {e}).Reachable (a e) x ∨ (R.deleteEdges {e}).Reachable (b e) x) →
        ((R.deleteEdges {e}).Reachable (a e) y ∨ (R.deleteEdges {e}).Reachable (b e) y) := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons x z y h w ih =>
        intro hx
        refine ih ?_
        by_cases hez : s(x, z) = e
        · have : z = a e ∨ z = b e := by
            have hz : z ∈ s(a e, b e) := by rw [hab, ← hez]; exact Sym2.mem_mk_right _ _
            exact Sym2.mem_iff.1 hz
          rcases this with h | h
          · rw [h]; exact Or.inl (SimpleGraph.Reachable.refl _)
          · rw [h]; exact Or.inr (SimpleGraph.Reachable.refl _)
        · have hadj : (R.deleteEdges {e}).Adj x z := by
            rw [SimpleGraph.deleteEdges_adj]; exact ⟨h, by simpa using hez⟩
          exact hx.imp (fun g => g.trans hadj.reachable) fun g => g.trans hadj.reachable
    exact this w (Or.inl (SimpleGraph.Reachable.refl _))
  have hsep : ∀ {x y : V} (q : R.Walk x y), q.IsPath → ∀ e ∈ q.edges, ¬ (x ∈ A e ↔ y ∈ A e) := by
    intro x y q hq e he hiff
    have hreach : (R.deleteEdges {e}).Reachable x y := by
      rw [hA, hA] at hiff
      by_cases hx : (R.deleteEdges {e}).Reachable (a e) x
      · exact hx.symm.trans (hiff.1 hx)
      · have hy : ¬ (R.deleteEdges {e}).Reachable (a e) y := fun h => hx (hiff.2 h)
        exact ((hor e x).resolve_left hx).symm.trans ((hor e y).resolve_left hy)
    obtain ⟨w, hw⟩ := hreach.exists_isPath
    have hle : R.deleteEdges {e} ≤ R := SimpleGraph.deleteEdges_le _
    have huniq := hR.isAcyclic.path_unique ⟨q, hq⟩ ⟨w.mapLe hle, hw.mapLe hle⟩
    have hq' : q = w.mapLe hle := congrArg Subtype.val huniq
    rw [hq', SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have h := w.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at h
    exact h.2 rfl
  have hbond : ∀ e ∈ R.edgeFinset, Bond S (A e) := by
    intro e he
    have hadj : R.Adj (a e) (b e) := by
      rw [SimpleGraph.mem_edgeFinset, ← hab e, SimpleGraph.mem_edgeSet] at he; exact he
    have hRS : ∀ {x y}, (R.deleteEdges {e}).Adj x y → S.Adj x y := fun h =>
      hGS (hRG (SimpleGraph.deleteEdges_le _ h))
    have hb : b e ∉ A e := by
      have := hsep (.cons hadj .nil) (by simp [hadj.ne]) e (by simp [hab])
      intro hb'
      exact this ⟨fun _ => hb', fun _ => (hA e _).2 (SimpleGraph.Reachable.refl _)⟩
    have steps : ∀ (B : Finset V), (∀ x ∈ B, ∀ y, (R.deleteEdges {e}).Adj x y → y ∈ B) →
        ∀ {x y : V}, (R.deleteEdges {e}).Walk x y → x ∈ B → Relation.ReflTransGen (Step S B) x y := by
      intro B hB x y w
      induction w with
      | nil => exact fun _ => Relation.ReflTransGen.refl
      | @cons x z y h w ih =>
        intro hx
        have hz := hB x hx z h
        exact Relation.ReflTransGen.head ⟨hRS h, hz⟩ (ih hz)
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, a e, (hA e _).2 (SimpleGraph.Reachable.refl _), b e,
      mem_compl.2 hb, hGS (hRG hadj)⟩
    · obtain ⟨w⟩ := ((hA e x).1 hx).symm.trans ((hA e y).1 hy)
      exact steps (A e) (fun x hx y h => (hA e y).2 (((hA e x).1 hx).trans h.reachable)) w hx
    · have hx' := mem_compl.1 hx
      have hy' := mem_compl.1 hy
      rw [hA] at hx' hy'
      obtain ⟨w⟩ := ((hor e x).resolve_left hx').symm.trans ((hor e y).resolve_left hy')
      refine steps (A e)ᶜ (fun x hx y h => ?_) w hx
      rw [mem_compl, hA] at hx ⊢
      exact fun h' => hx (h'.trans h.symm.reachable)
  -- distances in the tree
  have hstep : ∀ s : Sym2 V, len s ≤ ∑ e ∈ R.edgeFinset,
      if (∃ u ∈ s, u ∈ A e) ∧ ∃ u ∈ s, u ∉ A e then len e else 0 := by
    intro s
    induction s using Sym2.ind with
    | _ x y =>
      obtain ⟨q, hq⟩ := (hR.connected.preconnected x y).exists_isPath
      have h1 : ∀ {x y : V} (q : R.Walk x y), dist x y ≤ (q.edges.map len).sum := by
        intro x y q
        induction q with
        | nil => simp
        | @cons x z y h q ih =>
          rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, len_mk]
          exact (dist_triangle x z y).trans (add_le_add le_rfl ih)
      rw [len_mk]
      refine (h1 q).trans ?_
      rw [← List.sum_toFinset _ hq.isTrail.edges_nodup]
      have hsub : q.edges.toFinset ⊆ R.edgeFinset := fun e he => by
        rw [SimpleGraph.mem_edgeFinset]
        exact q.edges_subset_edgeSet (List.mem_toFinset.1 he)
      refine le_trans (sum_le_sum (g := fun e => if (∃ u ∈ s(x, y), u ∈ A e) ∧ ∃ u ∈ s(x, y), u ∉ A e
        then len e else 0) fun e he => ?_) (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_)
      · have := hsep q hq e (List.mem_toFinset.1 he)
        rw [ite_eq_left]
        by_cases hx : x ∈ A e
        · by_cases hy : y ∈ A e
          · exact absurd (by simp [hx, hy]) this
          · exact ⟨⟨x, Sym2.mem_mk_left _ _, hx⟩, y, Sym2.mem_mk_right _ _, hy⟩
        · by_cases hy : y ∈ A e
          · exact ⟨⟨y, Sym2.mem_mk_right _ _, hy⟩, x, Sym2.mem_mk_left _ _, hx⟩
          · exact absurd (by simp [hx, hy]) this
      · split_ifs
        · exact len_nonneg e
        · exact le_rfl
  have hRl : ∑ e ∈ R.edgeFinset, len e ≤ length T₀ := by
    have hsub : R.edgeFinset ⊆ p.edges.toFinset := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      have := SimpleGraph.edgeSet_mono hRG he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      exact List.mem_toFinset.2 this.1
    refine (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => len_nonneg e).trans ?_
    have h1 : ∀ L : List (Sym2 V), ∑ e ∈ L.toFinset, len e ≤ (L.map len).sum := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases hx : x ∈ L.toFinset
        · rw [insert_eq_of_mem hx]
          have := len_nonneg x
          linarith
        · rw [sum_insert hx]; linarith
    refine (h1 _).trans (le_trans (le_of_eq ?_) hpl)
    rw [SimpleGraph.Walk.edges, List.map_map]
    rfl
  calc length C = ∑ s ∈ C, len s := rfl
    _ ≤ ∑ s ∈ C, ∑ e ∈ R.edgeFinset, if (∃ u ∈ s, u ∈ A e) ∧ ∃ u ∈ s, u ∉ A e then len e else 0 :=
      sum_le_sum fun s _ => hstep s
    _ = ∑ e ∈ R.edgeFinset, cross C (A e) * len e := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      unfold cross
      congr!
    _ ≤ ∑ e ∈ R.edgeFinset, k * len e := sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk _ (hbond e he)) (len_nonneg e)
    _ = k * ∑ e ∈ R.edgeFinset, len e := (mul_sum _ _ _).symm
    _ ≤ k * length T₀ := mul_le_mul_of_nonneg_left hRl (Nat.cast_nonneg k)

end Upper

/-! ### Minors -/

section Minors

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}

/-- Bonds of a minor are bonds. -/
lemma Model.bond {K : Type*} [Fintype K] [DecidableEq K] {H : SimpleGraph K} {φ : V → K} (h : Model S H φ)
    {A : Finset K} (hA : Bond H A) : Bond S (univ.filter fun x => φ x ∈ A) := by
  have inside : ∀ (B : Finset K) (x y : V), φ x = φ y → φ x ∈ B →
      Relation.ReflTransGen (Step S (univ.filter fun x => φ x ∈ B)) x y := by
    intro B x y hxy hxB
    obtain ⟨q, hq⟩ := h.conn x y hxy
    have : ∀ {x y : V} (q : S.Walk x y), (∀ d ∈ q.darts, φ d.snd ∈ B) →
        Relation.ReflTransGen (Step S (univ.filter fun x => φ x ∈ B)) x y := by
      intro x y q
      induction q with
      | nil => exact fun _ => Relation.ReflTransGen.refl
      | @cons x z y hxz q ih =>
        intro hq
        refine Relation.ReflTransGen.head ⟨hxz, ?_⟩ (ih fun d hd => hq d (by simp [hd]))
        rw [mem_filter]
        exact ⟨mem_univ _, hq ⟨(x, z), hxz⟩ (by simp)⟩
    exact this q fun d hd => by rw [(hq d hd).2]; exact hxB
  have lift : ∀ (B : Finset K) (k l : K), Relation.ReflTransGen (Step H B) k l → k ∈ B →
      ∀ x y, φ x = k → φ y = l →
        Relation.ReflTransGen (Step S (univ.filter fun x => φ x ∈ B)) x y := by
    intro B k l hkl hk
    induction hkl with
    | refl => exact fun x y hx hy => inside B x y (hx.trans hy.symm) (hx ▸ hk)
    | @tail m l hkm hml ih =>
      intro x y hx hy
      obtain ⟨c, d, hc, hd, hcd⟩ := h.adj m l hml.1
      refine (ih x c hx hc).trans (Relation.ReflTransGen.head ⟨hcd, ?_⟩ ?_)
      · rw [mem_filter, hd]; exact ⟨mem_univ _, hml.2⟩
      · exact inside B d y (hd.trans hy.symm) (hd ▸ hml.2)
  have hcomp : (univ.filter fun x => φ x ∈ A)ᶜ = univ.filter fun x => φ x ∈ Aᶜ := by
    ext x; simp
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, ?_⟩
  · have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    exact lift A _ _ (hA.left _ hx' _ hy') hx' x y rfl rfl
  · rw [hcomp] at hx hy ⊢
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    exact lift Aᶜ _ _ (hA.right _ hx' _ hy') hx' x y rfl rfl
  · obtain ⟨k, hk, l, hl, hkl⟩ := hA.adj
    obtain ⟨x, y, hx, hy, hxy⟩ := h.adj k l hkl
    refine ⟨x, mem_filter.2 ⟨mem_univ _, hx ▸ hk⟩, y, ?_, hxy⟩
    rw [hcomp]
    exact mem_filter.2 ⟨mem_univ _, hy ▸ hl⟩

/-- The order in which a tour visits chosen vertices; every cut is crossed at least as often by the tour
as by this order. -/
lemma visit {C : Finset (Sym2 V)} (hC : IsTour C) {I : Type*} [Fintype I] [DecidableEq I] (r : I → V)
    (hr : Function.Injective r) (i₀ : I) : ∃ l : List I, (i₀ :: l).Nodup ∧ (∀ i, i ∈ i₀ :: l) ∧
      ∀ A : Finset V, cost (fun i j : I => if (r i ∈ A ↔ r j ∈ A) then (0 : ℝ) else 1) (arcs i₀ l i₀) ≤ cross C A := by
  classical
  obtain ⟨n, hn0, f, hn, rfl⟩ := hC
  letI : PseudoMetricSpace V := cutM ∅
  set j := f.symm (r i₀) with hj
  have hfj : f j = r i₀ := f.apply_symm_apply _
  have hnd := seg_nodup f j (m := n - 1) (by omega)
  have hlen : (f j :: seg f j (n - 1)).toFinset = univ := by
    rw [← card_eq_iff_eq_univ, List.toFinset_card_of_nodup hnd, ← Fintype.card_congr f, ZMod.card]
    simp [seg]; omega
  -- pull the sequence of vertices back along `r`
  let g : V → Option I := fun v => if h : ∃ i, r i = v then some h.choose else none
  have hg : ∀ i, g (r i) = some i := fun i => by
    have h : ∃ i', r i' = r i := ⟨i, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hr h.choose_spec]
  have hg' : ∀ v i, g v = some i → r i = v := by
    intro v i h
    by_cases hv : ∃ i, r i = v
    · simp only [g, dite_eq_left hv, Option.some.injEq] at h
      rw [← h]; exact hv.choose_spec
    · simp [g, hv] at h
  let l : List I := (seg f j (n - 1)).filterMap g
  have hmap : l.map r = (seg f j (n - 1)).filter fun v => (g v).isSome := by
    show ((seg f j (n - 1)).filterMap g).map r = _
    induction seg f j (n - 1) with
    | nil => rfl
    | cons v L ih =>
      rcases hv : g v with _ | i
      · simp [hv, ih]
      · simp [hv, ih, hg' v i hv]
  have hlnd : l.Nodup := by
    refine List.Nodup.of_map r ?_
    rw [hmap]
    exact (List.nodup_cons.1 hnd).2.filter _
  have hmem : ∀ i, i ∈ i₀ :: l := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]; simp
    · refine List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨r i, ?_, hg i⟩)
      have : r i ∈ f j :: seg f j (n - 1) := by rw [← List.mem_toFinset, hlen]; exact mem_univ _
      rcases List.mem_cons.1 this with h | h
      · exact absurd (hr (h.trans hfj)) hi
      · exact h
  refine ⟨l, List.nodup_cons.2 ⟨fun h => ?_, hlnd⟩, hmem, fun A => ?_⟩
  · obtain ⟨v, hv, hvi⟩ := List.mem_filterMap.1 h
    have := hg' v i₀ hvi
    rw [← this, ← hfj] at hv
    exact (List.nodup_cons.1 hnd).1 hv
  · letI := cutM A
    have e1 : ∀ (L : List I) (x y : I), cost (fun i j : I => if (r i ∈ A ↔ r j ∈ A) then (0 : ℝ) else 1) (arcs x L y) =
        dc (arcs (r x) (L.map r) (r y)) := by
      intro L
      induction L with
      | nil =>
        intro x y
        simp only [arcs, dc, List.map_nil, cost_cons, cost_nil, add_zero]
        exact (cutM_dist A _ _).symm
      | cons z L ih =>
        intro x y
        simp only [arcs, dc, List.map_cons, cost_cons]
        rw [ih z y]
        congr 1
        exact (cutM_dist A _ _).symm
    rw [e1, hmap]
    refine (dc_sublist (List.filter_sublist (l := seg f j (n - 1))) (r i₀) (r i₀)).trans ?_
    have h1 := seg_cost f j (n - 1)
    have e : j + 1 + ((n - 1 : ℕ) : ZMod n) = j := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    have e2 : n - 1 + 1 = n := by omega
    rw [e, e2, hfj, sum_shift, ← length_tour hn f] at h1
    rw [h1]
    exact le_of_eq (cut_length A _)

lemma alternate {I : Type*} (c : I → I → ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    ∀ (l : List I) (x y : I), (x :: l).IsChain (fun i j => c i j = 1) → (l.length : ℝ) ≤ cost c (arcs x l y) := by
  intro l
  induction l with
  | nil => intro x y _; simp [arcs, hc]
  | cons z l ih =>
    intro x y h
    rw [List.isChain_cons_cons] at h
    have := ih z y h.2
    simp only [arcs, cost_cons, List.length_cons, h.1]
    push_cast
    linarith

/-- **`K(2, t)` minors.** Every tour crosses some bond at least `t - 1` times. -/
theorem cross_K2 {t : ℕ} (ht : 2 ≤ t) {φ : V → W t} (h : Model S (K2 t) φ) {C : Finset (Sym2 V)}
    (hC : IsTour C) : ∃ A, Bond S A ∧ t - 1 ≤ cross C A := by
  classical
  haveI : NeZero t := ⟨by omega⟩
  let r : Fin t → V := fun i => (h.surj (leaf i)).choose
  have hrφ : ∀ i, φ (r i) = leaf i := fun i => (h.surj (leaf i)).choose_spec
  have hr : Function.Injective r := fun i j hij => by
    have := congrArg φ hij
    rw [hrφ, hrφ] at this
    exact Sum.inl_injective this
  let i₀ : Fin t := ⟨0, by omega⟩
  obtain ⟨l, l1, l2, l3⟩ := visit hC r hr i₀
  -- alternate along the order
  let A : Finset (W t) := univ.filter fun x => match x with
    | .inl i => (i₀ :: l).idxOf i % 2 = 0
    | .inr b => b = false
  have hAl : ∀ i, leaf i ∈ A ↔ (i₀ :: l).idxOf i % 2 = 0 := fun i => by simp [A]
  have hAf : hub false ∈ A := by simp [A]
  have hAt : hub true ∉ A := by simp [A]
  have hbond : Bond (K2 t) A := by
    have conn : ∀ (B : Finset (W t)) (b : Bool), hub b ∈ B → hub (!b) ∉ B → ∀ x ∈ B, ∀ y ∈ B,
        Relation.ReflTransGen (Step (K2 t) B) x y := by
      intro B b hb hb' x hx y hy
      have toHub : ∀ x ∈ B, Relation.ReflTransGen (Step (K2 t) B) x (hub b) := by
        rintro (i | b') hx
        · exact Relation.ReflTransGen.single ⟨adj_lh i b, hb⟩
        · by_cases hbb : b' = b
          · rw [hbb]
          · have : b' = !b := by cases b <;> cases b' <;> simp_all
            rw [this] at hx; exact absurd hx hb'
      have fromHub : ∀ y ∈ B, Relation.ReflTransGen (Step (K2 t) B) (hub b) y := by
        rintro (i | b') hy
        · exact Relation.ReflTransGen.single ⟨(adj_lh i b).symm, hy⟩
        · by_cases hbb : b' = b
          · rw [hbb]
          · have : b' = !b := by cases b <;> cases b' <;> simp_all
            rw [this] at hy; exact absurd hy hb'
      exact (toHub x hx).trans (fromHub y hy)
    refine ⟨conn A false hAf hAt, conn Aᶜ true (mem_compl.2 hAt) (by simpa using hAf), ?_⟩
    refine ⟨leaf i₀, (hAl i₀).2 (by simp), hub true, mem_compl.2 hAt, adj_lh i₀ true⟩
  refine ⟨_, h.bond hbond, ?_⟩
  have hlen : l.length = t - 1 := by
    have e : (i₀ :: l).toFinset = univ := eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (l2 i)
    have := List.toFinset_card_of_nodup l1
    rw [e, card_univ, Fintype.card_fin, List.length_cons] at this
    omega
  have h1 := l3 (univ.filter fun x => φ x ∈ A)
  have h2 := alternate (fun i j : Fin t => if (r i ∈ univ.filter (fun x => φ x ∈ A) ↔
      r j ∈ univ.filter (fun x => φ x ∈ A)) then (0 : ℝ) else 1)
    (fun i j => by split_ifs <;> norm_num) l i₀ i₀ (by
      rw [List.isChain_iff_getElem]
      intro k hk
      rw [ite_eq_right]
      simp only [mem_filter, mem_univ, true_and, hrφ, hAl]
      rw [l1.idxOf_getElem, l1.idxOf_getElem]
      omega)
  rw [hlen] at h2
  exact_mod_cast h2.trans h1

/-- The crossed ladder with `m` columns. -/
def XL (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj x y := x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> omega⟩

/-- **Crossed ladder minors.** Every tour crosses some bond at least `m` times. -/
theorem cross_XL {m : ℕ} (hm : 2 ≤ m) {φ : V → Fin m × Bool} (h : Model S (XL m) φ) {C : Finset (Sym2 V)}
    (hC : IsTour C) : ∃ A, Bond S A ∧ m ≤ cross C A := by
  classical
  let r : Fin m × Bool → V := fun i => (h.surj i).choose
  have hrφ : ∀ i, φ (r i) = i := fun i => (h.surj i).choose_spec
  have hr : Function.Injective r := fun i j hij => by
    have := congrArg φ hij
    rwa [hrφ, hrφ] at this
  let i₀ : Fin m × Bool := (⟨0, by omega⟩, false)
  obtain ⟨l, l1, l2, l3⟩ := visit hC r hr i₀
  let A : (Fin m → Bool) → Finset (Fin m × Bool) := fun c => univ.filter fun x => x.2 = c x.1
  have hA : ∀ c x, x ∈ A c ↔ x.2 = c x.1 := fun c x => by simp [A]
  have hbond : ∀ c, Bond (XL m) (A c) := by
    intro c
    have path : ∀ (B : Finset (Fin m × Bool)) (c : Fin m → Bool), (∀ x, x ∈ B ↔ x.2 = c x.1) →
        ∀ x ∈ B, ∀ y ∈ B, Relation.ReflTransGen (Step (XL m) B) x y := by
      intro B c hB
      have up : ∀ (k : ℕ) (i j : Fin m), i.val + k = j.val →
          Relation.ReflTransGen (Step (XL m) B) (i, c i) (j, c j) := by
        intro k
        induction k with
        | zero =>
          intro i j hij
          obtain rfl : i = j := Fin.ext (by omega)
          exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro i j hij
          have hj := j.isLt
          refine (ih i ⟨i.val + k, by omega⟩ rfl).tail ⟨Or.inl ?_, (hB _).2 rfl⟩
          show i.val + k + 1 = j.val
          omega
      have down : ∀ (k : ℕ) (i j : Fin m), i.val + k = j.val →
          Relation.ReflTransGen (Step (XL m) B) (j, c j) (i, c i) := by
        intro k
        induction k with
        | zero =>
          intro i j hij
          obtain rfl : i = j := Fin.ext (by omega)
          exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro i j hij
          have hj := j.isLt
          refine Relation.ReflTransGen.head (b := (⟨i.val + k, by omega⟩, c ⟨i.val + k, by omega⟩))
            ⟨Or.inr ?_, (hB _).2 rfl⟩ (ih i ⟨i.val + k, by omega⟩ rfl)
          show i.val + k + 1 = j.val
          omega
      rintro ⟨i, a⟩ hx ⟨j, b⟩ hy
      have hx' := (hB _).1 hx
      have hy' := (hB _).1 hy
      simp only at hx' hy'
      rw [hx', hy']
      rcases le_total i.val j.val with hij | hij
      · exact up (j.val - i.val) i j (by omega)
      · exact down (i.val - j.val) j i (by omega)
    refine ⟨path (A c) c (hA c), path (A c)ᶜ (fun i => !(c i)) (fun x => ?_), ?_⟩
    · rw [mem_compl, hA]
      rcases x with ⟨i, b⟩
      cases b <;> cases hci : c i <;> simp [hci]
    · refine ⟨(⟨0, by omega⟩, c ⟨0, by omega⟩), (hA _ _).2 rfl,
        (⟨1, by omega⟩, !(c ⟨1, by omega⟩)), ?_, Or.inl rfl⟩
      rw [mem_compl, hA]
      cases hc1 : c ⟨1, by omega⟩ <;> simp [hc1]
  -- two different vertices are separated by at least half of the choices
  have hhalf : ∀ x y : Fin m × Bool, x ≠ y →
      2 ^ m ≤ 2 * #{c : Fin m → Bool | ¬ (x ∈ A c ↔ y ∈ A c)} := by
    intro x y hxy
    have htot : #(univ : Finset (Fin m → Bool)) = 2 ^ m := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
      fun c => (x ∈ A c ↔ y ∈ A c)
    rw [htot] at hsplit
    have hle : #{c : Fin m → Bool | (x ∈ A c ↔ y ∈ A c)} ≤ #{c : Fin m → Bool | ¬ (x ∈ A c ↔ y ∈ A c)} := by
      by_cases hcol : x.1 = y.1
      · have : ({c : Fin m → Bool | (x ∈ A c ↔ y ∈ A c)} : Finset _) = ∅ := by
          rw [filter_eq_empty_iff]
          intro c _ hiff
          rw [hA, hA, ← hcol] at hiff
          have hb : x.2 ≠ y.2 := fun hb => hxy (Prod.ext hcol hb)
          cases hx2 : x.2 <;> cases hy2 : y.2 <;> cases hcx : c x.1 <;> simp_all
        rw [this]; simp
      · refine card_le_card_of_injOn (fun c => Function.update c x.1 (!(c x.1))) (fun c hc => ?_) ?_
        · have hc' := (mem_filter.1 (mem_coe.1 hc)).2
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun hiff => ?_⟩)
          rw [hA, hA] at hc' hiff
          rw [Function.update_self, Function.update_of_ne (Ne.symm hcol)] at hiff
          rw [← hc'] at hiff
          cases hx2 : x.2 <;> cases hcx : c x.1 <;> simp_all
        · intro c _ d _ hcd
          funext i
          have := congrFun hcd i
          by_cases hi : i = x.1
          · subst hi
            simp only [Function.update_self] at this
            cases hc : c x.1 <;> cases hd : d x.1 <;> simp_all
          · simpa only [Function.update_of_ne hi] using this
    omega
  let cs : (Fin m → Bool) → Fin m × Bool → Fin m × Bool → ℝ := fun c i j =>
    if (r i ∈ univ.filter (fun x => φ x ∈ A c) ↔ r j ∈ univ.filter (fun x => φ x ∈ A c)) then (0 : ℝ) else 1
  have hcs : ∀ c i j, cs c i j = if (i ∈ A c ↔ j ∈ A c) then 0 else 1 := by
    intro c i j
    simp only [cs, mem_filter, mem_univ, true_and, hrφ]
  have hsum : ∀ i j, i ≠ j → (2 : ℝ) ^ m / 2 ≤ ∑ c, cs c i j := by
    intro i j hij
    have e : ∑ c, cs c i j = #{c : Fin m → Bool | ¬ (i ∈ A c ↔ j ∈ A c)} := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun c _ => ?_
      rw [hcs]
      by_cases hc : (i ∈ A c ↔ j ∈ A c)
      · rw [ite_eq_left hc, ite_eq_right (not_not.2 hc)]
      · rw [ite_eq_right hc, ite_eq_left hc]
    rw [e]
    have : ((2 ^ m : ℕ) : ℝ) ≤ ((2 * #{c : Fin m → Bool | ¬ (i ∈ A c ↔ j ∈ A c)} : ℕ) : ℝ) := by
      exact_mod_cast hhalf i j hij
    push_cast at this
    linarith
  -- add over the steps of the order
  have htotal : ∀ (L : List (Fin m × Bool)) (x y : Fin m × Bool), (x :: L).Nodup →
      (∀ z, z ∈ (x :: L).getLast? → z ≠ y) →
      (L.length + 1) * ((2 : ℝ) ^ m / 2) ≤ ∑ c, cost (cs c) (arcs x L y) := by
    intro L
    induction L with
    | nil =>
      intro x y _ hlast
      simp only [arcs, cost_cons, cost_nil, add_zero, List.length_nil, Nat.cast_zero, zero_add, one_mul]
      exact hsum x y (hlast x (by simp))
    | cons z L ih =>
      intro x y hnd hlast
      simp only [arcs, cost_cons, sum_add_distrib, List.length_cons]
      have h1 := hsum x z fun e => (List.nodup_cons.1 hnd).1 (by rw [e]; simp)
      have h2 := ih z y (List.nodup_cons.1 hnd).2 fun w hw => hlast w (by simpa using hw)
      push_cast
      linarith
  have hlen : l.length + 1 = 2 * m := by
    have e : (i₀ :: l).toFinset = univ := eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (l2 i)
    have := List.toFinset_card_of_nodup l1
    rw [e, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, List.length_cons] at this
    omega
  have hfin := htotal l i₀ i₀ l1 (by
    intro z hz hzi
    subst hzi
    have hl0 : l ≠ [] := by rintro rfl; simp at hlen; omega
    rw [List.getLast?_cons_of_ne_nil hl0] at hz
    exact (List.nodup_cons.1 l1).1 (List.mem_of_getLast? hz))
  by_contra hno
  push Not at hno
  have hlt : ∀ c : Fin m → Bool, cost (cs c) (arcs i₀ l i₀) ≤ (m : ℝ) - 1 := by
    intro c
    have h1 := hno _ (h.bond (hbond c))
    have h2 : (cross C (univ.filter fun x => φ x ∈ A c) : ℝ) + 1 ≤ m := by exact_mod_cast h1
    have h3 := l3 (univ.filter fun x => φ x ∈ A c)
    linarith
  have h4 : ∑ c, cost (cs c) (arcs i₀ l i₀) ≤ ∑ _c : Fin m → Bool, ((m : ℝ) - 1) :=
    sum_le_sum fun c _ => hlt c
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : ((l.length : ℝ) + 1) = 2 * m := by exact_mod_cast hlen
  rw [h5] at hfin
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  push_cast at h4
  nlinarith

/-- **No single good tour, for `K(2, t)` minors.** -/
theorem no_good_tour_K2 {t : ℕ} (ht : 2 ≤ t) (hV : 3 ≤ Fintype.card V) {φ : V → W t}
    (h : Model S (K2 t) φ) {C : Finset (Sym2 V)} (hC : IsTour C) :
    ∃ M : PseudoMetricSpace V, GraphMetric S M ∧ (t : ℝ) - 1 ≤ @length V M C ∧
      ∃ T, IsTour T ∧ @length V M T ≤ 2 := by
  obtain ⟨A, hA, hk⟩ := cross_K2 ht h hC
  obtain ⟨M, h1, h2, h3⟩ := bond_lower hV hA C
  refine ⟨M, h1, ?_, h3⟩
  rw [h2]
  have : ((t - 1 : ℕ) : ℝ) ≤ cross C A := by exact_mod_cast hk
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at this

/-- **No single good tour, for crossed ladder minors.** -/
theorem no_good_tour_XL {m : ℕ} (hm : 2 ≤ m) (hV : 3 ≤ Fintype.card V) {φ : V → Fin m × Bool}
    (h : Model S (XL m) φ) {C : Finset (Sym2 V)} (hC : IsTour C) :
    ∃ M : PseudoMetricSpace V, GraphMetric S M ∧ (m : ℝ) ≤ @length V M C ∧
      ∃ T, IsTour T ∧ @length V M T ≤ 2 := by
  obtain ⟨A, hA, hk⟩ := cross_XL hm h hC
  obtain ⟨M, h1, h2, h3⟩ := bond_lower hV hA C
  refine ⟨M, h1, ?_, h3⟩
  rw [h2]
  exact_mod_cast hk

end Minors

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.bond_lower
#print axioms TourSuperclass.Universal.bond_upper
#print axioms TourSuperclass.Universal.cross_K2
#print axioms TourSuperclass.Universal.cross_XL
#print axioms TourSuperclass.Universal.no_good_tour_K2
#print axioms TourSuperclass.Universal.no_good_tour_XL
