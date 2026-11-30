import TourSuperclass.Chvatal

/-!
The stripping lemma of section 3 of `open/tour_blocking/TOUR_BLOCKING.md`.

A Hamiltonian cycle is cut into blocks `(r, p)`: a vertex `r` that stays, followed by a (possibly
empty) path `p` that is deleted.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]

/-- The cyclic list made of the blocks. -/
def flat (it : List (V × List V)) : List V := it.flatMap fun q => q.1 :: q.2

/-- Cost of inserting a path with `j` vertices. -/
def fc (j : ℕ) : ℕ := if j = 0 then 0 else j / 2 + 1

def costs (it : List (V × List V)) : ℕ := (it.map fun q => fc q.2.length).sum

def cnt (it : List (V × List V)) : ℕ := it.countP fun q => !q.2.isEmpty

/-- The vertices that stay. -/
def rs (it : List (V × List V)) : Finset V := (it.map Prod.fst).toFinset

/-- `k` is an inner vertex of the path `p`. -/
def Inside (k : V) (p : List V) : Prop := ∃ A B, A ≠ [] ∧ B ≠ [] ∧ p = A ++ k :: B

/-- A Hamiltonian cycle of `H[S]`. -/
def HamC (H : V → V → Prop) (S : Finset V) (t : List V) : Prop :=
  t.Nodup ∧ t.toFinset = S ∧ Cyc H t

lemma Inside.append {k : V} {p : List V} (h : Inside k p) (X Y : List V) :
    Inside k (X ++ p ++ Y) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  exact ⟨X ++ A, B ++ Y, by simp [hA], by simp [hB], by simp⟩

@[simp] lemma flat_nil : flat ([] : List (V × List V)) = [] := rfl

@[simp] lemma flat_cons (q : V × List V) (it) : flat (q :: it) = q.1 :: q.2 ++ flat it := rfl

@[simp] lemma flat_append (a b : List (V × List V)) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat]

lemma flat_perm (it : List (V × List V)) :
    (flat it).Perm (it.map Prod.fst ++ it.flatMap Prod.snd) := by
  induction it with
  | nil => simp
  | cons q it ih =>
    refine List.perm_iff_count.2 fun z => ?_
    have := List.perm_iff_count.1 ih z
    simp only [flat_cons, List.map_cons, List.flatMap_cons, List.count_append,
      List.count_cons] at this ⊢
    omega

lemma mem_flat {it : List (V × List V)} {x : V} :
    x ∈ flat it ↔ ∃ q ∈ it, x = q.1 ∨ x ∈ q.2 := by
  simp [flat]

/-- The combinatorial part of a state: `b` centres, total cost at most `c`. -/
structure Geo (H : V → V → Prop) (S : Finset V) (it : List (V × List V)) (K : Finset V)
    (b c : ℕ) : Prop where
  nodup : (flat it).Nodup
  mem : ∀ x, x ∈ flat it ↔ x ∈ S
  cyc : Cyc H (flat it)
  cnt : cnt it ≤ b
  cost : costs it ≤ c
  size : #S + b ≤ it.length + 2 * c
  ins : ∀ k ∈ K, ∃ q ∈ it, Inside k q.2
  two : ∀ q ∈ it, q.2 ≠ [] → 2 ≤ q.2.length

variable {S K : Finset V} {it : List (V × List V)} {b c : ℕ}

lemma Geo.rot {it' : List (V × List V)} (g : Geo H S it K b c) (h : Rot it it') :
    Geo H S it' K b c := by
  have hp := h.perm
  have hr : Rot (flat it) (flat it') := by
    obtain ⟨A, B, rfl, rfl⟩ := h
    exact ⟨flat A, flat B, by simp, by simp⟩
  refine ⟨hr.perm.nodup_iff.1 g.nodup, fun x => by rw [← hr.perm.mem_iff]; exact g.mem x,
    hr.cyc g.cyc, ?_, ?_, ?_, fun k hk => ?_, fun q hq => g.two q (hp.mem_iff.2 hq)⟩
  · have := g.cnt; unfold Winding.cnt at this ⊢; rwa [← hp.countP_eq]
  · have := g.cost; unfold costs at this ⊢; rwa [← (hp.map _).sum_eq]
  · rw [← hp.length_eq]; exact g.size
  · obtain ⟨q, hq, h⟩ := g.ins k hk
    exact ⟨q, hp.mem_iff.1 hq, h⟩

lemma rs_rot {it' : List (V × List V)} (h : Rot it it') : rs it' = rs it :=
  List.toFinset_eq_of_perm _ _ (h.perm.symm.map _)

lemma Geo.rs_sub (g : Geo H S it K b c) : rs it ⊆ S := fun x hx => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  exact (g.mem _).1 (mem_flat.2 ⟨q, hq, Or.inl rfl⟩)

lemma Geo.nodup' (g : Geo H S it K b c) :
    (it.map Prod.fst ++ it.flatMap Prod.snd).Nodup := (flat_perm it).nodup_iff.1 g.nodup

lemma Geo.rs_card (g : Geo H S it K b c) : #(rs it) = it.length := by
  rw [rs, List.toFinset_card_of_nodup (List.nodup_append.1 g.nodup').1, List.length_map]

lemma Geo.snd_notMem (g : Geo H S it K b c) {q : V × List V} (hq : q ∈ it) {x : V}
    (hx : x ∈ q.2) : x ∉ rs it := fun h =>
  (List.nodup_append.1 g.nodup').2.2 x (List.mem_toFinset.1 h) x
    (List.mem_flatMap.2 ⟨q, hq, hx⟩) rfl

lemma Geo.K_notMem (g : Geo H S it K b c) {k : V} (hk : k ∈ K) : k ∉ rs it := by
  obtain ⟨q, hq, A, B, _, _, e⟩ := g.ins k hk
  exact g.snd_notMem hq (by simp [e])

lemma Geo.K_sub (g : Geo H S it K b c) : K ⊆ S := fun k hk => by
  obtain ⟨q, hq, A, B, _, _, e⟩ := g.ins k hk
  exact (g.mem k).1 (mem_flat.2 ⟨q, hq, Or.inr (by simp [e])⟩)

/-- The ends of a path are not in the core. -/
lemma Geo.ends (g : Geo H S it K b c) {q : V × List V} (hq : q ∈ it) {x y : V} {m : List V}
    (e : q.2 = x :: (m ++ [y])) : x ∉ K ∧ y ∉ K ∧ x ≠ y := by
  obtain ⟨l, hl⟩ := mem_rot hq
  have g' := g.rot hl
  have hn : (q.1 :: (q.2 ++ flat l)).Nodup := g'.nodup
  obtain ⟨hqn, _, hdis⟩ := List.nodup_append.1 (List.nodup_cons.1 hn).2
  have key : ∀ k ∈ K, k ∈ q.2 → Inside k q.2 := by
    intro k hk hkq
    obtain ⟨q', hq', hin⟩ := g'.ins k hk
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact hin
    · obtain ⟨A, B, _, _, e'⟩ := hin
      exact absurd rfl (hdis k hkq k (mem_flat.2 ⟨q', hq', Or.inr (by simp [e'])⟩))
  refine ⟨fun hx => ?_, fun hy => ?_, ?_⟩
  · obtain ⟨A, B, hA, _, e'⟩ := key x hx (by simp [e])
    cases A with
    | nil => exact hA rfl
    | cons a A =>
      have : x = a := by rw [e] at e'; simp at e'; exact e'.1
      rw [e'] at hqn
      simp [this] at hqn
  · obtain ⟨A, B, _, hB, e'⟩ := key y hy (by simp [e])
    rcases List.eq_nil_or_concat B with rfl | ⟨B', z, rfl⟩
    · exact hB rfl
    · have h1 : (x :: m) ++ [y] = (A ++ y :: B') ++ [z] := by
        rw [e] at e'; simpa using e'
      have : y = z := by simpa using (List.append_inj' h1 rfl).2
      rw [e'] at hqn
      simp [this, List.nodup_append] at hqn
  · rintro rfl
    rw [e] at hqn
    simp at hqn

/-- Absorb the blocks `M` into the path before them. -/
lemma Geo.merge {r₀ : V} {p₀ : List V} {M tail : List (V × List V)} {K' : Finset V} {b' c' : ℕ}
    (g : Geo H S ((r₀, p₀) :: (M ++ tail)) K b c) (hM : 2 ≤ (flat M).length)
    (hK : ∀ k ∈ K', k ∈ K ∨ Inside k (p₀ ++ flat M))
    (hcnt : Winding.cnt tail + 1 ≤ b') (hcost : fc (p₀ ++ flat M).length + costs tail ≤ c')
    (hsize : #S + b' ≤ tail.length + 1 + 2 * c') :
    Geo H S ((r₀, p₀ ++ flat M) :: tail) K' b' c' ∧
      rs ((r₀, p₀ ++ flat M) :: tail) ⊆ rs ((r₀, p₀) :: (M ++ tail)) := by
  have e : flat ((r₀, p₀ ++ flat M) :: tail) = flat ((r₀, p₀) :: (M ++ tail)) := by simp
  refine ⟨⟨e ▸ g.nodup, fun x => by rw [e]; exact g.mem x, e ▸ g.cyc, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ hcnt
    simp only [Winding.cnt, List.countP_cons]
    split_ifs <;> omega
  · simpa [costs] using hcost
  · simpa using hsize
  · intro k hk
    rcases hK k hk with h | h
    · obtain ⟨q, hq, hin⟩ := g.ins k h
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, by simpa using hin.append [] (flat M)⟩
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨X, Y, rfl⟩ := List.append_of_mem hq
        refine ⟨_, List.mem_cons_self, ?_⟩
        have := hin.append (p₀ ++ flat X ++ [q.1]) (flat Y)
        simpa using this
      · exact ⟨q, List.mem_cons_of_mem _ hq, hin⟩
    · exact ⟨_, List.mem_cons_self, h⟩
  · intro q hq hne
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [List.length_append]; omega
    · exact g.two q (by simp [hq]) hne
  · intro x hx
    simp only [rs, List.mem_toFinset, List.map_cons, List.mem_cons, List.map_append,
      List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Lengthen a path at both ends. -/
lemma Geo.block (g : Geo H S it K b c) (h3 : 3 ≤ it.length) {q : V × List V} (hq : q ∈ it)
    (hne : q.2 ≠ []) : ∃ it', Geo H S it' (K ∪ q.2.toFinset) b (c + 1) ∧ rs it' ⊆ rs it := by
  obtain ⟨l, hl⟩ := mem_rot hq
  have hll : it.length = l.length + 1 := by rw [hl.perm.length_eq]; simp
  cases l with
  | nil => simp at hll; omega
  | cons r l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨m, x, rfl⟩
    · simp at hll; omega
    have hr2 : Rot (q :: r :: (m.concat x)) (x :: ([q, r] ++ m)) := ⟨q :: r :: m, [x], by simp, by simp⟩
    have g' := (g.rot hl).rot hr2
    obtain ⟨r₀, p₀⟩ := x
    have hqp : 0 < q.2.length := List.length_pos_iff.2 hne
    have h1 := g'.cnt
    have h2 := g'.cost
    have h3 := g'.size
    simp only [Winding.cnt, costs, List.countP_cons, List.map_cons, List.sum_cons,
      List.length_cons, List.cons_append, List.nil_append] at h1 h2 h3
    have hqe : (!q.2.isEmpty) = true := by simp [hne]
    have := g'.merge (K' := K ∪ q.2.toFinset) (b' := b) (c' := c + 1) (by simp; omega) ?_ ?_ ?_ ?_
    · refine ⟨_, this.1, this.2.trans ?_⟩
      rw [rs_rot hr2, rs_rot hl]
    · intro k hk
      rcases mem_union.1 hk with h | h
      · exact Or.inl h
      · obtain ⟨A, B, e⟩ := List.append_of_mem (List.mem_toFinset.1 h)
        exact Or.inr ⟨p₀ ++ q.1 :: A, B ++ r.1 :: r.2, by simp, by simp, by simp [e]⟩
    · rw [hqe] at h1
      simp only [Winding.cnt, ite_true] at h1 ⊢
      omega
    · simp only [costs, List.length_append, flat_cons, flat_nil, List.length_cons,
        List.append_nil]
      unfold fc at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    · omega

/-- Delete a vertex: it becomes an inner vertex of a path. -/
lemma Geo.touch (g : Geo H S it K b c) (h4 : 4 ≤ it.length) {u : V} (hu : u ∈ S) :
    ∃ it', Geo H S it' (insert u K) (b + 1) (c + 2) ∧ rs it' ⊆ rs it := by
  obtain ⟨q, hq, hqu⟩ := mem_flat.1 ((g.mem u).2 hu)
  by_cases huq : u ∈ q.2
  · obtain ⟨it', g', hsub⟩ := g.block (by omega) hq (List.ne_nil_of_mem huq)
    refine ⟨it', ⟨g'.nodup, g'.mem, g'.cyc, g'.cnt.trans (by omega), g'.cost.trans (by omega), ?_,
      fun k hk => g'.ins k ?_, g'.two⟩, hsub⟩
    · have := g'.size; omega
    · rcases mem_insert.1 hk with rfl | hk
      · exact mem_union_right _ (List.mem_toFinset.2 huq)
      · exact mem_union_left _ hk
  obtain rfl : u = q.1 := hqu.resolve_right huq
  obtain ⟨l, hl⟩ := mem_rot hq
  have hll : it.length = l.length + 1 := by rw [hl.perm.length_eq]; simp
  cases l with
  | nil => simp at hll; omega
  | cons r l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
    · simp at hll; omega
    rcases List.eq_nil_or_concat l' with rfl | ⟨m, x, rfl⟩
    · simp at hll; omega
    have hr2 : Rot (q :: r :: ((m.concat x).concat y)) (x :: ([y, q, r] ++ m)) :=
      ⟨q :: r :: m, [x, y], by simp, by simp⟩
    have g' := (g.rot hl).rot hr2
    obtain ⟨r₀, p₀⟩ := x
    have h1 := g'.cnt
    have h2 := g'.cost
    have h3 := g'.size
    simp only [Winding.cnt, costs, List.countP_cons, List.map_cons, List.sum_cons,
      List.length_cons, List.cons_append, List.nil_append] at h1 h2 h3
    have := g'.merge (K' := insert q.1 K) (b' := b + 1) (c' := c + 2) (by simp; omega) ?_ ?_ ?_ ?_
    · refine ⟨_, this.1, this.2.trans ?_⟩
      rw [rs_rot hr2, rs_rot hl]
    · intro k hk
      rcases mem_insert.1 hk with rfl | h
      · exact Or.inr ⟨p₀ ++ y.1 :: y.2, q.2 ++ r.1 :: r.2, by simp, by simp, by simp⟩
      · exact Or.inl h
    · simp only [Winding.cnt]
      omega
    · simp only [costs, List.length_append, flat_cons, flat_nil, List.length_cons,
        List.append_nil]
      unfold fc at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    · omega

lemma Geo.touchAll {s : ℕ} (hS : 2 * s + 2 ≤ #S) (I : Finset V) (hI : I ⊆ S) :
    ∀ (it : List (V × List V)) (K : Finset V) (b c : ℕ), Geo H S it K b c → c + 2 * #I ≤ s →
      ∃ it', Geo H S it' (K ∪ I) (b + #I) (c + 2 * #I) ∧ rs it' ⊆ rs it := by
  induction I using Finset.induction_on with
  | empty => intro it K b c g _; exact ⟨it, by simpa using g, subset_rfl⟩
  | insert a I ha ih =>
    intro it K b c g hc
    rw [card_insert_of_notMem ha] at hc ⊢
    have := g.size
    obtain ⟨it₁, g₁, h₁⟩ := g.touch (by omega) (hI (mem_insert_self a I))
    obtain ⟨it₂, g₂, h₂⟩ := ih (fun x hx => hI (mem_insert_of_mem hx)) it₁ _ _ _ g₁ (by omega)
    refine ⟨it₂, ?_, h₂.trans h₁⟩
    have e1 : insert a K ∪ I = K ∪ insert a I := by ext z; simp
    have e2 : b + 1 + #I = b + (#I + 1) := by omega
    have e3 : c + 2 + 2 * #I = c + 2 * (#I + 1) := by omega
    rwa [e1, e2, e3] at g₂

lemma mem_arcs_of_split {x : V} {l A B : List V} {y u u' : V}
    (h : x :: l ++ [y] = A ++ u :: u' :: B) : (u, u') ∈ arcs x l y := by
  induction l generalizing x A with
  | nil =>
    cases A with
    | nil => simp at h; simp [arcs, h.1, h.2.1]
    | cons a A =>
      have := congrArg List.length h
      simp at this
      omega
  | cons z l ih =>
    cases A with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      simp [arcs, h.1, h.2.1]
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact List.mem_cons_of_mem _ (ih (A := A) (by simpa using h.2))

lemma Geo.arcs (g : Geo H S it K b c) {q : V × List V} (hq : q ∈ it) {x y : V} {m : List V}
    (e : q.2 = x :: (m ++ [y])) : ∀ a ∈ Winding.arcs x m y, H a.1 a.2 := by
  obtain ⟨l, hl⟩ := mem_rot hq
  have hc : Cyc H (q.1 :: (x :: (m ++ y :: flat l))) := by
    have := (g.rot hl).cyc
    simpa [e] using this
  intro a ha
  refine hc a ?_
  simp only [carcs, Winding.arcs, arcs_append, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl ha)

/-- A path goes into a step, in one of its two directions, at cost `fc`. -/
lemma orient (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    {x y : V} {m : List V} (hxy : x ≠ y) (hH : ∀ a ∈ arcs x m y, H a.1 a.2) :
    ∃ x₁ m₁ y₁, (x₁ = x ∧ y₁ = y ∨ x₁ = y ∧ y₁ = x) ∧
      (x₁ :: (m₁ ++ [y₁])).Perm (x :: (m ++ [y])) ∧ (∀ a ∈ arcs x₁ m₁ y₁, H a.1 a.2) ∧
      ∀ u u', cost d (arcs u (x₁ :: (m₁ ++ [y₁])) u') ≤ d u u' + fc (m.length + 2) * N := by
  have hca : carcs (x :: (m ++ [y])) = arcs x m y ++ [(y, x)] := by
    simp [carcs, arcs_append, arcs]
  have hca' : carcs (y :: (m.reverse ++ [x])) = arcs y m.reverse x ++ [(x, y)] := by
    simp [carcs, arcs_append, arcs]
  obtain ⟨k, hk⟩ := cycle_mod hc (x :: (m ++ [y]))
  obtain ⟨k', hk'⟩ := cycle_mod hc (y :: (m.reverse ++ [x]))
  have hsw := cost_swap hc (L := arcs x m y)
    (fun p hp h => hi p.1 (by have := hH p hp; rwa [← h] at this))
  have hrev : cost d (arcs y m.reverse x) = cost d ((arcs x m y).map Prod.swap) := by
    rw [arcs_reverse]; exact cost_perm d (List.reverse_perm _)
  have hkk : k + k' = m.length + 2 := by
    have h1 := hc.add x y hxy
    rw [hca, cost_append, cost_cons, cost_nil] at hk
    rw [hca', cost_append, cost_cons, cost_nil, hrev] at hk'
    rw [length_arcs] at hsw
    simp only at hk hk'
    have : (k + k') * N = (m.length + 2) * N := by
      simp only [add_mul] at hsw ⊢
      omega
    exact Nat.eq_of_mul_eq_mul_right hN this
  have main : ∀ (x y : V) (m : List V) (k : ℕ), cost d (arcs x m y) + d y x = k * N →
      ∀ u u', cost d (arcs u (x :: (m ++ [y])) u') ≤ d u u' + (k + 1) * N := by
    intro x y m k h u u'
    simp only [arcs, arcs_append, cost_cons, cost_append, cost_nil]
    have h1 := hc.tri u u' x
    have h2 := hc.tri y u' x
    have h3 := hc.tri u x u'
    have h4 := hc.tri y x u'
    simp only [add_mul, one_mul]
    by_cases hx : x = u'
    · subst hx
      have := hc.self x
      omega
    · have := hc.add x u' hx
      omega
  by_cases hle : k ≤ (m.length + 2) / 2
  · refine ⟨x, m, y, Or.inl ⟨rfl, rfl⟩, .refl _, hH, fun u u' => ?_⟩
    refine (main x y m k ?_ u u').trans ?_
    · rw [hca] at hk; simpa using hk
    · have : (k + 1) * N ≤ fc (m.length + 2) * N :=
        Nat.mul_le_mul_right N (by simp [fc]; omega)
      omega
  · refine ⟨y, m.reverse, x, Or.inr ⟨rfl, rfl⟩, ?_, fun a ha => ?_, fun u u' => ?_⟩
    · refine List.perm_iff_count.2 fun z => ?_
      simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]
      ring
    · rw [arcs_reverse, List.mem_reverse] at ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact hs _ _ (hH f hf)
    · refine (main y x m.reverse k' ?_ u u').trans ?_
      · rw [hca'] at hk'; simpa using hk'
      · have : (k' + 1) * N ≤ fc (m.length + 2) * N :=
          Nat.mul_le_mul_right N (by simp [fc]; omega)
        omega

/-- Put the deleted paths into distinct steps of `T`. -/
lemma fill (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    {R : Finset V} {T : List V} (hT : HamC H R T) (h2 : 2 ≤ T.length) :
    ∀ its : List (V × List V), Winding.cnt its ≤ b →
      (∀ q ∈ its, q.2 ≠ [] → ∃ x m y, q.2 = x :: (m ++ [y]) ∧ x ≠ y ∧ x ∉ R ∧ y ∉ R ∧
        (∀ a ∈ arcs x m y, H a.1 a.2) ∧ #(nb H R x) + #(nb H R y) + b ≤ T.length) →
      ∃ t L L', t.Perm (T ++ its.flatMap Prod.snd) ∧ Cyc H t ∧
        cost d (carcs t) ≤ cost d (carcs T) + costs its * N ∧ (carcs t).Perm (L ++ L') ∧
        L.Subperm (carcs T) ∧ L.length + Winding.cnt its = T.length := by
  obtain ⟨hTn, hTS, hTc⟩ := hT
  intro its
  induction its with
  | nil =>
    intro _ _
    exact ⟨T, carcs T, [], by simp, hTc, by simp, by simp, List.Subperm.refl _, by
      simp [Winding.cnt, length_carcs]⟩
  | cons q its ih =>
    intro hcnt hpaths
    obtain ⟨t, L, L', hp, hcyc, hcost, hL, hsub, hlen⟩ := ih
      (by simp only [Winding.cnt, List.countP_cons] at hcnt ⊢; omega)
      fun q' hq' => hpaths q' (List.mem_cons_of_mem _ hq')
    by_cases hq : q.2 = []
    · exact ⟨t, L, L', by simpa [hq] using hp, hcyc, by simpa [costs, hq, fc] using hcost, hL, hsub,
        by simpa [Winding.cnt, List.countP_cons, hq] using hlen⟩
    obtain ⟨x, m, y, e, hxy, hxR, hyR, hH, hfew⟩ := hpaths q List.mem_cons_self hq
    obtain ⟨x₁, m₁, y₁, hor, hperm, hH₁, hcost₁⟩ := orient hc hN hs hi hxy hH
    have hcq : Winding.cnt (q :: its) = Winding.cnt its + 1 := by
      simp [Winding.cnt, hq]
    have hfew₁ : #(nb H R x₁) + #(nb H R y₁) + b ≤ T.length := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hxT : x₁ ∉ T := fun h => by
      have := List.mem_toFinset.2 h
      rw [hTS] at this
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxR this
      · exact hyR this
    have hyT : y₁ ∉ T := fun h => by
      have := List.mem_toFinset.2 h
      rw [hTS] at this
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyR this
      · exact hxR this
    -- a free step
    obtain ⟨⟨u, u'⟩, he, h1, h2'⟩ : ∃ e ∈ L, H e.1 x₁ ∧ H e.2 y₁ := by
      by_contra hno
      push Not at hno
      have hfst : ((carcs T).map Prod.fst).Perm T := by
        cases T with
        | nil => simp [carcs]
        | cons a l => rw [carcs, map_fst_arcs]
      have hsnd : ((carcs T).map Prod.snd).Perm T := by
        cases T with
        | nil => simp [carcs]
        | cons a l => rw [carcs, map_snd_arcs]; exact List.perm_append_singleton a l
      have hTR : ∀ z ∈ T, z ∈ R := fun z hz => hTS ▸ List.mem_toFinset.2 hz
      have c1 : L.countP (fun e => !decide (H e.1 x₁)) ≤ #(nb H R x₁) := by
        refine (hsub.countP_le _).trans ?_
        refine le_trans (le_of_eq ?_) (countP_le_nb hTn hTR hxT hs)
        rw [← hfst.countP_eq, List.countP_map]; rfl
      have c2 : L.countP (fun e => !decide (H e.2 y₁)) ≤ #(nb H R y₁) := by
        refine (hsub.countP_le _).trans ?_
        refine le_trans (le_of_eq ?_) (countP_le_nb hTn hTR hyT hs)
        rw [← hsnd.countP_eq, List.countP_map]; rfl
      have c3 : L.length ≤ L.countP (fun e => !decide (H e.1 x₁)) +
          L.countP (fun e => !decide (H e.2 y₁)) := by
        clear hL hsub hlen c1 c2
        induction L with
        | nil => simp
        | cons a L ihL =>
          have hL := ihL fun e he => hno e (List.mem_cons_of_mem _ he)
          have ha := hno a List.mem_cons_self
          simp only [List.countP_cons, List.length_cons]
          by_cases h1 : H a.1 x₁
          · simp only [h1, ha h1, decide_true, decide_false, Bool.not_true, Bool.not_false,
              ite_true, Bool.false_eq_true, ite_false]
            omega
          · simp only [h1, decide_false, Bool.not_false, ite_true]
            omega
      omega
    have hte : (u, u') ∈ carcs t := hL.mem_iff.2 (List.mem_append_left _ he)
    have htl : 2 ≤ t.length := by rw [hp.length_eq]; simp; omega
    obtain ⟨rest, hrot⟩ := arc_rot htl hte
    have hcr : (carcs t).Perm ((u, u') :: arcs u' rest u) := hrot.carcs
    have hLe := List.perm_cons_erase he
    have hM : (arcs u' rest u).Perm (L.erase (u, u') ++ L') := by
      have : ((u, u') :: arcs u' rest u).Perm ((u, u') :: (L.erase (u, u') ++ L')) :=
        (hcr.symm.trans hL).trans (hLe.append_right L')
      exact this.cons_inv
    let p := x₁ :: (m₁ ++ [y₁])
    have hnew : carcs (u :: (p ++ u' :: rest)) = arcs u p u' ++ arcs u' rest u := by
      simp only [carcs, arcs_append]
    have hLl : (L.erase (u, u')).length + 1 = L.length := by
      rw [hLe.length_eq]; simp
    refine ⟨u :: (p ++ u' :: rest), L.erase (u, u'), L' ++ arcs u p u', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (u :: (p ++ u' :: rest)).Perm (p ++ (u :: u' :: rest)) := by
        refine List.perm_iff_count.2 fun z => ?_
        simp only [List.count_cons, List.count_append]
        ring
      have h2 : (p ++ (u :: u' :: rest)).Perm (q.2 ++ (T ++ its.flatMap Prod.snd)) := by
        rw [e]
        exact hperm.append (hrot.perm.symm.trans hp)
      refine (h1.trans h2).trans (List.perm_iff_count.2 fun z => ?_)
      simp only [List.flatMap_cons, List.count_append]
      ring
    · intro a ha
      rw [hnew, List.mem_append] at ha
      rcases ha with ha | ha
      · have : a = (u, x₁) ∨ a ∈ arcs x₁ m₁ y₁ ∨ a = (y₁, u') := by
          simpa [p, arcs, arcs_append] using ha
        rcases this with rfl | h | rfl
        · exact h1
        · exact hH₁ a h
        · exact hs _ _ h2'
      · exact hcyc a (hcr.mem_iff.2 (List.mem_cons_of_mem _ ha))
    · rw [hnew, cost_append]
      have h3 := hcost₁ u u'
      have h4 := cost_perm d hcr
      rw [cost_cons] at h4
      have h5 : costs (q :: its) = fc (m.length + 2) + costs its := by simp [costs, e]
      rw [h5, add_mul]
      simp only at h4
      show cost d (arcs u (x₁ :: (m₁ ++ [y₁])) u') + _ ≤ _
      omega
    · rw [hnew]
      refine List.perm_iff_count.2 fun z => ?_
      have := List.perm_iff_count.1 hM z
      simp only [List.count_append] at this ⊢
      omega
    · exact (List.erase_sublist).subperm.trans hsub
    · omega

/-- Low sets are small. -/
lemma small {i P s₀ M : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i < P) (hP : 2 * s₀ + 2 ≤ P)
    (hM : M + 2 ≤ s₀ * (s₀ + 1)) (h : 2 * (i : ℤ) * (P - 1 - i) ≤ M + i * (i - 1)) :
    2 * i ≤ s₀ := by
  by_contra hlt
  push Not at hlt
  zify at *
  by_cases hi : (i : ℤ) ≤ s₀
  · have a1 : 2 * (i : ℤ) * (2 * s₀ + 1 - i) ≤ 2 * (i : ℤ) * (P - 1 - i) := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * i - s₀ - 1) (by linarith : (0 : ℤ) ≤ s₀ - i)]
  · have a1 : 2 * (i : ℤ) * i ≤ 2 * (i : ℤ) * (P - 1 - i) := by nlinarith
    nlinarith

/-- **Stripping.** -/
theorem strip (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    {s : ℕ} (hS : 2 * s + 2 ≤ #S)
    (IH : ∀ (R : Finset V) (s₀ : ℕ), #R < #S → 3 ≤ #R → 2 * s₀ ≤ #R →
      mis H R + 2 ≤ s₀ * (s₀ + 1) → (∃ t, HamC H R t) →
      ∃ t, HamC H R t ∧ cost d (carcs t) ≤ s₀ * N) :
    ∀ (s₀ : ℕ) (it : List (V × List V)) (K : Finset V) (b c : ℕ), Geo H S it K b c →
      c + s₀ = s → 1 ≤ b → K.Nonempty → mis H (rs it) + 2 ≤ s₀ * (s₀ + 1) →
      mis H (S \ K) ≤ s₀ * (s₀ + 3) → ∃ t, HamC H S t ∧ cost d (carcs t) ≤ s * N := by
  intro s₀
  induction s₀ using Nat.strong_induction_on with
  | _ s₀ ih =>
  intro it K b c g hcs hb hK hm1 hm2
  have hs0 : 1 ≤ s₀ := by
    rcases Nat.eq_zero_or_pos s₀ with rfl | h
    · simp at hm1
    · exact h
  have hsize := g.size
  have hcard := g.rs_card
  have hRK : rs it ⊆ S \ K := fun x hx =>
    mem_sdiff.2 ⟨g.rs_sub hx, fun h => g.K_notMem h hx⟩
  by_cases hham : ∃ t, HamC H (rs it) t
  swap
  · -- a low set
    obtain ⟨a, ha, z, hz, haz⟩ := one_lt_card.1 (show 1 < #(rs it) by omega)
    obtain ⟨I, hI, h1, h2, h3⟩ := chvatal 0 a z (rs it) (by omega) ha hz haz _ H hs rfl
      (Or.inl rfl) (fun ⟨t, t1, t2, t3, _⟩ => hham ⟨t, t1, t2, t3⟩)
    obtain ⟨n, hn⟩ : ∃ n, #(rs it) = n + 1 + #I := ⟨#(rs it) - 1 - #I, by omega⟩
    have k1 := mis_sdiff hs (c := n) I hI fun x hx => by have := h3 x hx; omega
    have k2 := mis_sdiff hs (c := n) I (hI.trans hRK) fun x hx => by
      have := h3 x hx
      have := nb_mono (H := H) hRK x
      omega
    have hnz : (n : ℤ) = #(rs it) - 1 - #I := by rw [hn]; push_cast; ring
    have hsm : 2 * #I ≤ s₀ := small h1 (by omega) (by omega) hm1 (by
      rw [← hnz]
      have : (0 : ℤ) ≤ mis H (rs it \ I) := Int.natCast_nonneg _
      linarith)
    obtain ⟨it', g', hsub⟩ := Geo.touchAll hS I (hI.trans g.rs_sub) it K b c g (by omega)
    obtain ⟨s₁, rfl⟩ : ∃ s₁, s₀ = s₁ + 2 * #I := ⟨s₀ - 2 * #I, by omega⟩
    have hn2 : 2 * (s₁ + 2 * #I) + 1 + b ≤ n + #I := by omega
    refine ih s₁ (by omega) it' _ _ _ g' (by omega) (by omega)
      (hK.mono subset_union_left) ?_ ?_
    · have h5 : rs it' ⊆ rs it \ I := fun x hx =>
        mem_sdiff.2 ⟨hsub hx, fun h => g'.K_notMem (mem_union_right _ h) hx⟩
      have h6 := mis_mono (H := H) h5
      zify at h6 hm1 hn2 h1 hb ⊢
      have h7 : 2 * (#I : ℤ) * (2 * (s₁ + 2 * #I) + 1 + b - #I) ≤ 2 * (#I : ℤ) * n :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ #I) (by linarith : (0 : ℤ) ≤ b)]
    · have e : S \ (K ∪ I) = (S \ K) \ I := by ext x; simp; tauto
      rw [e]
      zify at hm2 hn2 h1 hb ⊢
      have h7 : 2 * (#I : ℤ) * (2 * (s₁ + 2 * #I) + 1 + b - #I) ≤ 2 * (#I : ℤ) * n :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ #I) (by linarith : (0 : ℤ) ≤ (b : ℤ) - 1),
        mul_nonneg (by linarith : (0 : ℤ) ≤ #I) (by linarith : (0 : ℤ) ≤ (#I : ℤ) - 1)]
  -- every nonempty path has two ends
  have hform : ∀ q ∈ it, q.2 ≠ [] → ∃ x m y, q.2 = x :: (m ++ [y]) := by
    intro q hq hne
    have h2 := g.two q hq hne
    cases hq2 : q.2 with
    | nil => exact absurd hq2 hne
    | cons x l =>
      rcases List.eq_nil_or_concat l with rfl | ⟨m, y, rfl⟩
      · rw [hq2] at h2; simp at h2
      · exact ⟨x, m, y, by simp⟩
  by_cases hbl : ∃ q ∈ it, ∃ x m y, q.2 = x :: (m ++ [y]) ∧
      it.length + 1 ≤ #(nb H (rs it) x) + #(nb H (rs it) y) + b
  · -- a blocked path
    obtain ⟨q, hq, x, m, y, e, hblk⟩ := hbl
    obtain ⟨hxK, hyK, hxy⟩ := g.ends hq e
    obtain ⟨it', g', hsub⟩ := g.block (by omega) hq (by simp [e])
    have hxq : x ∈ q.2 := by simp [e]
    have hyq : y ∈ q.2 := by simp [e]
    have hxS : x ∈ S \ K := mem_sdiff.2 ⟨(g.mem x).1 (mem_flat.2 ⟨q, hq, Or.inr hxq⟩), hxK⟩
    have hyS : y ∈ (S \ K).erase x := mem_erase.2 ⟨hxy.symm,
      mem_sdiff.2 ⟨(g.mem y).1 (mem_flat.2 ⟨q, hq, Or.inr hyq⟩), hyK⟩⟩
    have k1 := mis_erase hs hxS
    have k2 := mis_erase hs hyS
    have k3 := nb_mono (H := H) hRK x
    have k4 : #(nb H (rs it) y) ≤ #(nb H ((S \ K).erase x) y) :=
      nb_mono (fun w hw => mem_erase.2 ⟨by
        rintro rfl; exact g.snd_notMem hq hxq hw, hRK hw⟩) y
    have k5 : mis H (S \ (K ∪ q.2.toFinset)) ≤ mis H (((S \ K).erase x).erase y) := by
      refine mis_mono fun w hw => ?_
      simp only [mem_sdiff, mem_union, List.mem_toFinset, not_or] at hw
      exact mem_erase.2 ⟨fun h => hw.2.2 (h ▸ hyq),
        mem_erase.2 ⟨fun h => hw.2.2 (h ▸ hxq), mem_sdiff.2 ⟨hw.1, hw.2.1⟩⟩⟩
    have k6 : mis H (rs it') ≤ mis H (S \ (K ∪ q.2.toFinset)) :=
      mis_mono fun w hw => mem_sdiff.2 ⟨g'.rs_sub hw, fun h => g'.K_notMem h hw⟩
    obtain ⟨s₁, rfl⟩ : ∃ s₁, s₀ = s₁ + 1 := ⟨s₀ - 1, by omega⟩
    have k7 : mis H (S \ (K ∪ q.2.toFinset)) + 2 ≤ s₁ * (s₁ + 1) := by
      have : mis H (S \ (K ∪ q.2.toFinset)) + 2 * (2 * s₁ + 5) ≤ (s₁ + 1) * (s₁ + 1 + 3) := by
        omega
      nlinarith
    exact ih s₁ (by omega) it' _ _ _ g' (by omega) hb (hK.mono subset_union_left) (by omega)
      (by nlinarith)
  · -- put everything back
    push Not at hbl
    have hlt : #(rs it) < #S := by
      obtain ⟨k, hk⟩ := hK
      exact card_lt_card ((ssubset_iff_of_subset g.rs_sub).2 ⟨k, g.K_sub hk, g.K_notMem hk⟩)
    obtain ⟨T, hT, hTc⟩ := IH (rs it) s₀ hlt (by omega) (by omega) hm1 hham
    have hTl : T.length = it.length := by
      rw [← hcard, ← hT.2.1, List.toFinset_card_of_nodup hT.1]
    obtain ⟨t, _, _, hp, hcyc, hcost, _⟩ := fill (b := b) hc hN hs hi hT (by omega) it g.cnt
      fun q hq hne => by
        obtain ⟨x, m, y, e⟩ := hform q hq hne
        have := hbl q hq x m y e
        exact ⟨x, m, y, e, (g.ends hq e).2.2, g.snd_notMem hq (by simp [e]),
          g.snd_notMem hq (by simp [e]), g.arcs hq e, by omega⟩
    have hTp : T.Perm (it.map Prod.fst) :=
      (List.perm_ext_iff_of_nodup hT.1 (List.nodup_append.1 g.nodup').1).2 fun x => by
        rw [← List.mem_toFinset, hT.2.1, rs, List.mem_toFinset]
    have hpf : t.Perm (flat it) := hp.trans ((hTp.append_right _).trans (flat_perm it).symm)
    refine ⟨t, ⟨hpf.nodup_iff.2 g.nodup, ?_, hcyc⟩, hcost.trans ?_⟩
    · ext x; rw [List.mem_toFinset, hpf.mem_iff, g.mem]
    · have h1 := Nat.mul_le_mul_right N g.cost
      have : s * N = c * N + s₀ * N := by rw [← hcs, add_mul]
      omega

/-- The state in which nothing has been deleted. -/
lemma Geo.start {Q : List V} (hQ : HamC H S Q) :
    Geo H S (Q.map fun x => (x, [])) ∅ 0 0 := by
  have e : flat (Q.map fun x => (x, ([] : List V))) = Q := by
    induction Q with
    | nil => rfl
    | cons x l ih => simp [flat, List.flatMap_map]
  obtain ⟨h1, h2, h3⟩ := hQ
  refine ⟨by rwa [e], fun x => by rw [e, ← h2, List.mem_toFinset], by rwa [e], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Winding.cnt, List.countP_map, Function.comp_def]
  · simp [costs, fc, Function.comp_def]
  · rw [← h2, List.toFinset_card_of_nodup h1]; simp
  · simp
  · intro q hq hne
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hq
    exact absurd rfl hne

/-- Start (A): a set `B` touching enough missing edges. -/
theorem stripA (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    {s : ℕ} (hS : 2 * s + 2 ≤ #S)
    (IH : ∀ (R : Finset V) (s₀ : ℕ), #R < #S → 3 ≤ #R → 2 * s₀ ≤ #R →
      mis H R + 2 ≤ s₀ * (s₀ + 1) → (∃ t, HamC H R t) →
      ∃ t, HamC H R t ∧ cost d (carcs t) ≤ s₀ * N)
    (hQ : ∃ t, HamC H S t) {B : Finset V} (hB : B.Nonempty) (hBS : B ⊆ S) {s₀ : ℕ}
    (hb : s₀ + 2 * #B = s) (hm : mis H (S \ B) + 2 ≤ s₀ * (s₀ + 1)) :
    ∃ t, HamC H S t ∧ cost d (carcs t) ≤ s * N := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨it, g, _⟩ := Geo.touchAll hS B hBS _ _ _ _ (Geo.start hQ) (by omega)
  simp only [empty_union, zero_add] at g
  have h1 : rs it ⊆ S \ B := fun x hx =>
    mem_sdiff.2 ⟨g.rs_sub hx, fun h => g.K_notMem h hx⟩
  have h2 := mis_mono (H := H) h1
  exact strip hc hN hs hi hS IH s₀ it B _ _ g (by omega) (card_pos.2 hB) hB (by omega)
    (by nlinarith)

/-- Start (B): a path `a, v, z` of a Hamiltonian cycle. -/
theorem stripB (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) (hi : ∀ x, ¬ H x x)
    {s : ℕ} (hS : 2 * s + 2 ≤ #S)
    (IH : ∀ (R : Finset V) (s₀ : ℕ), #R < #S → 3 ≤ #R → 2 * s₀ ≤ #R →
      mis H R + 2 ≤ s₀ * (s₀ + 1) → (∃ t, HamC H R t) →
      ∃ t, HamC H R t ∧ cost d (carcs t) ≤ s₀ * N)
    {a v z : V} {l : List V} (hQ : HamC H S (a :: v :: z :: l)) {s₀ : ℕ} (hb : s₀ + 2 = s)
    (hm : mis H (S \ {a, v, z}) + 2 ≤ s₀ * (s₀ + 1)) (hv : mis H (S \ {v}) ≤ s₀ * (s₀ + 3)) :
    ∃ t, HamC H S t ∧ cost d (carcs t) ≤ s * N := by
  have hlen : l.length + 3 = #S := by
    rw [← hQ.2.1, List.toFinset_card_of_nodup hQ.1]; simp
  have g₀ := Geo.start hQ
  rcases List.eq_nil_or_concat l with rfl | ⟨l', w, rfl⟩
  · simp at hlen; omega
  have hr : Rot ((a :: v :: z :: l'.concat w).map fun x => (x, ([] : List V)))
      ((w, []) :: ([(a, []), (v, []), (z, [])] ++ l'.map fun x => (x, []))) :=
    ⟨(a :: v :: z :: l').map fun x => (x, []), [(w, [])], by simp, by simp⟩
  have g₁ := g₀.rot hr
  have hcnt : Winding.cnt (l'.map fun x => (x, ([] : List V))) = 0 := by
    simp [Winding.cnt, List.countP_map, Function.comp_def]
  have hcost : costs (l'.map fun x => (x, ([] : List V))) = 0 := by
    simp [costs, fc, Function.comp_def]
  have hl' : l'.length + 4 = #S := by simp at hlen; omega
  obtain ⟨g, _⟩ := g₁.merge (K' := {v}) (b' := 1) (c' := 2) (by simp)
    (fun k hk => Or.inr (by
      rw [mem_singleton.1 hk]
      exact ⟨[a], [z], by simp, by simp, by simp⟩))
    (by omega) (by rw [hcost]; simp [fc]) (by simp; omega)
  have hsub : rs ((w, [] ++ flat [(a, []), (v, []), (z, [])]) :: l'.map fun x => (x, [])) ⊆
      S \ {a, v, z} := by
    intro x hx
    refine mem_sdiff.2 ⟨g.rs_sub hx, fun h => ?_⟩
    refine g.snd_notMem (List.mem_cons_self) ?_ hx
    simpa using h
  have h2 := mis_mono (H := H) hsub
  exact strip hc hN hs hi hS IH s₀ _ {v} _ _ g (by omega) le_rfl (singleton_nonempty v) (by omega) hv

end TourSuperclass.Winding
