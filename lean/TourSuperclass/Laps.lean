import TourSuperclass.Missing

/-!
Tours that go round the circle at most twice, and the deletion step, for Theorem 3 (forests) of
`open/tour_blocking/TOUR_BLOCKING.md`.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]
  {S : Finset V}

/-! ### Forests -/

/-- The missing edges inside `S` form a forest: every nonempty `T ⊆ S` spans at most `|T| - 1`. -/
def Fo (H : V → V → Prop) [DecidableRel H] (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → mis H T + 2 ≤ 2 * #T

lemma Fo.mono {T : Finset V} (h : Fo H S) (hT : T ⊆ S) : Fo H T :=
  fun U hU hn => h U (hU.trans hT) hn

/-- A forest has a vertex of degree at most one. -/
lemma Fo.low (h : Fo H S) {T : Finset V} (hT : T ⊆ S) (hn : T.Nonempty) :
    ∃ x ∈ T, #(nb H T x) ≤ 1 := by
  by_contra hno
  push Not at hno
  have h1 := h T hT hn
  have h2 : #T * 2 ≤ mis H T := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => hno x hx
  omega

lemma mem_nb {x y : V} : y ∈ nb H S x ↔ y ∈ S ∧ y ≠ x ∧ ¬ H x y := by simp [nb]

lemma two_nb {a b c : V} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) (hba : b ≠ a) (hca : c ≠ a)
    (h1 : ¬ H a b) (h2 : ¬ H a c) : 2 ≤ #(nb H S a) := by
  have : ({b, c} : Finset V) ⊆ nb H S a := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_nb.2 ⟨hb, hba, h1⟩
    · rw [mem_singleton.1 hx]; exact mem_nb.2 ⟨hc, hca, h2⟩
  rw [← card_pair hbc]
  exact card_le_card this

/-- No missing triangle. -/
lemma Fo.tri (h : Fo H S) (hs : ∀ x y, H x y → H y x) {a b c : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : ¬ H a b) (h2 : ¬ H a c) :
    H b c := by
  by_contra h3
  obtain ⟨x, hx, hl⟩ := h.low (T := {a, b, c}) (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by simp)
  simp only [mem_insert, mem_singleton] at hx
  have : 2 ≤ #(nb H {a, b, c} x) := by
    rcases hx with rfl | rfl | rfl
    · exact two_nb (b := b) (c := c) (by simp) (by simp) hbc hab.symm hac.symm h1 h2
    · exact two_nb (b := a) (c := c) (by simp) (by simp) hac hab hbc.symm (fun h => h1 (hs _ _ h)) h3
    · exact two_nb (b := a) (c := b) (by simp) (by simp) hab hac hbc (fun h => h2 (hs _ _ h))
        (fun h => h3 (hs _ _ h))
  omega

/-- No missing 4-cycle. -/
lemma Fo.quad (h : Fo H S) (hs : ∀ x y, H x y → H y x) {a b c e : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (he : e ∈ S) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (h1 : ¬ H a c) (h2 : ¬ H a e) (h3 : ¬ H b c) (h4 : ¬ H b e) : c = e := by
  by_contra hce
  obtain ⟨x, hx, hl⟩ := h.low (T := {a, b, c, e}) (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by simp)
  simp only [mem_insert, mem_singleton] at hx
  have : 2 ≤ #(nb H {a, b, c, e} x) := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact two_nb (b := c) (c := e) (by simp) (by simp) hce hca hea h1 h2
    · exact two_nb (b := c) (c := e) (by simp) (by simp) hce hcb heb h3 h4
    · exact two_nb (b := a) (c := b) (by simp) (by simp) hab hca.symm hcb.symm
        (fun h => h1 (hs _ _ h)) (fun h => h3 (hs _ _ h))
    · exact two_nb (b := a) (c := b) (by simp) (by simp) hab hea.symm heb.symm
        (fun h => h2 (hs _ _ h)) (fun h => h4 (hs _ _ h))
  omega

/-! ### Laps -/

/-- `l` is in circular order from `u`. -/
def Srt (d : V → V → ℕ) (u : V) (l : List V) : Prop := l.Pairwise fun x y => d u x < d u y

lemma Srt.nodup {u : V} {l : List V} (h : Srt d u l) : l.Nodup :=
  List.Pairwise.imp (fun {a b} hab (e : a = b) => by subst e; omega) h

lemma step_of_lt (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u x y : V}
    (h : d u x < d u y) : d u x + d x y = d u y := by
  have hne : x ≠ y := by rintro rfl; omega
  have h1 := hc.tri u x y
  have h2 := hc.add x y hne
  have h3 := hpos y x hne.symm
  omega

/-- One lap: from `x` on in order, and back to `u`. -/
lemma lap (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u : V} :
    ∀ (l : List V) (x : V), Srt d u (x :: l) → u ≠ x →
      cost d (arcs x l u) + d u x = N := by
  intro l
  induction l with
  | nil => intro x _ hx; have := hc.add u x hx; simp [arcs]; omega
  | cons y l ih =>
    intro x hs hx
    have hxy : d u x < d u y := (List.pairwise_cons.1 hs).1 y (by simp)
    have h0 := hc.self u
    have := ih y (List.pairwise_cons.1 hs).2 (by rintro rfl; omega)
    have := step_of_lt hc hpos hxy
    simp only [arcs, cost_cons]
    omega

lemma lap_to (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u b : V} :
    ∀ (l : List V) (x : V), Srt d u (x :: l) → cost d (arcs x l b) + d u x ≤ d u b + N := by
  intro l
  induction l with
  | nil => intro x _; have := hc.tri u x b; simp [arcs]; omega
  | cons y l ih =>
    intro x hs
    have hxy : d u x < d u y := (List.pairwise_cons.1 hs).1 y (by simp)
    have := ih y (List.pairwise_cons.1 hs).2
    have := step_of_lt hc hpos hxy
    simp only [arcs, cost_cons]
    omega

/-- A tour made of two runs goes round at most twice. -/
lemma two_laps (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u : V} {A B : List V}
    (hA : Srt d u A) (hB : Srt d u B) (huA : u ∉ A) (huB : u ∉ B) :
    cost d (carcs (u :: (A ++ B))) ≤ 2 * N := by
  have h0 := hc.self u
  have hA' : Srt d u (u :: A) := List.pairwise_cons.2 ⟨fun a ha => by
    have := hpos u a (by rintro rfl; exact huA ha); omega, hA⟩
  cases B with
  | nil =>
    have := lap_to hc hpos (b := u) A u hA'
    simp only [List.append_nil, carcs]; omega
  | cons b B =>
    have h1 := lap_to hc hpos (b := b) A u hA'
    have h2 := lap hc hpos B b hB (by rintro rfl; exact huB (by simp))
    simp only [carcs, arcs_append, cost_append]
    omega

lemma cyc_iff {x : V} {l : List V} : Cyc H (x :: l) ↔ (x :: l ++ [x]).IsChain H := by
  have : ∀ (l : List V) (x y : V), (∀ p ∈ arcs x l y, H p.1 p.2) ↔ (x :: l ++ [y]).IsChain H := by
    intro l
    induction l with
    | nil => intro x y; simp [arcs]
    | cons z l ih =>
      intro x y
      have := ih z y
      simp only [arcs, List.mem_cons, forall_eq_or_imp, this, List.cons_append,
        List.isChain_cons_cons]
  exact this l x x

lemma exists_sorted (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (u : V) (X : Finset V) :
    ∃ L : List V, Srt d u L ∧ ∀ x, x ∈ L ↔ x ∈ X := by
  let r : V → V → Prop := fun x y => d u x ≤ d u y
  have : Std.Total r := ⟨fun x y => le_total _ _⟩
  have : IsTrans V r := ⟨fun x y z h1 h2 => le_trans h1 h2⟩
  have h1 : (X.toList.insertionSort r).Pairwise r := List.pairwise_insertionSort r _
  have hp := List.perm_insertionSort r X.toList
  have h2 : (X.toList.insertionSort r).Nodup := hp.nodup_iff.2 X.nodup_toList
  refine ⟨X.toList.insertionSort r, ?_, fun x => by rw [hp.mem_iff, mem_toList]⟩
  refine List.Pairwise.imp₂ (fun a b hab hne => ?_) h1 h2
  rcases Nat.lt_or_ge (d u a) (d u b) with h | h
  · exact h
  · exfalso
    have e : d u a = d u b := le_antisymm hab h
    have t := hc.tri u a b
    have := hpos a b hne
    have := hpos b a (Ne.symm hne)
    have := hc.add a b hne
    omega

/-- A cycle that goes round once, rotated to start at `x`, is in order from `x`. -/
lemma tight (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    ∀ (l : List V) (x y : V), (x :: l).Nodup → cost d (arcs x l y) = d x y →
      Srt d x l ∧ ∀ z ∈ l, d x z + d z y = d x y := by
  intro l
  induction l with
  | nil => intro x y _ _; exact ⟨List.Pairwise.nil, by simp⟩
  | cons z l ih =>
    intro x y hn h
    simp only [arcs, cost_cons] at h
    have h1 := le_path hc z l y
    have h2 := hc.tri x z y
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have hxz := hpos x z hn.1.1
    obtain ⟨i1, i2⟩ := ih z y (List.nodup_cons.2 hn.2) (by omega)
    have key : ∀ w ∈ l, d x z + d z w = d x w ∧ d z w + d w y = d z y := fun w hw => by
      have h3 := i2 w hw
      have h4 := hc.tri x z w
      have h5 := hc.tri x w y
      have hxw : x ≠ w := fun e => hn.1.2 (e ▸ hw)
      have h6 := hc.add x w hxw
      have h7 := hpos w x hxw.symm
      refine ⟨?_, h3⟩
      rcases h4 with h4 | h4
      · exact h4
      · have : d x y = d x z + d z y := by omega
        omega
    refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, ?_⟩, fun w hw => ?_⟩
    · have hzw : z ≠ w := fun e => hn.2.1 (e ▸ hw)
      have := hpos z w hzw
      have := (key w hw).1
      omega
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) i1
      have := (key a ha).1
      have := (key b hb).1
      omega
    · rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · have := (key w hw).1
        have := (key w hw).2
        omega

/-- In a cycle that goes round once, the next vertex on the circle is the next one in the cycle. -/
lemma next_arc (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {c : List V} (hn : c.Nodup)
    (hcost : cost d (carcs c) = N) {a b : V} (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b)
    (hmin : ∀ x ∈ c, x ≠ a → d a b ≤ d a x) : (a, b) ∈ carcs c := by
  obtain ⟨l, hr⟩ := mem_rot ha
  have hn' := hr.perm.nodup_iff.1 hn
  rw [cost_perm d hr.carcs] at hcost
  refine hr.carcs.mem_iff.2 ?_
  have hbl : b ∈ l := by
    rcases List.mem_cons.1 (hr.perm.mem_iff.1 hb) with h | h
    · exact absurd h.symm hab
    · exact h
  cases l with
  | nil => simp at hbl
  | cons z l =>
    simp only [carcs, arcs, cost_cons] at hcost
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
    have h1 := hc.add a z hn'.1.1
    have h2 := tight hc hpos l z a (List.nodup_cons.2 hn'.2) (by omega)
    have hz : d a b ≤ d a z := hmin z (hr.perm.mem_iff.2 (by simp)) (Ne.symm hn'.1.1)
    rcases List.mem_cons.1 hbl with rfl | hb'
    · simp [carcs, arcs]
    · exfalso
      have h3 := h2.2 b hb'
      have h4 := hc.add a b hab
      have hzb : z ≠ b := fun e => hn'.2.1 (e ▸ hb')
      have := hpos z b hzb
      omega

/-- A cycle that goes round once is the circular order. -/
lemma one_lap (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u : V} {c : List V}
    (hn : c.Nodup) (hcost : cost d (carcs c) = N) (hu : u ∉ c) (hne : c ≠ []) :
    ∃ L, Srt d u L ∧ c.Perm L ∧ (carcs c).Perm (carcs L) := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image c.toFinset (fun y => d u y)
    (by simpa using hne)
  obtain ⟨l, hr⟩ := mem_rot (List.mem_toFinset.1 hx)
  have hn' := hr.perm.nodup_iff.1 hn
  refine ⟨x :: l, ?_, hr.perm, hr.carcs⟩
  rw [cost_perm d hr.carcs] at hcost
  have hle : ∀ y ∈ l, d u x + d x y = d u y := fun y hy => by
    have h1 := hmin y (List.mem_toFinset.2 (hr.perm.mem_iff.2 (by simp [hy])))
    have hxy : x ≠ y := by
      rintro rfl; exact (List.nodup_cons.1 hn').1 hy
    have h2 := hc.tri u x y
    have h3 := hc.add x y hxy
    have h4 := hpos y x hxy.symm
    omega
  cases l with
  | nil => exact List.pairwise_singleton _ _
  | cons z l =>
    simp only [carcs, arcs, cost_cons] at hcost
    have hn2 := hn'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn2
    have h1 := hc.add x z hn2.1.1
    have h2 := tight hc hpos l z x (List.nodup_cons.2 hn2.2) (by omega)
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, ?_⟩⟩
    · have := hle y hy
      have := hpos x y (by rintro rfl; exact (List.nodup_cons.1 hn').1 hy)
      omega
    · have h3 := h2.2 y hy
      have e1 := hle y (by simp [hy])
      have e2 := hle z (by simp)
      have hxy : x ≠ y := fun e => hn2.1.2 (e ▸ hy)
      have h4 := hc.add x y hxy
      have := hpos z y (fun e => hn2.2.1 (e ▸ hy))
      omega
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h2.1
      have a1 := h2.2 a ha
      have b1 := h2.2 b hb
      have a2 := hle a (by simp [ha])
      have b2 := hle b (by simp [hb])
      have a3 := hc.add x a (fun e => hn2.1.2 (e ▸ ha))
      have b3 := hc.add x b (fun e => hn2.1.2 (e ▸ hb))
      omega

/-! ### Deletion -/

/-- Putting back a deleted vertex. -/
lemma ins1 (hc : Circ N d) (hs : ∀ x y, H x y → H y x) {z : V} (hz : z ∈ S) {T : List V}
    (hT : HamC H (S.erase z) T) (h2 : 2 ≤ T.length) {k : ℕ} (hcost : cost d (carcs T) ≤ k * N)
    {e : V × V} (he : e ∈ carcs T) (h1 : H z e.1) (h3 : H z e.2) :
    ∃ t, HamC H S t ∧ cost d (carcs t) ≤ (k + 1) * N := by
  obtain ⟨hn, hS, hcy⟩ := hT
  obtain ⟨x, x'⟩ := e
  obtain ⟨t, hp, ht, hct⟩ := insert_path hc h2 hcy he (mid := [z])
    (by simpa [arcs] using ⟨hs _ _ h1, h3⟩)
  have hp' : t.Perm (z :: T) := hp
  have hzT : z ∉ T := fun h => by
    have := List.mem_toFinset.2 h
    rw [hS] at this
    exact (mem_erase.1 this).1 rfl
  refine ⟨t, ⟨hp'.nodup_iff.2 (List.nodup_cons.2 ⟨hzT, hn⟩), ?_, ht⟩, ?_⟩
  · rw [List.toFinset_eq_of_perm _ _ hp', List.toFinset_cons, hS, insert_erase hz]
  · simp only [List.length_singleton, one_mul] at hct
    rw [add_mul, one_mul]; omega

/-- `q` is stuck: the circular order without `q` is a tour with no step between neighbours of `q`. -/
def Stuck (H : V → V → Prop) (d : V → V → ℕ) (N : ℕ) (S : Finset V) (q : V) : Prop :=
  ∃ L, HamC H (S.erase q) L ∧ cost d (carcs L) = N ∧ ∀ e ∈ carcs L, ¬ (H q e.1 ∧ H q e.2)

lemma Stuck.half (hs : ∀ x y, H x y → H y x) {q : V} (hq : q ∈ S) (h : Stuck H d N S q) :
    #S ≤ 2 * #(nb H S q) + 1 := by
  obtain ⟨L, ⟨hn, hS, _⟩, _, hno⟩ := h
  have hm : ∀ x, x ∈ L ↔ x ≠ q ∧ x ∈ S := fun x => by rw [← List.mem_toFinset, hS, mem_erase]
  have hcount := count_carcs (t := L) (fun z => decide (H z q)) (fun z => decide (H z q))
    (fun e he => by
      have := hno e he
      simp only [decide_eq_true_eq]
      exact fun h => this ⟨hs _ _ h.1, hs _ _ h.2⟩)
  have c1 := countP_le_nb (H := H) hn (fun z hz => ((hm z).1 hz).2) (fun h => ((hm q).1 h).1 rfl) hs
  have c2 : L.length = L.countP (fun z => decide (H z q)) + L.countP (fun z => !decide (H z q)) := by
    have := List.length_eq_countP_add_countP (fun z => decide (H z q)) (l := L)
    rw [this]; congr 1
  have c3 : L.length + 1 = #S := by
    rw [← List.toFinset_card_of_nodup hn, hS, card_erase_add_one hq]
  omega

/-- Deleting a leaf `z` of the missing forest. -/
lemma del (hc : Circ N d) (hN : 0 < N) (hs : ∀ x y, H x y → H y x) {z : V} (hz : z ∈ S)
    (hl : #(nb H S z) ≤ 1) (hS : 6 ≤ #S) {T : List V} (hT : HamC H (S.erase z) T)
    (hcost : cost d (carcs T) ≤ 2 * N) :
    (∃ t, HamC H S t ∧ cost d (carcs t) ≤ 2 * N) ∨
      ∃ q ∈ S, q ≠ z ∧ ¬ H z q ∧ Stuck H d N S q := by
  have hTl : T.length + 1 = #S := by
    rw [← List.toFinset_card_of_nodup hT.1, hT.2.1, card_erase_add_one hz]
  have hm : ∀ x, x ∈ T ↔ x ≠ z ∧ x ∈ S := fun x => by
    rw [← List.mem_toFinset, hT.2.1, mem_erase]
  have hzT : z ∉ T := fun h => ((hm z).1 h).1 rfl
  have hbad : T.countP (fun x => !decide (H z x)) ≤ 1 := by
    rw [countP_eq hT.1]
    refine le_trans (card_le_card fun x hx => ?_) hl
    simp only [mem_filter, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact mem_nb.2 ⟨((hm x).1 hx.1).2, ((hm x).1 hx.1).1, hx.2⟩
  obtain ⟨k, hk⟩ := cycle_mod hc T
  by_cases hk1 : k ≤ 1
  · left
    have hex : ∃ e ∈ carcs T, H z e.1 ∧ H z e.2 := by
      by_contra hno
      push Not at hno
      have hcount := count_carcs (t := T) (fun x => decide (H z x)) (fun x => decide (H z x))
        (fun e he => by simpa using hno e he)
      have c2 : T.length = T.countP (fun x => decide (H z x)) +
          T.countP (fun x => !decide (H z x)) := by
        have := List.length_eq_countP_add_countP (fun x => decide (H z x)) (l := T)
        rw [this]; congr 1
      omega
    obtain ⟨e, he, h1, h2⟩ := hex
    exact ins1 hc hs hz hT (by omega) (k := 1)
      (by rw [hk]; exact Nat.mul_le_mul_right N hk1) he h1 h2
  obtain rfl : k = 2 := by
    rw [hk] at hcost
    have := Nat.le_of_mul_le_mul_right hcost hN
    omega
  obtain ⟨c, mid, hp, hc2, hcc, hcost', hmid, _⟩ :=
    replace_window hc hN hs hT.1 hT.2.2 hzT hk (by omega) (by omega)
  have hnd : (mid ++ c).Nodup := hp.nodup_iff.2 (List.nodup_cons.2 ⟨hzT, hT.1⟩)
  have hmidS : ∀ x ∈ mid, x ∈ nb H S z := fun x hx => by
    obtain ⟨hne, h0⟩ := hmid x hx
    rcases List.mem_cons.1 (hp.mem_iff.1 (List.mem_append_left c hx)) with h | h
    · exact absurd h hne
    · exact mem_nb.2 ⟨((hm x).1 h).2, hne, h0⟩
  have hl1 : mid.length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup (List.nodup_append.1 hnd).1]
    exact (card_le_card fun x hx => hmidS x (List.mem_toFinset.1 hx)).trans hl
  cases mid with
  | nil =>
    left
    have hp' : c.Perm (z :: T) := by simpa using hp
    refine ⟨c, ⟨hp'.nodup_iff.2 (List.nodup_cons.2 ⟨hzT, hT.1⟩), ?_, hcc⟩, ?_⟩
    · rw [List.toFinset_eq_of_perm _ _ hp', List.toFinset_cons, hT.2.1, insert_erase hz]
    · simp at hcost'; omega
  | cons q m =>
    obtain rfl : m = [] := List.length_eq_zero_iff.1 (by simpa using hl1)
    obtain ⟨hqS, hqz, hq⟩ := mem_nb.1 (hmidS q (by simp))
    have hp' : (q :: c).Perm (z :: T) := by simpa using hp
    have hqn := hp'.nodup_iff.2 (List.nodup_cons.2 ⟨hzT, hT.1⟩)
    have hcH : HamC H (S.erase q) c := by
      refine ⟨(List.nodup_cons.1 hqn).2, ?_, hcc⟩
      ext x
      rw [List.mem_toFinset, mem_erase]
      have h1 : x ∈ q :: c ↔ x ∈ S := by
        rw [hp'.mem_iff, List.mem_cons, hm]
        constructor
        · rintro (rfl | h)
          · exact hz
          · exact h.2
        · intro h
          by_cases hx : x = z
          · exact Or.inl hx
          · exact Or.inr ⟨hx, h⟩
      constructor
      · intro h
        exact ⟨fun e => (List.nodup_cons.1 hqn).1 (e ▸ h), h1.1 (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨h, h'⟩
        exact (List.mem_cons.1 (h1.2 h')).resolve_left h
    have hcN : cost d (carcs c) = N := by
      simp only [List.length_singleton, one_mul] at hcost'; omega
    by_cases hex : ∃ e ∈ carcs c, H q e.1 ∧ H q e.2
    · obtain ⟨e, he, h1, h2⟩ := hex
      exact Or.inl (ins1 hc hs hqS hcH hc2 (k := 1) (by omega) he h1 h2)
    · exact Or.inr ⟨q, hqS, hqz, hq, c, hcH, hcN, fun e he h => hex ⟨e, he, h⟩⟩

end TourSuperclass.Winding
