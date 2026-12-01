import TourSuperclass.Order

/-!
A cyclic order that crosses every bond at most `k` times can be put together from such orders of the blocks
(`open/edge_addition/UNIVERSAL.md`, "Which graphs have one good tour", step (i)).
-/

open Finset

namespace TourSuperclass

open Winding

namespace Universal

/-! ### Composing models -/

/-- A minor of a minor is a minor. -/
theorem Model.trans {V K L : Type*} {S : SimpleGraph V} {H : SimpleGraph K} {J : SimpleGraph L} {φ : V → K}
    {ψ : K → L} (h : Model S H φ) (h' : Model H J ψ) : Model S J (ψ ∘ φ) := by
  have lift : ∀ {k l : K} (q : H.Walk k l) (c : L), (∀ d ∈ q.darts, ψ d.fst = c ∧ ψ d.snd = c) → ψ k = c →
      ∀ x y, φ x = k → φ y = l → ∃ r : S.Walk x y, ∀ d ∈ r.darts, ψ (φ d.fst) = c ∧ ψ (φ d.snd) = c := by
    intro k l q c
    induction q with
    | nil =>
      intro _ hk x y hx hy
      obtain ⟨r, hr⟩ := h.conn x y (hx.trans hy.symm)
      refine ⟨r, fun d hd => ?_⟩
      rw [(hr d hd).1, (hr d hd).2, hx]
      exact ⟨hk, hk⟩
    | @cons k m l hkm q ih =>
      intro hq hk x y hx hy
      rw [SimpleGraph.Walk.darts_cons] at hq
      have hm : ψ m = c := (hq _ (List.mem_cons_self)).2
      obtain ⟨a, b, ha, hb, hab⟩ := h.adj k m hkm
      obtain ⟨r, hr⟩ := h.conn x a (hx.trans ha.symm)
      obtain ⟨r', hr'⟩ := ih (fun d hd => hq d (by simp [hd])) hm b y hb hy
      refine ⟨r.append (.cons hab r'), fun d hd => ?_⟩
      rw [SimpleGraph.Walk.darts_append, List.mem_append, SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · rw [(hr d hd).1, (hr d hd).2, hx]
        exact ⟨hk, hk⟩
      · exact ⟨by rw [ha, hk], by rw [hb, hm]⟩
      · exact hr' d hd
  refine ⟨fun x y hxy => ?_, fun k l hkl => ?_, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := h'.conn (φ x) (φ y) hxy
    exact lift q _ hq rfl x y rfl rfl
  · obtain ⟨a, b, ha, hb, hab⟩ := h'.adj k l hkl
    obtain ⟨x, y, hx, hy, hxy⟩ := h.adj a b hab
    exact ⟨x, y, by simp [hx, ha], by simp [hy, hb], hxy⟩
  · obtain ⟨a, ha⟩ := h'.surj k
    obtain ⟨x, hx⟩ := h.surj a
    exact ⟨x, by simp [hx, ha]⟩

theorem HasModel.trans {V K L : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {S : SimpleGraph V} {H : SimpleGraph K} {J : SimpleGraph L} (h : HasModel S H) (h' : HasModel H J) :
    HasModel S J := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨_, hφ.trans hψ⟩

/-! ### Counting the steps that change sides -/

section Count

variable {V : Type*}

open Classical in
/-- The number of steps in `L` that change sides of `A`. -/
noncomputable def arcChg (L : List (V × V)) (A : Finset V) : ℕ :=
  L.countP fun p => decide ¬ (p.1 ∈ A ↔ p.2 ∈ A)

lemma crossings_eq_arcChg (l : List V) (A : Finset V) : crossings l A = arcChg (carcs l) A := rfl

open Classical in
/-- Whether `x` and `y` are on different sides of `A`. -/
noncomputable def sideDif (A : Finset V) (x y : V) : ℕ := if (x ∈ A ↔ y ∈ A) then 0 else 1

open Classical in
lemma sideDif_congr {W : Type*} {A : Finset V} {B : Finset W} {x y : V} {x' y' : W} (hx : x ∈ A ↔ x' ∈ B)
    (hy : y ∈ A ↔ y' ∈ B) : sideDif A x y = sideDif B x' y' := by
  unfold sideDif
  exact if_congr (by rw [hx, hy]) rfl rfl

lemma sideDif_same {A : Finset V} {x y : V} (h : x ∈ A ↔ y ∈ A) : sideDif A x y = 0 := ite_eq_left h

open Classical in
lemma arcChg_cons (x y : V) (L : List (V × V)) (A : Finset V) :
    arcChg ((x, y) :: L) A = arcChg L A + sideDif A x y := by
  unfold arcChg sideDif
  rw [List.countP_cons]
  by_cases h : (x ∈ A ↔ y ∈ A) <;> simp [h]

lemma arcChg_nil (A : Finset V) : arcChg ([] : List (V × V)) A = 0 := rfl

/-- A stretch on the side of its start does not count. -/
lemma arcChg_start (A : Finset V) (q p : List V) (x y : V) (h : ∀ z ∈ q, (z ∈ A ↔ x ∈ A)) :
    arcChg (arcs x (q ++ p) y) A = arcChg (arcs x p y) A := by
  induction q generalizing x with
  | nil => rfl
  | cons z q ih =>
    have hz := h z (by simp)
    rw [List.cons_append, arcs, arcChg_cons, ih z fun w hw => (h w (by simp [hw])).trans hz.symm]
    rw [sideDif_same hz.symm, add_zero]
    cases p with
    | nil => simp only [arcs, arcChg_cons, arcChg_nil, sideDif_congr hz Iff.rfl]
    | cons w p => simp only [arcs, arcChg_cons, sideDif_congr hz Iff.rfl]

/-- A stretch on the side of its end does not count. -/
lemma arcChg_end (A : Finset V) (q p : List V) (x y : V) (h : ∀ z ∈ p, (z ∈ A ↔ y ∈ A)) :
    arcChg (arcs x (q ++ p) y) A = arcChg (arcs x q y) A := by
  induction q generalizing x with
  | nil =>
    cases p with
    | nil => rfl
    | cons w p =>
      have hw := h w (by simp)
      have := arcChg_start A p [] w y fun z hz => (h z (by simp [hz])).trans hw.symm
      rw [List.append_nil] at this
      simp only [List.nil_append, arcs, arcChg_cons, this, arcChg_nil, sideDif_same hw, sideDif_congr (Iff.refl (x ∈
        A)) hw, zero_add]
  | cons z q ih => rw [List.cons_append, arcs, arcChg_cons, ih z, arcs, arcChg_cons]

/-- Only the sides of the vertices in the list matter. -/
lemma arcChg_congr {W : Type*} (f : V → W) (A : Finset V) (B : Finset W) (q : List V) (x y : V)
    (hx : x ∈ A ↔ f x ∈ B) (hy : y ∈ A ↔ f y ∈ B) (h : ∀ z ∈ q, (z ∈ A ↔ f z ∈ B)) :
    arcChg (arcs x q y) A = arcChg (arcs (f x) (q.map f) (f y)) B := by
  induction q generalizing x with
  | nil => simp only [List.map_nil, arcs, arcChg_cons, arcChg_nil, sideDif_congr hx hy]
  | cons z q ih =>
    have hz := h z (by simp)
    rw [arcs, arcChg_cons, List.map_cons, arcs, arcChg_cons, ih z hz fun w hw => h w (by simp [hw]),
      sideDif_congr hx hz]

lemma crossings_congr {W : Type*} (f : V → W) (A : Finset V) (B : Finset W) (l : List V)
    (h : ∀ z ∈ l, (z ∈ A ↔ f z ∈ B)) : crossings l A = crossings (l.map f) B := by
  cases l with
  | nil => rfl
  | cons x l => exact arcChg_congr f A B l x x (h x (by simp)) (h x (by simp)) fun z hz => h z (by simp [hz])

lemma crossings_le_length (l : List V) (A : Finset V) : crossings l A ≤ l.length := by
  classical
  cases l with
  | nil => simp [crossings, carcs]
  | cons x l =>
    refine (List.countP_le_length).trans ?_
    rw [← List.length_map (f := Prod.fst), carcs, map_fst_arcs]

/-- A cyclic order that starts at `v`. -/
lemma exists_start {l : List V} (hl : l.Nodup) {v : V} (hv : v ∈ l) : ∃ p : List V, (v :: p).Nodup ∧
    (∀ x, x ∈ v :: p ↔ x ∈ l) ∧ ∀ A, crossings (v :: p) A = crossings l A := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
  have hp : (v :: (b ++ a)).Perm (a ++ v :: b) := by
    rw [← List.cons_append]
    exact List.perm_append_comm
  refine ⟨b ++ a, hp.nodup_iff.2 hl, fun x => hp.mem_iff, fun A => ?_⟩
  cases a with
  | nil => simp
  | cons x a =>
    rw [crossings_eq_arcChg, crossings_eq_arcChg, carcs, arcs_append, List.cons_append, carcs, arcs_append]
    unfold arcChg
    rw [List.countP_append, List.countP_append, add_comm]

end Count

/-! ### Connected sets of vertices -/

section Sets

variable {V : Type*} [DecidableEq V] {S : SimpleGraph V}

/-- `X` is connected. -/
def Joined (S : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (Step S X) x y

omit [DecidableEq V] in
lemma Step.mono {X Y : Finset V} (h : X ⊆ Y) {x y : V} (hs : Relation.ReflTransGen (Step S X) x y) :
    Relation.ReflTransGen (Step S Y) x y := by
  induction hs with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, h hbc.2⟩

omit [DecidableEq V] in
lemma Step.rev {X : Finset V} {x y : V} (hs : Relation.ReflTransGen (Step S X) x y) (hx : x ∈ X) :
    y ∈ X ∧ Relation.ReflTransGen (Step S X) y x := by
  induction hs with
  | refl => exact ⟨hx, .refl⟩
  | tail _ hbc ih => exact ⟨hbc.2, .head ⟨hbc.1.symm, ih.1⟩ ih.2⟩

/-- The parts `C` and `D` of `X` are joined only through `v`. -/
structure Cut (S : SimpleGraph V) (X C D : Finset V) (v : V) : Prop where
  eq : X = insert v (C ∪ D)
  vC : v ∉ C
  vD : v ∉ D
  disj : Disjoint C D
  no : ∀ c ∈ C, ∀ d ∈ D, ¬ S.Adj c d

lemma Cut.swap {X C D : Finset V} {v : V} (h : Cut S X C D v) : Cut S X D C v :=
  ⟨by rw [h.eq, union_comm], h.vD, h.vC, h.disj.symm, fun d hd c hc hdc => h.no c hc d hd hdc.symm⟩

lemma Cut.mem {X C D : Finset V} {v : V} (h : Cut S X C D v) (x : V) :
    x ∈ X ↔ x = v ∨ x ∈ C ∨ x ∈ D := by rw [h.eq]; simp

lemma Cut.joined {X C D : Finset V} {v : V} (h : Cut S X C D v) (hX : Joined S X) : Joined S (insert v C) := by
  have hv : v ∈ X := (h.mem v).2 (Or.inl rfl)
  have key : ∀ x, x ∈ insert v C → Relation.ReflTransGen (Step S (insert v C)) x v := by
    intro x hx
    have := hX x ((h.mem x).2 (by rcases mem_insert.1 hx with h | h <;> simp [h])) v hv
    induction this using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a c hac _ ih =>
      rcases mem_insert.1 hx with rfl | ha
      · exact .refl
      · rcases (h.mem c).1 hac.2 with hc | hc | hc
        · have : c ∈ insert v C := by simp [hc]
          exact .head ⟨hac.1, this⟩ (ih this)
        · have : c ∈ insert v C := by simp [hc]
          exact .head ⟨hac.1, this⟩ (ih this)
        · exact absurd hac.1 (h.no a ha c hc)
  intro x hx y hy
  exact (key x hx).trans (Step.rev (key y hy) hy).2

/-- What a connected part of `X` has in `C` with `v` is connected. -/
lemma Cut.part {X C D : Finset V} {v : V} (h : Cut S X C D v) {B : Finset V} (hBX : B ⊆ X) (hB : Joined S B) :
    Joined S (B ∩ insert v C) := by
  let f : V → V := fun x => if x ∈ insert v C then x else v
  have f1 : ∀ x, x ∈ insert v C → f x = x := fun x hx => ite_eq_left hx
  have f2 : ∀ x, x ∉ insert v C → f x = v := fun x hx => ite_eq_right hx
  have hD : ∀ x ∈ B, x ∉ insert v C → x ∈ D := fun x hx hn => by
    rw [mem_insert, not_or] at hn
    rcases (h.mem x).1 (hBX hx) with g | g | g
    · exact absurd g hn.1
    · exact absurd g hn.2
    · exact g
  have key : ∀ x y, x ∈ B → Relation.ReflTransGen (Step S B) x y →
      Relation.ReflTransGen (Step S (B ∩ insert v C)) (f x) (f y) := by
    intro x y hx hxy
    induction hxy with
    | refl => exact .refl
    | @tail b c hxb hbc ih =>
      have hb : b ∈ B := (Step.rev hxb hx).1
      by_cases gb : b ∈ insert v C <;> by_cases gc : c ∈ insert v C
      · rw [f1 b gb] at ih
        rw [f1 c gc]
        exact ih.tail ⟨hbc.1, mem_inter.2 ⟨hbc.2, gc⟩⟩
      · have : b = v := (mem_insert.1 gb).resolve_right fun hbC => h.no b hbC c (hD c hbc.2 gc) hbc.1
        rw [f1 b gb, this] at ih
        rw [f2 c gc]
        exact ih
      · have : c = v := (mem_insert.1 gc).resolve_right fun hcC => h.no c hcC b (hD b hb gb) hbc.1.symm
        rw [f2 b gb] at ih
        rw [f1 c gc, this]
        exact ih
      · rw [f2 b gb] at ih
        rw [f2 c gc]
        exact ih
  intro x hx y hy
  rw [mem_inter] at hx hy
  have := key x y hx.1 (hB x hx.1 y hy.1)
  rwa [f1 x hx.2, f1 y hy.2] at this

/-- A bond of the part of `S` on `X`. -/
structure RBond (S : SimpleGraph V) (X A : Finset V) : Prop where
  sub : A ⊆ X
  left : Joined S A
  right : Joined S (X \ A)
  adj : ∃ a ∈ A, ∃ b ∈ X \ A, S.Adj a b

/-- If `D` is on the side of `v`, the bond is one of `C` with `v`. -/
lemma Cut.bond {X C D : Finset V} {v : V} (h : Cut S X C D v) {A : Finset V} (hA : RBond S X A)
    (hD : ∀ d ∈ D, (d ∈ A ↔ v ∈ A)) : RBond S (insert v C) (A ∩ insert v C) := by
  have hsub : insert v C ⊆ X := fun x hx => (h.mem x).2 (by rcases mem_insert.1 hx with h | h <;> simp [h])
  have e : insert v C \ (A ∩ insert v C) = (X \ A) ∩ insert v C := by
    ext x
    have := @hsub x
    simp only [mem_sdiff, mem_inter]
    tauto
  refine ⟨inter_subset_right, h.part hA.sub hA.left, ?_, ?_⟩
  · rw [e]
    exact h.part sdiff_subset hA.right
  · obtain ⟨a, ha, b, hb, hab⟩ := hA.adj
    obtain ⟨hbX, hbA⟩ := mem_sdiff.1 hb
    have hab' : a ∈ insert v C ∧ b ∈ insert v C := by
      rw [mem_insert, mem_insert]
      rcases (h.mem a).1 (hA.sub ha) with ga | ga | ga <;> rcases (h.mem b).1 hbX with gb | gb | gb
      · exact ⟨Or.inl ga, Or.inl gb⟩
      · exact ⟨Or.inl ga, Or.inr gb⟩
      · exact absurd ((hD b gb).2 (ga ▸ ha)) hbA
      · exact ⟨Or.inr ga, Or.inl gb⟩
      · exact ⟨Or.inr ga, Or.inr gb⟩
      · exact absurd hab (h.no a ga b gb)
      · exact absurd (gb ▸ (hD a ga).1 ha) hbA
      · exact absurd hab.symm (h.no b gb a ga)
      · exact absurd ((hD b gb).2 ((hD a ga).1 ha)) hbA
    refine ⟨a, mem_inter.2 ⟨ha, hab'.1⟩, b, ?_, hab⟩
    rw [e]
    exact mem_inter.2 ⟨hb, hab'.2⟩

/-- A connected set with members in both parts contains `v`. -/
lemma Cut.through {X C D : Finset V} {v : V} (h : Cut S X C D v) {B : Finset V} (hBX : B ⊆ X) (hB : Joined S B)
    {c d : V} (hc : c ∈ C) (hcB : c ∈ B) (hd : d ∈ D) (hdB : d ∈ B) : v ∈ B := by
  by_contra hv
  have key : ∀ y, Relation.ReflTransGen (Step S B) c y → y ∈ C := by
    intro y hy
    induction hy with
    | refl => exact hc
    | @tail b z _ hbz ih =>
      rcases (h.mem z).1 (hBX hbz.2) with g | g | g
      · exact absurd (g ▸ hbz.2) hv
      · exact g
      · exact absurd hbz.1 (h.no b ih z g)
  exact disjoint_left.1 h.disj (key d (hB c hcB d hdB)) hd

/-- A bond has one of the parts on the side of `v`. -/
lemma Cut.one {X C D : Finset V} {v : V} (h : Cut S X C D v) {A : Finset V} (hA : RBond S X A) :
    (∀ c ∈ C, (c ∈ A ↔ v ∈ A)) ∨ ∀ d ∈ D, (d ∈ A ↔ v ∈ A) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  have hcX : c ∈ X := (h.mem c).2 (Or.inr (Or.inl hc))
  have hdX : d ∈ X := (h.mem d).2 (Or.inr (Or.inr hd))
  by_cases hv : v ∈ A
  · have := h.through sdiff_subset hA.right hc (mem_sdiff.2 ⟨hcX, by tauto⟩) hd (mem_sdiff.2 ⟨hdX, by tauto⟩)
    exact (mem_sdiff.1 this).2 hv
  · exact hv (h.through hA.sub hA.left hc (by tauto) hd (by tauto))

/-- Some cyclic order of `X` crosses every bond of `X` at most `k` times. -/
def ROrd (S : SimpleGraph V) (X : Finset V) (k : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ X) ∧ ∀ A, RBond S X A → crossings l A ≤ k

/-- Orders of two parts that share only `v` combine. -/
lemma Cut.glue {X C D : Finset V} {v : V} (h : Cut S X C D v) {k : ℕ} (hC : ROrd S (insert v C) k)
    (hD : ROrd S (insert v D) k) : ROrd S X k := by
  have start : ∀ {E : Finset V}, v ∉ E → ROrd S (insert v E) k → ∃ p : List V, p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ E) ∧
      ∀ A, RBond S (insert v E) A → arcChg (arcs v p v) A ≤ k := by
    intro E hvE ⟨l, l1, l2, l3⟩
    obtain ⟨p, p1, p2, p3⟩ := exists_start l1 ((l2 v).2 (mem_insert_self v E))
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 p1
    refine ⟨p, n2, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun A hA => (p3 A).trans_le (l3 A hA)⟩
    · refine (mem_insert.1 ((l2 x).1 ((p2 x).1 (by simp [hx])))).resolve_left ?_
      rintro rfl
      exact n1 hx
    · refine (List.mem_cons.1 ((p2 x).2 ((l2 x).2 (mem_insert_of_mem hx)))).resolve_left ?_
      rintro rfl
      exact hvE hx
  have rest : ∀ (E A : Finset V) (p : List V), (∀ x, x ∈ p ↔ x ∈ E) →
      arcChg (arcs v p v) A = arcChg (arcs v p v) (A ∩ insert v E) := by
    intro E A p hp
    have := arcChg_congr id A (A ∩ insert v E) p v v (by simp) (by simp) fun z hz => by simp [(hp z).1 hz]
    simpa using this
  obtain ⟨p, p1, p2, p3⟩ := start h.vC hC
  obtain ⟨q, q1, q2, q3⟩ := start h.vD hD
  refine ⟨v :: (q ++ p), List.nodup_cons.2 ⟨?_, q1.append p1 ?_⟩, fun x => ?_, fun A hA => ?_⟩
  · rw [List.mem_append, q2, p2]
    exact fun hh => hh.elim h.vD h.vC
  · intro z hz hz'
    exact disjoint_left.1 h.disj ((p2 z).1 hz') ((q2 z).1 hz)
  · rw [List.mem_cons, List.mem_append, q2, p2, h.mem]
    tauto
  · rw [crossings_eq_arcChg, carcs]
    rcases h.one hA with g | g
    · rw [arcChg_end A q p v v fun z hz => g z ((p2 z).1 hz), rest D A q q2]
      exact q3 _ (h.swap.bond hA g)
    · rw [arcChg_start A q p v v fun z hz => g z ((q2 z).1 hz), rest C A p p2]
      exact p3 _ (h.bond hA g)

/-- If `X` without `v` is not connected, there is a cut. -/
lemma exists_cut {X : Finset V} {v : V} (hv : v ∈ X) (hn : ¬ Joined S (X.erase v)) :
    ∃ C D, Cut S X C D v ∧ C.Nonempty ∧ D.Nonempty := by
  classical
  unfold Joined at hn
  push Not at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  let C := (X.erase v).filter fun x => Relation.ReflTransGen (Step S (X.erase v)) a x
  have hC : ∀ x, x ∈ C ↔ x ∈ X.erase v ∧ Relation.ReflTransGen (Step S (X.erase v)) a x := fun x => by simp [C]
  refine ⟨C, X.erase v \ C, ⟨?_, ?_, ?_, disjoint_sdiff, ?_⟩, ⟨a, (hC a).2 ⟨ha, .refl⟩⟩,
    ⟨b, mem_sdiff.2 ⟨hb, fun h => hab ((hC b).1 h).2⟩⟩⟩
  · rw [union_sdiff_of_subset (filter_subset _ _), insert_erase hv]
  · simp [C]
  · simp
  · intro c hc d hd hcd
    obtain ⟨d1, d2⟩ := mem_sdiff.1 hd
    exact d2 ((hC d).2 ⟨d1, ((hC c).1 hc).2.tail ⟨hcd, d1⟩⟩)

/-- A retraction onto `X` with connected branch sets. -/
structure Retr (S : SimpleGraph V) (X : Finset V) (ρ : V → V) : Prop where
  mem : ∀ x, ρ x ∈ X
  id : ∀ x ∈ X, ρ x = x
  conn : ∀ x, Relation.ReflTransGen (fun a b => S.Adj a b ∧ ρ a = ρ x ∧ ρ b = ρ x) x (ρ x)

/-- Sending the other part to `v`. -/
lemma Cut.retr {X C D : Finset V} {v : V} (h : Cut S X C D v) (hX : Joined S X) {ρ : V → V}
    (hρ : Retr S X ρ) : Retr S (insert v C) (fun x => if ρ x ∈ insert v C then ρ x else v) := by
  have hv : v ∈ X := (h.mem v).2 (Or.inl rfl)
  have hD : Joined S (insert v D) := h.swap.joined hX
  refine ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · split_ifs with g
    · exact g
    · exact mem_insert_self v C
  · have : x ∈ X := (h.mem x).2 (by rcases mem_insert.1 hx with h | h <;> simp [h])
    rw [hρ.id x this, ite_eq_left hx]
  · have first : Relation.ReflTransGen (fun a b => S.Adj a b ∧
        (if ρ a ∈ insert v C then ρ a else v) = (if ρ x ∈ insert v C then ρ x else v) ∧
        (if ρ b ∈ insert v C then ρ b else v) = (if ρ x ∈ insert v C then ρ x else v)) x (ρ x) := by
      refine Relation.ReflTransGen.mono ?_ _ _ (hρ.conn x)
      rintro a b ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [h2], by rw [h3]⟩
    by_cases g : ρ x ∈ insert v C
    · simp only [ite_eq_left g] at first ⊢
      exact first
    · simp only [ite_eq_right g] at first ⊢
      have gD : ρ x ∈ insert v D := by
        rcases (h.mem _).1 (hρ.mem x) with e | e | e
        · exact absurd (by simp [e]) g
        · exact absurd (by simp [e]) g
        · simp [e]
      have hval : ∀ a ∈ insert v D, (if ρ a ∈ insert v C then ρ a else v) = v := by
        intro a ha
        rw [hρ.id a ((h.mem a).2 (by rcases mem_insert.1 ha with h | h <;> simp [h]))]
        rcases mem_insert.1 ha with rfl | haD
        · simp
        · rw [ite_eq_right]
          intro hc
          rcases mem_insert.1 hc with rfl | hc
          · exact h.vD haD
          · exact disjoint_left.1 h.disj hc haD
      refine first.trans ?_
      have hp := hD (ρ x) gD v (mem_insert_self v D)
      clear first
      revert gD
      generalize ρ x = w at hp
      intro gD
      induction hp using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a c hac _ ih => exact .head ⟨hac.1, hval a gD, hval c hac.2⟩ (ih hac.2)

omit [DecidableEq V] in
lemma Retr.model {X : Finset V} {ρ : V → V} (h : Retr S X ρ) :
    Model S (S.induce {x | x ∈ X}) (fun x => ⟨ρ x, h.mem x⟩) := by
  have walk : ∀ (c x y : V), Relation.ReflTransGen (fun a b => S.Adj a b ∧ ρ a = c ∧ ρ b = c) x y →
      ∃ q : S.Walk x y, ∀ d ∈ q.darts, ρ d.fst = c ∧ ρ d.snd = c := by
    intro c x y hxy
    induction hxy with
    | refl => exact ⟨.nil, by simp⟩
    | @tail a b _ hab ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q.concat hab.1, fun d hd => ?_⟩
      rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hq d hd
      · exact hab.2
  refine ⟨fun x y hxy => ?_, fun k l hkl => ?_, fun k => ⟨k.1, Subtype.ext (h.id k.1 k.2)⟩⟩
  · have hxy' : ρ x = ρ y := congrArg Subtype.val hxy
    obtain ⟨q, hq⟩ := walk _ _ _ (h.conn x)
    obtain ⟨r, hr⟩ := walk _ _ _ (h.conn y)
    refine ⟨q.append (r.reverse.copy hxy'.symm rfl), fun d hd => ?_⟩
    rw [SimpleGraph.Walk.darts_append, List.mem_append, SimpleGraph.Walk.darts_copy,
      SimpleGraph.Walk.mem_darts_reverse] at hd
    rcases hd with hd | hd
    · exact ⟨Subtype.ext (hq d hd).1, Subtype.ext (hq d hd).2⟩
    · have := hr _ hd
      exact ⟨Subtype.ext (this.2.trans hxy'.symm), Subtype.ext (this.1.trans hxy'.symm)⟩
  · exact ⟨k.1, l.1, Subtype.ext (h.id k.1 k.2), Subtype.ext (h.id l.1 l.2), hkl⟩

end Sets

/-! ### Back to induced subgraphs -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}

omit [Fintype V] in
lemma steps_induce {X B : Finset V} (hB : B ⊆ X) {x y : V} (hx : x ∈ X)
    (h : Relation.ReflTransGen (Step S B) x y) : ∃ hy : y ∈ X,
    Relation.ReflTransGen (Step (S.induce {x | x ∈ X}) (univ.filter fun z => z.1 ∈ B)) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, ih⟩ := ih
    exact ⟨hB hbc.2, ih.tail ⟨hbc.1, mem_filter.2 ⟨mem_univ _, hbc.2⟩⟩⟩

omit [Fintype V] in
/-- An order of the induced graph is one of the set. -/
lemma ROrd.of_kLe {X : Finset V} {k : ℕ} (h : KLe (S.induce {x | x ∈ X}) k) : ROrd S X k := by
  obtain ⟨l, l1, l2, l3⟩ := h
  refine ⟨l.map Subtype.val, l1.map Subtype.val_injective, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun A hA => ?_⟩
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact z.2
  · exact List.mem_map.2 ⟨⟨x, hx⟩, l2 _, rfl⟩
  · have hb : Bond (S.induce {x | x ∈ X}) (univ.filter fun z => z.1 ∈ A) := by
      have e : (univ.filter fun z : {x | x ∈ X} => z.1 ∈ A)ᶜ = univ.filter fun z => z.1 ∈ X \ A := by
        ext z
        simp
      refine ⟨fun x hx y hy => ?_, ?_, ?_⟩
      · obtain ⟨_, hh⟩ := steps_induce hA.sub x.2 (hA.left x.1 (mem_filter.1 hx).2 y.1 (mem_filter.1 hy).2)
        exact hh
      · rw [e]
        intro x hx y hy
        obtain ⟨_, hh⟩ := steps_induce sdiff_subset x.2
          (hA.right x.1 (mem_filter.1 hx).2 y.1 (mem_filter.1 hy).2)
        exact hh
      · rw [e]
        obtain ⟨a, ha, b, hb, hab⟩ := hA.adj
        exact ⟨⟨a, hA.sub ha⟩, mem_filter.2 ⟨mem_univ _, ha⟩, ⟨b, (mem_sdiff.1 hb).1⟩,
          mem_filter.2 ⟨mem_univ _, hb⟩, hab⟩
    rw [← crossings_congr Subtype.val (univ.filter fun z => z.1 ∈ A) A l fun z _ => by simp]
    exact l3 _ hb

omit [Fintype V] in
/-- A set that stays connected without each vertex. -/
lemma twoConn_of {X : Finset V} (h3 : 3 ≤ #X) (hX : Joined S X) (hd : ∀ v ∈ X, Joined S (X.erase v)) :
    TwoConn (S.induce {x | x ∈ X}) := by
  have hcard : Fintype.card {x | x ∈ X} = #X := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.refl _)
  have big : ∀ v, ∃ y ∈ X, y ≠ v := fun v => by
    obtain ⟨y, hy, hyv⟩ := exists_mem_ne (s := X) (by omega) v
    exact ⟨y, hy, hyv⟩
  refine ⟨by rw [hcard]; exact h3, ?_, fun v => ?_⟩
  · have key : ∀ (x y : {x | x ∈ X}), (S.induce {x | x ∈ X}).Reachable x y := by
      intro x y
      obtain ⟨_, hh⟩ := steps_induce (Subset.refl X) x.2 (hX x.1 x.2 y.1 y.2)
      refine Relation.ReflTransGen.rec (motive := fun z _ => (S.induce {x | x ∈ X}).Reachable x z) (.refl _)
        (fun _ hbc ih => ih.trans hbc.1.reachable) hh
    obtain ⟨y, hy, _⟩ := big (card_pos.1 (by omega : 0 < #X)).choose
    exact (SimpleGraph.connected_iff _).2 ⟨fun x y => key x y, ⟨⟨y, hy⟩⟩⟩
  · have key : ∀ (x : V) (hx : x ∈ X) (hxv : (⟨x, hx⟩ : {x | x ∈ X}) ≠ v) (y : V),
        Relation.ReflTransGen (Step S (X.erase v.1)) x y → ∃ (hy : y ∈ X) (hyv : (⟨y, hy⟩ : {x | x ∈ X}) ≠ v),
        ((S.induce {x | x ∈ X}).induce {x | x ≠ v}).Reachable ⟨⟨x, hx⟩, hxv⟩ ⟨⟨y, hy⟩, hyv⟩ := by
      intro x hx hxv y hxy
      induction hxy with
      | refl => exact ⟨hx, hxv, .refl _⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hbv, ih⟩ := ih
        obtain ⟨c1, c2⟩ := mem_erase.1 hbc.2
        refine ⟨c2, fun e => c1 (congrArg Subtype.val e), ih.trans ?_⟩
        refine SimpleGraph.Adj.reachable ?_
        exact hbc.1
    obtain ⟨y, hy, hyv⟩ := big v.1
    refine (SimpleGraph.connected_iff _).2 ⟨fun x z => ?_, ⟨⟨⟨y, hy⟩, fun e => hyv (congrArg Subtype.val e)⟩⟩⟩
    have hx : x.1.1 ∈ X.erase v.1 := mem_erase.2 ⟨fun e => x.2 (Subtype.ext e), x.1.2⟩
    have hz : z.1.1 ∈ X.erase v.1 := mem_erase.2 ⟨fun e => z.2 (Subtype.ext e), z.1.2⟩
    obtain ⟨_, _, hh⟩ := key x.1.1 x.1.2 x.2 z.1.1 (hd v.1 v.2 _ hx _ hz)
    exact hh

/-- **Blocks.** If every 2-connected induced minor of `S` on vertices of `S` has an order that crosses its
bonds at most `k ≥ 2` times, so has `S`. -/
theorem kLe_of_blocks {S : SimpleGraph V} (hS : S.Connected) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ X : Finset V, TwoConn (S.induce {x | x ∈ X}) → HasModel S (S.induce {x | x ∈ X}) →
      KLe (S.induce {x | x ∈ X}) k) : KLe S k := by
  have main : ∀ n (X : Finset V), #X ≤ n → Joined S X → (∃ ρ, Retr S X ρ) → ROrd S X k := by
    intro n
    induction n with
    | zero =>
      intro X hX _ _
      have : X = ∅ := card_eq_zero.1 (by omega)
      subst this
      exact ⟨[], List.nodup_nil, by simp, fun A _ => (crossings_le_length _ _).trans (by simp)⟩
    | succ n ih =>
      rintro X hX hj ⟨ρ, hρ⟩
      rcases Nat.lt_or_ge (#X) 3 with h3 | h3
      · refine ⟨X.toList, X.nodup_toList, fun x => mem_toList, fun A _ =>
          (crossings_le_length _ _).trans ?_⟩
        rw [length_toList]
        omega
      by_cases hd : ∀ v ∈ X, Joined S (X.erase v)
      · exact ROrd.of_kLe (h X (twoConn_of h3 hj hd) ⟨_, hρ.model⟩)
      push Not at hd
      obtain ⟨v, hv, hn⟩ := hd
      obtain ⟨C, D, hc, ⟨c, hC⟩, ⟨d, hD⟩⟩ := exists_cut hv hn
      have hcard : #X = #C + #D + 1 := by
        rw [hc.eq, card_insert_of_notMem (by simp [hc.vC, hc.vD]), card_union_of_disjoint hc.disj]
      have pC : 0 < #C := card_pos.2 ⟨c, hC⟩
      have pD : 0 < #D := card_pos.2 ⟨d, hD⟩
      refine hc.glue (ih _ ?_ (hc.joined hj) ⟨_, hc.retr hj hρ⟩)
        (ih _ ?_ (hc.swap.joined hj) ⟨_, hc.swap.retr hj hρ⟩)
      · rw [card_insert_of_notMem hc.vC]
        omega
      · rw [card_insert_of_notMem hc.vD]
        omega
  have hj : Joined S univ := by
    intro x _ y _
    obtain ⟨q⟩ := hS.preconnected x y
    induction q with
    | nil => exact .refl
    | cons hab _ ih => exact .head ⟨hab, mem_univ _⟩ (ih (mem_univ _) (mem_univ _))
  obtain ⟨l, l1, l2, l3⟩ := main _ univ le_rfl hj
    ⟨fun x => x, fun x => mem_univ x, fun _ _ => rfl, fun _ => .refl⟩
  refine ⟨l, l1, fun x => (l2 x).2 (mem_univ x), fun A hA => l3 A ⟨subset_univ A, hA.left, ?_, ?_⟩⟩
  · rw [← compl_eq_univ_sdiff]
    exact hA.right
  · rw [← compl_eq_univ_sdiff]
    exact hA.adj

end Main

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.Model.trans
#print axioms TourSuperclass.Universal.HasModel.trans
#print axioms TourSuperclass.Universal.kLe_of_blocks
