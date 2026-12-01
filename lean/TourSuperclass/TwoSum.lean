import TourSuperclass.Order

/-!
2-sums (`open/edge_addition/UNIVERSAL.md`, "Which graphs have one good tour", step (ii)): if a graph `G₀` and
the graphs summed to it have orders that cross every bond at most `κ` times, and the 2-sum has no `K(2, t)`
minor, then the 2-sum has an order that crosses every bond at most `κ + (t - 1) κ` times. The summands are
minors of the 2-sum.
-/

open Finset

namespace TourSuperclass

open Winding

namespace Universal

set_option linter.unusedSectionVars false

/-- `G` is the 2-sum of `G₀` with the graphs `P i` (Ding, arXiv:1702.01355). The vertices `z i` of `G₀` and `z' i`
of `P i` have degree two, and their neighbours `x i`, `y i` and `x' i`, `y' i` are identified. The maps `f` and `g i`
place `G₀` and `P i` in `G`; their values at `z i` and `z' i` mean nothing. An edge `x i`, `y i` is in `G` if it is
in one of the graphs that contain both. -/
structure TwoSum {V V₀ ι : Type*} {U : ι → Type*} (G : SimpleGraph V) (G₀ : SimpleGraph V₀)
    (P : ∀ i, SimpleGraph (U i)) where
  /-- The vertices of degree two of `G₀` where the sums take place. -/
  z : ι → V₀
  /-- One neighbour of `z i`. -/
  x : ι → V₀
  /-- The other neighbour of `z i`. -/
  y : ι → V₀
  /-- The vertex of degree two of `P i`. -/
  z' : ∀ i, U i
  /-- One neighbour of `z' i`. -/
  x' : ∀ i, U i
  /-- The other neighbour of `z' i`. -/
  y' : ∀ i, U i
  z_inj : Function.Injective z
  z_apart : ∀ i j, ¬ G₀.Adj (z i) (z j)
  x_ne_y : ∀ i, x i ≠ y i
  nbr : ∀ i u, G₀.Adj (z i) u ↔ u = x i ∨ u = y i
  x_ne_y' : ∀ i, x' i ≠ y' i
  nbr' : ∀ i u, (P i).Adj (z' i) u ↔ u = x' i ∨ u = y' i
  /-- Where the vertices of `G₀` are in `G`. -/
  f : V₀ → V
  /-- Where the vertices of `P i` are in `G`. -/
  g : ∀ i, U i → V
  f_inj : ∀ u v, u ∉ Set.range z → v ∉ Set.range z → f u = f v → u = v
  g_inj : ∀ i u v, u ≠ z' i → v ≠ z' i → g i u = g i v → u = v
  glue_x : ∀ i, g i (x' i) = f (x i)
  glue_y : ∀ i, g i (y' i) = f (y i)
  /-- `G₀` and `P i` share only `x i` and `y i`. -/
  apart₀ : ∀ i u v, u ∉ Set.range z → v ≠ z' i → f u = g i v → v = x' i ∨ v = y' i
  /-- `P i` and `P j` share at most `x i` and `y i`. -/
  apart : ∀ i j u v, i ≠ j → u ≠ z' i → v ≠ z' j → g i u = g j v → u = x' i ∨ u = y' i
  cover : ∀ a, (∃ u ∉ Set.range z, f u = a) ∨ ∃ i, ∃ u ≠ z' i, g i u = a
  adj : ∀ a b, G.Adj a b ↔
    (∃ u ∉ Set.range z, ∃ v ∉ Set.range z, G₀.Adj u v ∧ f u = a ∧ f v = b) ∨
    ∃ i, ∃ u ≠ z' i, ∃ v ≠ z' i, (P i).Adj u v ∧ g i u = a ∧ g i v = b

namespace TwoSum

/-! ### Paths inside a set -/

section Reach

variable {V K : Type*} {S : SimpleGraph V}

/-- A path from `a` to `b` whose vertices after `a` satisfy `I`. -/
abbrev Reach (S : SimpleGraph V) (I : V → Prop) (a b : V) : Prop :=
  Relation.ReflTransGen (fun u v => S.Adj u v ∧ I v) a b

lemma reach_symm {I : V → Prop} {a b : V} (h : Reach S I a b) (ha : I a) : Reach S I b a ∧ I b := by
  induction h with
  | refl => exact ⟨.refl, ha⟩
  | tail _ hbc ih => exact ⟨.head ⟨hbc.1.symm, ih.2⟩ ih.1, hbc.2⟩

lemma reach_mono {I J : V → Prop} {a b : V} (h : Reach S I a b) (hIJ : ∀ v, I v → J v) : Reach S J a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hIJ _ h.2⟩) _ _ h

/-- A path stays in the component of its start. -/
lemma reach_comp {I : V → Prop} {a b : V} (h : Reach S I a b) : Reach S (fun v => I v ∧ Reach S I a v) a b := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact ih.tail ⟨hbc.1, hbc.2, hab.tail hbc⟩

lemma reach_conn (h : S.Connected) (a b : V) : Reach S (fun _ => True) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h, trivial⟩) _ _
    ((SimpleGraph.reachable_iff_reflTransGen a b).1 (h.preconnected a b))

lemma reach_del {q : V} (h : (S.induce {x | x ≠ q}).Connected) {a b : V} (ha : a ≠ q) (hb : b ≠ q) :
    Reach S (fun v => v ≠ q) a b := by
  have h1 := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  exact Relation.ReflTransGen.lift Subtype.val (fun u v huv => ⟨huv, v.2⟩) _ _ h1

/-- If `I` can only be left through `x` and `y`, a path that avoids `y` leaves it through `x`. -/
lemma touch {I : V → Prop} {x y w : V} (hN : ∀ u v, I u → S.Adj u v → I v ∨ v = x ∨ v = y) (hw : I w)
    (hx : ¬ I x) (h : Reach S (fun v => v ≠ y) w x) : ∃ k, Reach S I w k ∧ I k ∧ S.Adj k x := by
  by_contra hno
  have key : ∀ u, Reach S (fun v => v ≠ y) w u → Reach S I w u ∧ I u := by
    intro u hu
    induction hu with
    | refl => exact ⟨.refl, hw⟩
    | @tail b c _ hbc ih =>
      rcases hN b c ih.2 hbc.1 with h | h | h
      · exact ⟨ih.1.tail ⟨hbc.1, h⟩, h⟩
      · exact absurd ⟨b, ih.1, ih.2, h ▸ hbc.1⟩ hno
      · exact absurd h hbc.2
  exact hx (key x h).2

/-- A connected graph has an edge out of every set. -/
lemma exists_edge (h : S.Connected) {I : V → Prop} {a b : V} (ha : I a) (hb : ¬ I b) :
    ∃ u v, I u ∧ ¬ I v ∧ S.Adj u v := by
  by_contra hno
  have key : ∀ u, Reach S (fun _ => True) a u → I u := by
    intro u hu
    induction hu with
    | refl => exact ha
    | @tail b c _ hbc ih => by_contra hc; exact hno ⟨b, c, ih, hc, hbc.1⟩
  exact hb (key b (reach_conn h a b))

lemma walk_of_reach {φ : V → K} {k : K} {a b : V} (h : Reach S (fun v => φ v = k) a b) (ha : φ a = k) :
    φ b = k ∧ ∃ q : S.Walk a b, ∀ d ∈ q.darts, φ d.fst = k ∧ φ d.snd = k := by
  induction h with
  | refl => exact ⟨ha, .nil, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, q, hq⟩ := ih
    refine ⟨hbc.2, q.concat hbc.1, fun d hd => ?_⟩
    rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hq d hd
    · exact ⟨hb, hbc.2⟩

lemma reach_of_walk {φ : V → K} {k : K} {a b : V} (q : S.Walk a b) (h : ∀ d ∈ q.darts, φ d.snd = k) :
    Reach S (fun v => φ v = k) a b := by
  induction q with
  | nil => exact .refl
  | @cons a b c hab q ih =>
    exact .head ⟨hab, h ⟨(a, b), hab⟩ (by simp)⟩ (ih fun d hd => h d (by simp [hd]))

/-- A model, if every vertex has a path to the root of its class. -/
lemma model_of_root {H : SimpleGraph K} {φ : V → K} (r : K → V) (hr : ∀ k, φ (r k) = k)
    (hp : ∀ a, Reach S (fun v => φ v = φ a) a (r (φ a)))
    (hadj : ∀ k l, H.Adj k l → ∃ a b, φ a = k ∧ φ b = l ∧ S.Adj a b) : Model S H φ := by
  refine ⟨fun a b hab => ?_, hadj, fun k => ⟨r k, hr k⟩⟩
  have h1 := (reach_symm (hp b) rfl).1
  rw [← hab] at h1
  exact (walk_of_reach ((hp a).trans h1) rfl).2

/-- Minors of minors are minors. -/
lemma model_trans {L : Type*} {H : SimpleGraph K} {M : SimpleGraph L} {φ : V → K} {ψ : K → L}
    (h : Model S H φ) (h' : Model H M ψ) : Model S M (ψ ∘ φ) := by
  have inside : ∀ a b, φ a = φ b → Reach S (fun v => φ v = φ a) a b := fun a b hab => by
    obtain ⟨q, hq⟩ := h.conn a b hab
    exact reach_of_walk q fun d hd => (hq d hd).2
  have lift : ∀ l k k', Reach H (fun v => ψ v = l) k k' → ψ k = l → ∀ a b, φ a = k → φ b = k' →
      Reach S (fun v => (ψ ∘ φ) v = l) a b := by
    intro l k k' hk hl
    induction hk with
    | refl =>
      intro a b ha hb
      refine reach_mono (inside a b (ha.trans hb.symm)) fun v hv => ?_
      simp only [Function.comp_apply, hv, ha, hl]
    | @tail m n _ hmn ih =>
      intro a b ha hb
      obtain ⟨c, d, hc, hd, hcd⟩ := h.adj m n hmn.1
      refine (ih a c ha hc).trans (.head ⟨hcd, ?_⟩ ?_)
      · simp only [Function.comp_apply, hd, hmn.2]
      · exact reach_mono (inside d b (hd.trans hb.symm)) fun v hv => by
          simp only [Function.comp_apply, hv, hd, hmn.2]
  refine ⟨fun a b hab => ?_, fun k l hkl => ?_, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := h'.conn (φ a) (φ b) hab
    exact (walk_of_reach (lift _ _ _ (reach_of_walk q fun d hd => (hq d hd).2) rfl a b rfl rfl) rfl).2
  · obtain ⟨p, q, hp, hq, hpq⟩ := h'.adj k l hkl
    obtain ⟨a, b, ha, hb, hab⟩ := h.adj p q hpq
    exact ⟨a, b, by simp [ha, hp], by simp [hb, hq], hab⟩
  · obtain ⟨p, hp⟩ := h'.surj k
    obtain ⟨a, ha⟩ := h.surj p
    exact ⟨a, by simp [ha, hp]⟩

end Reach

/-! ### Changes of side along a list -/

section Changes

/-- How often the sequence `a, L, b` changes. -/
def chg : Bool → List Bool → Bool → ℕ
  | a, [], b => (a != b).toNat
  | a, c :: L, b => (a != c).toNat + chg c L b

lemma chg_left (a c : Bool) (L : List Bool) (b : Bool) : chg a L b ≤ (a != c).toNat + chg c L b := by
  cases L with
  | nil => revert a b c; simp only [chg]; decide
  | cons d L =>
    simp only [chg]
    have : (a != d).toNat ≤ (a != c).toNat + (c != d).toNat := by revert a c d; decide
    omega

lemma chg_append_le (a : Bool) (L M : List Bool) (b c : Bool) :
    chg a (L ++ M) b ≤ chg a L c + chg c M b := by
  induction L generalizing a with
  | nil => exact chg_left a c M b
  | cons d L ih =>
    simp only [List.cons_append, chg]
    have := ih d
    omega

lemma chg_append (a : Bool) (L M : List Bool) (b c : Bool) :
    chg a (L ++ c :: M) b = chg a L c + chg c M b := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih => simp only [List.cons_append, chg, ih d, add_assoc]

lemma chg_sublist {L L' : List Bool} (h : List.Sublist L L') (a b : Bool) : chg a L b ≤ chg a L' b := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | @cons L L' c _ ih => exact (chg_left a c L b).trans (Nat.add_le_add_left (ih c) _)
  | @cons_cons L L' c _ ih => exact Nat.add_le_add_left (ih c) _

lemma chg_const (e : Bool) (L : List Bool) (h : ∀ c ∈ L, c = e) : chg e L e = 0 := by
  induction L with
  | nil => simp [chg]
  | cons c L ih =>
    obtain rfl := h c (by simp)
    simp [chg, ih fun d hd => h d (by simp [hd])]

/-- Each element `e u` replaced by a list. -/
lemma chg_flatMap {α : Type*} (e : α → Bool) (B : α → List Bool) (l : List α) (a b : Bool) :
    chg a (l.flatMap B) b ≤ chg a (l.map e) b + (l.map fun u => chg (e u) (B u) (e u)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons u l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, chg]
    have h1 := chg_append_le a (B u) (l.flatMap B) b (e u)
    have h2 := chg_left a (e u) (B u) (e u)
    have h3 := ih (e u)
    omega

variable {V : Type*}

open Classical in
/-- The side of `x`. -/
noncomputable def sd (A : Finset V) (x : V) : Bool := decide (x ∈ A)

lemma sd_true {A : Finset V} {x : V} (h : x ∈ A) : sd A x = true := by simp [sd, h]

lemma sd_false {A : Finset V} {x : V} (h : x ∉ A) : sd A x = false := by simp [sd, h]

lemma sd_eq {V' : Type*} {A : Finset V} {B : Finset V'} {x : V} {y : V'} (h : x ∈ A ↔ y ∈ B) :
    sd A x = sd B y := by simp [sd, h]

open Classical in
lemma crossings_cons (x : V) (l : List V) (A : Finset V) :
    crossings (x :: l) A = chg (sd A x) (l.map (sd A)) (sd A x) := by
  have one : ∀ u v : V, (if ¬ (u ∈ A ↔ v ∈ A) then 1 else 0) = (sd A u != sd A v).toNat := by
    intro u v
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [sd, hu, hv]
  have key : ∀ (l : List V) (u v : V), (arcs u l v).countP (fun p => decide ¬ (p.1 ∈ A ↔ p.2 ∈ A)) =
      chg (sd A u) (l.map (sd A)) (sd A v) := by
    intro l
    induction l with
    | nil => intro u v; simp [arcs, chg, List.countP_cons, ← one]
    | cons w l ih =>
      intro u v
      simp only [arcs, List.map_cons, chg, List.countP_cons, ih, ← one, decide_eq_true_eq]
      exact Nat.add_comm _ _
  unfold crossings
  exact key l x x

lemma crossings_le (l : List V) (A : Finset V) (e : Bool) : crossings l A ≤ chg e (l.map (sd A)) e := by
  cases l with
  | nil => simp [crossings, carcs]
  | cons c l =>
    rw [crossings_cons, List.map_cons]
    have h := chg_append_le (sd A c) (l.map (sd A)) [] (sd A c) e
    rw [List.append_nil] at h
    simp only [chg] at h ⊢
    omega

/-- A cyclic list cut open at one of its members. -/
lemma exists_open {l : List V} {z : V} (hz : z ∈ l) : ∃ r : List V, (z :: r).Perm l ∧
    ∀ A, chg (sd A z) (r.map (sd A)) (sd A z) = crossings l A := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
  refine ⟨t ++ s, ?_, fun A => ?_⟩
  · have := (List.perm_append_comm (l₁ := s) (l₂ := z :: t)).symm
    simpa using this
  · cases s with
    | nil => simp [crossings_cons]
    | cons c s =>
      rw [List.cons_append, crossings_cons, List.map_append, List.map_cons, chg_append, List.map_append,
        List.map_cons, chg_append]
      exact Nat.add_comm _ _

lemma crossings_compl [Fintype V] [DecidableEq V] (l : List V) (A : Finset V) :
    crossings l Aᶜ = crossings l A := by
  unfold crossings
  refine List.countP_congr fun p _ => ?_
  simp only [mem_compl, decide_eq_true_eq]
  tauto

end Changes

/-! ### The parts of a 2-sum -/

section Parts

variable {V V₀ ι : Type*} {U : ι → Type*} {G : SimpleGraph V} {G₀ : SimpleGraph V₀}
  {P : ∀ i, SimpleGraph (U i)} (h : TwoSum G G₀ P)

include h

/-- A vertex of `G₀` that stays in the sum. -/
def Old (u : V₀) : Prop := u ∉ Set.range h.z

/-- A vertex of `P i` other than `x' i`, `y' i` and `z' i`. -/
def New (i : ι) (u : U i) : Prop := u ≠ h.z' i ∧ u ≠ h.x' i ∧ u ≠ h.y' i

/-- The interior of `P i` in the sum. -/
def Int (i : ι) (a : V) : Prop := ∃ u, h.New i u ∧ h.g i u = a

lemma adj_zx (i : ι) : G₀.Adj (h.z i) (h.x i) := (h.nbr i _).2 (.inl rfl)

lemma adj_zy (i : ι) : G₀.Adj (h.z i) (h.y i) := (h.nbr i _).2 (.inr rfl)

lemma adj_zx' (i : ι) : (P i).Adj (h.z' i) (h.x' i) := (h.nbr' i _).2 (.inl rfl)

lemma adj_zy' (i : ι) : (P i).Adj (h.z' i) (h.y' i) := (h.nbr' i _).2 (.inr rfl)

lemma x_old (i : ι) : h.Old (h.x i) := fun ⟨j, hj⟩ => h.z_apart i j (hj ▸ h.adj_zx i)

lemma y_old (i : ι) : h.Old (h.y i) := fun ⟨j, hj⟩ => h.z_apart i j (hj ▸ h.adj_zy i)

lemma x'_ne (i : ι) : h.x' i ≠ h.z' i := (h.adj_zx' i).ne'

lemma y'_ne (i : ι) : h.y' i ≠ h.z' i := (h.adj_zy' i).ne'

lemma old_ne {u : V₀} (hu : h.Old u) (i : ι) : u ≠ h.z i := fun e => hu ⟨i, e.symm⟩

lemma old_or (u : V₀) : h.Old u ∨ ∃ i, u = h.z i := by
  by_cases hu : u ∈ Set.range h.z
  · obtain ⟨i, rfl⟩ := hu; exact .inr ⟨i, rfl⟩
  · exact .inl hu

lemma new_or (i : ι) (u : U i) : u = h.z' i ∨ u = h.x' i ∨ u = h.y' i ∨ h.New i u := by
  unfold New; tauto

lemma cases (a : V) : (∃ u, h.Old u ∧ h.f u = a) ∨ ∃ i, h.Int i a := by
  rcases h.cover a with ⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩
  · exact .inl ⟨u, hu, rfl⟩
  · rcases h.new_or i u with e | e | e | hu
    · exact absurd e hu
    · exact .inl ⟨_, h.x_old i, by rw [e, h.glue_x]⟩
    · exact .inl ⟨_, h.y_old i, by rw [e, h.glue_y]⟩
    · exact .inr ⟨i, u, hu, rfl⟩

lemma int_ne_f {i : ι} {a : V} (ha : h.Int i a) {u : V₀} (hu : h.Old u) : h.f u ≠ a := by
  obtain ⟨v, hv, rfl⟩ := ha
  intro e
  rcases h.apart₀ i u v hu hv.1 e with e | e
  exacts [hv.2.1 e, hv.2.2 e]

lemma int_unique {i j : ι} {a : V} (hi : h.Int i a) (hj : h.Int j a) : i = j := by
  obtain ⟨u, hu, rfl⟩ := hi
  obtain ⟨v, hv, e⟩ := hj
  by_contra hij
  rcases h.apart i j u v hij hu.1 hv.1 e.symm with e | e
  exacts [hu.2.1 e, hu.2.2 e]

lemma adj_f {u v : V₀} (hu : h.Old u) (hv : h.Old v) (huv : G₀.Adj u v) : G.Adj (h.f u) (h.f v) :=
  (h.adj _ _).2 (.inl ⟨u, hu, v, hv, huv, rfl, rfl⟩)

lemma adj_g {i : ι} {u v : U i} (hu : u ≠ h.z' i) (hv : v ≠ h.z' i) (huv : (P i).Adj u v) :
    G.Adj (h.g i u) (h.g i v) :=
  (h.adj _ _).2 (.inr ⟨i, u, hu, v, hv, huv, rfl, rfl⟩)

/-- All edges at an interior vertex are in its part. -/
lemma inner_adj {i : ι} {u : U i} (hu : h.New i u) {b : V} (hb : G.Adj (h.g i u) b) :
    ∃ v ≠ h.z' i, h.g i v = b ∧ (P i).Adj u v := by
  rcases (h.adj _ _).1 hb with ⟨p, hp, _, _, _, e, _⟩ | ⟨j, p, hp, q, hq, hpq, e, rfl⟩
  · exact absurd e (h.int_ne_f ⟨u, hu, rfl⟩ hp)
  · by_cases hij : i = j
    · subst hij
      obtain rfl := h.g_inj _ _ _ hp hu.1 e
      exact ⟨q, hq, rfl, hpq⟩
    · rcases h.apart i j u p hij hu.1 hp e.symm with e | e
      exacts [absurd e hu.2.1, absurd e hu.2.2]

/-- A map from the vertices of `G₀` given on `G₀` without the `z i` and on the `z i`. -/
lemma exists_ext {β : Type*} (F : V₀ → β) (c : ι → β) :
    ∃ r : V₀ → β, (∀ u, h.Old u → r u = F u) ∧ ∀ i, r (h.z i) = c i := by
  classical
  refine ⟨fun u => if hu : ∃ i, h.z i = u then c hu.choose else F u, fun u hu => ?_, fun i => ?_⟩
  · exact dite_eq_right fun ⟨i, hi⟩ => hu ⟨i, hi⟩
  · have hi : ∃ j, h.z j = h.z i := ⟨i, rfl⟩
    have : hi.choose = i := h.z_inj hi.choose_spec
    simp only [dite_eq_left hi, this]

/-- A map from the sum given on `G₀` and on the interiors. -/
lemma exists_map {β : Type*} (F : V₀ → β) (p : ι → V → β) :
    ∃ φ : V → β, (∀ u, h.Old u → φ (h.f u) = F u) ∧ ∀ i a, h.Int i a → φ a = p i a := by
  have : ∀ a, ∃ b, (∀ u, h.Old u → h.f u = a → b = F u) ∧ ∀ i, h.Int i a → b = p i a := by
    intro a
    rcases h.cases a with ⟨u, hu, rfl⟩ | ⟨i, hi⟩
    · refine ⟨F u, fun v hv e => ?_, fun i hi => absurd rfl (h.int_ne_f hi hu)⟩
      rw [h.f_inj v u hv hu e]
    · refine ⟨p i a, fun v hv e => absurd e (h.int_ne_f hi hv), fun j hj => ?_⟩
      rw [h.int_unique hi hj]
  choose φ h1 h2 using this
  exact ⟨φ, fun u hu => h1 _ u hu rfl, fun i a ha => h2 a i ha⟩

/-- A map from the sum given on `P i` and outside it. -/
lemma exists_part {β : Type*} (i : ι) (F : U i → β) (p : V → β) :
    ∃ φ : V → β, (∀ u ≠ h.z' i, φ (h.g i u) = F u) ∧ ∀ a, (∀ u ≠ h.z' i, h.g i u ≠ a) → φ a = p a := by
  have : ∀ a, ∃ b, (∀ u ≠ h.z' i, h.g i u = a → b = F u) ∧ ((∀ u ≠ h.z' i, h.g i u ≠ a) → b = p a) := by
    intro a
    by_cases ha : ∃ u ≠ h.z' i, h.g i u = a
    · obtain ⟨u, hu, rfl⟩ := ha
      refine ⟨F u, fun v hv e => ?_, fun hn => absurd rfl (hn u hu)⟩
      rw [h.g_inj i v u hv hu e]
    · push Not at ha
      exact ⟨p a, fun u hu e => absurd e (ha u hu), fun _ => rfl⟩
  choose φ h1 h2 using this
  exact ⟨φ, fun u hu => h1 _ u hu rfl, fun a ha => h2 a ha⟩

/-- An interior vertex reaches the neighbours of both ends of its part. -/
lemma int_touch [∀ i, Fintype (U i)] {i : ι} (hP : TwoConn (P i)) {a : V} (ha : h.Int i a) :
    (∃ b, Reach G (h.Int i) a b ∧ h.Int i b ∧ G.Adj b (h.f (h.x i))) ∧
      ∃ b, Reach G (h.Int i) a b ∧ h.Int i b ∧ G.Adj b (h.f (h.y i)) := by
  obtain ⟨w, hw, rfl⟩ := ha
  have hN : ∀ u v, h.New i u → (P i).Adj u v → h.New i v ∨ v = h.x' i ∨ v = h.y' i := by
    intro u v hu huv
    rcases h.new_or i v with rfl | e | e | e
    · rcases (h.nbr' i u).1 huv.symm with e | e
      exacts [absurd e hu.2.1, absurd e hu.2.2]
    exacts [.inr (.inl e), .inr (.inr e), .inl e]
  have lift : ∀ k, Reach (P i) (h.New i) w k → Reach G (h.Int i) (h.g i w) (h.g i k) ∧ h.New i k := by
    intro k hk
    induction hk with
    | refl => exact ⟨.refl, hw⟩
    | tail _ hbc ih => exact ⟨ih.1.tail ⟨h.adj_g ih.2.1 hbc.2.1 hbc.1, _, hbc.2, rfl⟩, hbc.2⟩
  constructor
  · obtain ⟨k, h1, h2, h3⟩ := touch (x := h.x' i) (y := h.y' i) hN hw (fun e => e.2.1 rfl)
      (reach_del (hP.del _) hw.2.2 (h.x_ne_y' i))
    refine ⟨h.g i k, (lift k h1).1, ⟨k, h2, rfl⟩, ?_⟩
    rw [← h.glue_x]
    exact h.adj_g h2.1 (h.x'_ne i) h3
  · obtain ⟨k, h1, h2, h3⟩ := touch (x := h.y' i) (y := h.x' i) (fun u v hu huv => (hN u v hu huv).imp id Or.symm)
      hw (fun e => e.2.2 rfl) (reach_del (hP.del _) hw.2.1 (h.x_ne_y' i).symm)
    refine ⟨h.g i k, (lift k h1).1, ⟨k, h2, rfl⟩, ?_⟩
    rw [← h.glue_y]
    exact h.adj_g h2.1 (h.y'_ne i) h3

lemma exists_int [∀ i, Fintype (U i)] {i : ι} (h4 : 4 ≤ Fintype.card (U i)) : ∃ a, h.Int i a := by
  classical
  have : #({h.z' i, h.x' i, h.y' i} : Finset (U i)) < #(univ : Finset (U i)) :=
    (card_le_three).trans_lt (by rw [card_univ]; omega)
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card this
  simp only [mem_insert, mem_singleton, not_or] at hu
  exact ⟨_, u, hu, rfl⟩

end Parts

/-! ### The summands are minors -/

section Minors

variable {V V₀ ι : Type*} {U : ι → Type*} [Fintype V] [DecidableEq V] [Fintype V₀] [∀ i, Fintype (U i)]
  {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {P : ∀ i, SimpleGraph (U i)} (h : TwoSum G G₀ P)

include h

/-- `G₀` is a minor of the sum. -/
theorem model₀ (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i)) : HasModel G G₀ := by
  classical
  choose c hc using fun i => h.exists_int (h4 i)
  obtain ⟨r, r1, r2⟩ := h.exists_ext h.f c
  obtain ⟨φ, p1, p2⟩ := h.exists_map id fun i a => if Reach G (h.Int i) (c i) a then h.z i else h.x i
  have pc : ∀ i a, Reach G (h.Int i) (c i) a → φ a = h.z i := fun i a ha => by
    rw [p2 i a (reach_symm ha (hc i)).2]; exact ite_eq_left ha
  have hz : ∀ i l, G₀.Adj (h.z i) l → ∃ a b, φ a = h.z i ∧ φ b = l ∧ G.Adj a b := by
    intro i l hl
    obtain ⟨⟨a, a1, _, a3⟩, ⟨b, b1, _, b3⟩⟩ := h.int_touch (hP i) (hc i)
    rcases (h.nbr i l).1 hl with rfl | rfl
    · exact ⟨a, _, pc i a a1, p1 _ (h.x_old i), a3⟩
    · exact ⟨b, _, pc i b b1, p1 _ (h.y_old i), b3⟩
  refine ⟨φ, model_of_root r (fun k => ?_) (fun a => ?_) fun k l hkl => ?_⟩
  · rcases h.old_or k with hk | ⟨i, rfl⟩
    · rw [r1 k hk, p1 k hk]; rfl
    · rw [r2, pc i _ .refl]
  · rcases h.cases a with ⟨u, hu, rfl⟩ | ⟨i, hi⟩
    · rw [p1 u hu, id, r1 u hu]
    · by_cases ha : Reach G (h.Int i) (c i) a
      · rw [pc i a ha, r2]
        have := (reach_symm (reach_comp ha) ⟨hc i, .refl⟩).1
        exact reach_mono this fun v hv => pc i v hv.2
      · have pa : φ a = h.x i := by rw [p2 i a hi]; exact ite_eq_right ha
        rw [pa, r1 _ (h.x_old i)]
        obtain ⟨⟨b, b1, _, b3⟩, _⟩ := h.int_touch (hP i) hi
        refine (reach_mono (reach_comp b1) fun v hv => ?_).tail ⟨b3, p1 _ (h.x_old i)⟩
        rw [p2 i v hv.1]
        exact ite_eq_right fun hv' => ha (hv'.trans (reach_symm hv.2 hi).1)
  · rcases h.old_or k with hk | ⟨i, rfl⟩
    · rcases h.old_or l with hl | ⟨j, rfl⟩
      · exact ⟨_, _, p1 k hk, p1 l hl, h.adj_f hk hl hkl⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := hz j k hkl.symm
        exact ⟨b, a, hb, ha, hab.symm⟩
    · exact hz i l hkl

/-- Paths of `G₀` that avoid `q` give paths of the sum. -/
lemma avoid (hG : TwoConn G₀) (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i)) {q : V₀}
    (hq : h.Old q) {u v : V₀} (hu : h.Old u) (hv : h.Old v) (huq : u ≠ q) (hvq : v ≠ q) :
    Reach G (fun a => a ≠ h.f q) (h.f u) (h.f v) := by
  have int : ∀ i a b, Reach G (h.Int i) a b → Reach G (fun a => a ≠ h.f q) a b := fun i a b hab =>
    reach_mono hab fun c hc => (h.int_ne_f hc hq).symm
  have fne : ∀ s, h.Old s → s ≠ q → h.f s ≠ h.f q := fun s hs hsq e => hsq (h.f_inj s q hs hq e)
  have through : ∀ i s t, (s = h.x i ∨ s = h.y i) → (t = h.x i ∨ t = h.y i) → t ≠ q →
      Reach G (fun a => a ≠ h.f q) (h.f s) (h.f t) := by
    intro i s t hs ht htq
    obtain ⟨c, hc⟩ := h.exists_int (h4 i)
    obtain ⟨⟨a, a1, a2, a3⟩, ⟨b, b1, b2, b3⟩⟩ := h.int_touch (hP i) hc
    have key : ∀ t, (t = h.x i ∨ t = h.y i) → ∃ b, Reach G (h.Int i) c b ∧ h.Int i b ∧ G.Adj b (h.f t) := by
      rintro t (rfl | rfl)
      exacts [⟨a, a1, a2, a3⟩, ⟨b, b1, b2, b3⟩]
    obtain ⟨m, m1, m2, m3⟩ := key s hs
    obtain ⟨n, n1, _, n3⟩ := key t ht
    have ho : h.Old t := by rcases ht with rfl | rfl; exacts [h.x_old i, h.y_old i]
    exact .head ⟨m3.symm, (h.int_ne_f m2 hq).symm⟩
      ((int i _ _ ((reach_symm m1 hc).1.trans n1)).tail ⟨n3, fne t ho htq⟩)
  have key : ∀ k, Reach G₀ (fun a => a ≠ q) u k → ∀ s, h.Old s → s ≠ q →
      (s = k ∨ ∃ i, k = h.z i ∧ (s = h.x i ∨ s = h.y i)) → Reach G (fun a => a ≠ h.f q) (h.f u) (h.f s) := by
    intro k hk
    induction hk with
    | refl =>
      rintro s hs _ (rfl | ⟨i, e, _⟩)
      · exact .refl
      · exact absurd e (h.old_ne hu i)
    | @tail b c hub hbc ih =>
      have hbq : b ≠ q := by
        rcases Relation.ReflTransGen.cases_tail hub with e | ⟨_, _, e⟩
        · exact e ▸ huq
        · exact e.2
      rintro s hs hsq (rfl | ⟨i, rfl, hsi⟩)
      · rcases h.old_or b with hb | ⟨i, rfl⟩
        · exact (ih b hb hbq (.inl rfl)).tail ⟨h.adj_f hb hs hbc.1, fne s hs hsq⟩
        · exact ih s hs hsq (.inr ⟨i, rfl, (h.nbr i s).1 hbc.1⟩)
      · have hb := (h.nbr i b).1 hbc.1.symm
        have hbo : h.Old b := by rcases hb with rfl | rfl; exacts [h.x_old i, h.y_old i]
        exact (ih b hbo hbq (.inl rfl)).trans (through i b s hb hsi hsq)
  exact key v (reach_del (hG.del q) huq hvq) v hv hvq (.inl rfl)

/-- Each vertex reaches any vertex of `G₀` without meeting a given other one. -/
lemma avoid' (hG : TwoConn G₀) (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i)) {q : V₀}
    (hq : h.Old q) {a : V} {v : V₀} (hv : h.Old v) (haq : a ≠ h.f q) (hvq : v ≠ q) :
    Reach G (fun a => a ≠ h.f q) a (h.f v) := by
  rcases h.cases a with ⟨u, hu, rfl⟩ | ⟨i, hi⟩
  · exact h.avoid hG hP h4 hq hu hv (fun e => haq (e ▸ rfl)) hvq
  · obtain ⟨⟨b, b1, _, b3⟩, ⟨c, c1, _, c3⟩⟩ := h.int_touch (hP i) hi
    have key : ∀ s b, h.Old s → s ≠ q → Reach G (h.Int i) a b → G.Adj b (h.f s) →
        Reach G (fun a => a ≠ h.f q) a (h.f v) := fun s b hs hsq hb hbs =>
      ((reach_mono hb fun c hc => (h.int_ne_f hc hq).symm).tail ⟨hbs, fun e => hsq (h.f_inj s q hs hq e)⟩).trans
        (h.avoid hG hP h4 hq hs hv hsq hvq)
    by_cases hx : h.x i = q
    · exact key _ c (h.y_old i) (fun e => h.x_ne_y i (hx.trans e.symm)) c1 c3
    · exact key _ b (h.x_old i) hx b1 b3

/-- `P i` is a minor of the sum, if `G₀` is more than a triangle. -/
theorem model (hG : TwoConn G₀) (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i))
    (h0 : 4 ≤ Fintype.card V₀) (i : ι) : HasModel G (P i) := by
  classical
  set O : V → Prop := fun a => ∀ u ≠ h.z' i, h.g i u ≠ a with hO
  have hxO : ¬ O (h.f (h.x i)) := fun e => e _ (h.x'_ne i) (h.glue_x i)
  have hyO : ¬ O (h.f (h.y i)) := fun e => e _ (h.y'_ne i) (h.glue_y i)
  have hN : ∀ u v, O u → G.Adj u v → O v ∨ v = h.f (h.x i) ∨ v = h.f (h.y i) := by
    intro u v hu huv
    by_cases hv : O v
    · exact .inl hv
    · simp only [hO, not_forall, not_not] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rcases h.new_or i w with e | e | e | hw'
      · exact absurd e hw
      · rw [e]; exact .inr (.inl (h.glue_x i))
      · rw [e]; exact .inr (.inr (h.glue_y i))
      · obtain ⟨s, hs, e, _⟩ := h.inner_adj hw' huv.symm
        exact absurd e (hu s hs)
  have tx : ∀ a, O a → ∃ k, Reach G O a k ∧ O k ∧ G.Adj k (h.f (h.x i)) := fun a ha =>
    touch hN ha hxO (h.avoid' hG hP h4 (h.y_old i) (h.x_old i) (fun e => hyO (e ▸ ha)) (h.x_ne_y i))
  have ty : ∀ a, O a → ∃ k, Reach G O a k ∧ O k ∧ G.Adj k (h.f (h.y i)) := fun a ha =>
    touch (fun u v hu huv => (hN u v hu huv).imp id Or.symm) ha hyO
      (h.avoid' hG hP h4 (h.x_old i) (h.y_old i) (fun e => hxO (e ▸ ha)) (h.x_ne_y i).symm)
  obtain ⟨c, hc⟩ : ∃ c, O c := by
    have : #({h.z i, h.x i, h.y i} : Finset V₀) < #(univ : Finset V₀) :=
      (card_le_three).trans_lt (by rw [card_univ]; omega)
    obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card this
    simp only [mem_insert, mem_singleton, not_or] at hu
    rcases h.old_or u with ho | ⟨j, rfl⟩
    · refine ⟨h.f u, fun w hw e => ?_⟩
      rcases h.apart₀ i u w ho hw e.symm with rfl | rfl
      · rw [h.glue_x] at e; exact hu.2.1 (h.f_inj _ _ ho (h.x_old i) e.symm)
      · rw [h.glue_y] at e; exact hu.2.2 (h.f_inj _ _ ho (h.y_old i) e.symm)
    · obtain ⟨_, w, hw, rfl⟩ := h.exists_int (h4 j)
      refine ⟨h.g j w, fun s hs e => ?_⟩
      rcases h.apart j i w s (fun e => hu.1 (e ▸ rfl)) hw.1 hs e.symm with e | e
      exacts [hw.2.1 e, hw.2.2 e]
  obtain ⟨φ, p1, p2⟩ := h.exists_part i id fun a => if Reach G O c a then h.z' i else h.x' i
  have pc : ∀ a, Reach G O c a → φ a = h.z' i := fun a ha => by
    rw [p2 a (reach_symm ha hc).2]; exact ite_eq_left ha
  have px : φ (h.f (h.x i)) = h.x' i := by rw [← h.glue_x, p1 _ (h.x'_ne i)]; rfl
  have py : φ (h.f (h.y i)) = h.y' i := by rw [← h.glue_y, p1 _ (h.y'_ne i)]; rfl
  have hz : ∀ l, (P i).Adj (h.z' i) l → ∃ a b, φ a = h.z' i ∧ φ b = l ∧ G.Adj a b := by
    intro l hl
    rcases (h.nbr' i l).1 hl with rfl | rfl
    · obtain ⟨a, a1, _, a3⟩ := tx c hc
      exact ⟨a, _, pc a a1, px, a3⟩
    · obtain ⟨a, a1, _, a3⟩ := ty c hc
      exact ⟨a, _, pc a a1, py, a3⟩
  refine ⟨φ, model_of_root (fun u => if u = h.z' i then c else h.g i u) (fun k => ?_) (fun a => ?_)
    fun k l hkl => ?_⟩
  · by_cases hk : k = h.z' i
    · simp only [ite_eq_left hk]; rw [pc c .refl, hk]
    · simp only [ite_eq_right hk]; rw [p1 k hk]; rfl
  · by_cases hO' : O a
    · by_cases ha : Reach G O c a
      · rw [pc a ha, ite_eq_left rfl]
        exact reach_mono (reach_symm (reach_comp ha) ⟨hc, .refl⟩).1 fun v hv => pc v hv.2
      · have pa : φ a = h.x' i := by rw [p2 a hO']; exact ite_eq_right ha
        rw [pa, ite_eq_right (h.x'_ne i), h.glue_x]
        obtain ⟨b, b1, _, b3⟩ := tx a hO'
        refine (reach_mono (reach_comp b1) fun v hv => ?_).tail ⟨b3, px⟩
        rw [p2 v hv.1]
        exact ite_eq_right fun hv' => ha (hv'.trans (reach_symm hv.2 hO').1)
    · simp only [hO, not_forall, not_not] at hO'
      obtain ⟨u, hu, rfl⟩ := hO'
      rw [p1 u hu, id, ite_eq_right hu]
  · by_cases hk : k = h.z' i
    · subst hk; exact hz l hkl
    · by_cases hl : l = h.z' i
      · subst hl
        obtain ⟨a, b, ha, hb, hab⟩ := hz k hkl.symm
        exact ⟨b, a, hb, ha, hab.symm⟩
      · exact ⟨_, _, p1 k hk, p1 l hl, h.adj_g hk hl hkl⟩

end Minors

/-! ### Connected sets -/

/-- Any two members of `A` are joined inside `A`. -/
def ConnIn {V : Type*} (S : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Reach S (fun v => v ∈ A) a b

lemma bond_of {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V} (hS : S.Connected) {A : Finset V}
    (h1 : ConnIn S A) (h2 : ConnIn S Aᶜ) {a b : V} (ha : a ∈ A) (hb : b ∉ A) : Bond S A := by
  refine ⟨h1, h2, ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_edge (I := fun v => v ∈ A) hS ha hb
  exact ⟨u, hu, v, mem_compl.2 hv, huv⟩

section Sides

variable {V V₀ ι : Type*} {U : ι → Type*} {G : SimpleGraph V} {G₀ : SimpleGraph V₀}
  {P : ∀ i, SimpleGraph (U i)} (h : TwoSum G G₀ P)

include h

/-- A connected set of the sum is connected in `P i`, if all outside `P i` may be replaced by `p`. -/
lemma lift_part (i : ι) {A : Finset V} {T : Finset (U i)} (hA : ConnIn G A)
    (hT : ∀ u ≠ h.z' i, u ∈ T ↔ h.g i u ∈ A) (p : U i)
    (hx : h.x' i ∈ T → Reach (P i) (fun v => v ∈ T) (h.x' i) p ∧ Reach (P i) (fun v => v ∈ T) p (h.x' i))
    (hy : h.y' i ∈ T → Reach (P i) (fun v => v ∈ T) (h.y' i) p ∧ Reach (P i) (fun v => v ∈ T) p (h.y' i))
    (hz : h.z' i ∈ T → h.x' i ∈ T ∨ h.y' i ∈ T) : ConnIn (P i) T := by
  obtain ⟨φ, p1, p2⟩ := h.exists_part i id fun _ => p
  have outer : ∀ a ∈ A, (∀ w ≠ h.z' i, h.g i w = a → w = h.x' i ∨ w = h.y' i) →
      Reach (P i) (fun v => v ∈ T) (φ a) p ∧ Reach (P i) (fun v => v ∈ T) p (φ a) := by
    intro a ha hw
    by_cases hex : ∃ w ≠ h.z' i, h.g i w = a
    · obtain ⟨w, hwz, rfl⟩ := hex
      rw [p1 w hwz, id]
      have hwT := (hT w hwz).2 ha
      rcases hw w hwz rfl with e | e <;> rw [e] at hwT ⊢
      exacts [hx hwT, hy hwT]
    · push Not at hex
      rw [p2 a hex]
      exact ⟨.refl, .refl⟩
  have step : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → Reach (P i) (fun v => v ∈ T) (φ a) (φ b) := by
    intro a ha b hb hab
    rcases (h.adj a b).1 hab with ⟨u, hu, v, hv, _, rfl, rfl⟩ | ⟨j, u, hu, v, hv, huv, rfl, rfl⟩
    · exact (outer _ ha fun w hw e => h.apart₀ i u w hu hw e.symm).1.trans
        (outer _ hb fun w hw e => h.apart₀ i v w hv hw e.symm).2
    · by_cases hij : i = j
      · subst hij
        rw [p1 u hu, p1 v hv]
        exact .single ⟨huv, (hT v hv).2 hb⟩
      · exact (outer _ ha fun w hw e => h.apart i j w u hij hw hu e).1.trans
          (outer _ hb fun w hw e => h.apart i j w v hij hw hv e).2
  have path : ∀ a b, Reach G (fun v => v ∈ A) a b → a ∈ A →
      Reach (P i) (fun v => v ∈ T) (φ a) (φ b) ∧ b ∈ A := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨.refl, ha⟩
    | tail _ hbc ih => exact ⟨ih.1.trans (step _ ih.2 _ hbc.2 hbc.1), hbc.2⟩
  have anchor : ∀ u ∈ T, ∃ v ∈ T, v ≠ h.z' i ∧ Reach (P i) (fun v => v ∈ T) u v ∧
      Reach (P i) (fun v => v ∈ T) v u := by
    intro u hu
    by_cases e : u = h.z' i
    · subst e
      rcases hz hu with hv | hv
      · exact ⟨_, hv, h.x'_ne i, .single ⟨h.adj_zx' i, hv⟩, .single ⟨(h.adj_zx' i).symm, hu⟩⟩
      · exact ⟨_, hv, h.y'_ne i, .single ⟨h.adj_zy' i, hv⟩, .single ⟨(h.adj_zy' i).symm, hu⟩⟩
    · exact ⟨u, hu, e, .refl, .refl⟩
  intro u hu v hv
  obtain ⟨u', hu', hz1, h1, _⟩ := anchor u hu
  obtain ⟨v', hv', hz2, _, h2⟩ := anchor v hv
  have huA := (hT u' hz1).1 hu'
  have key := (path _ _ (hA _ huA _ ((hT v' hz2).1 hv')) huA).1
  rw [p1 u' hz1, p1 v' hz2] at key
  exact (h1.trans key).trans h2

/-- The same for `G₀`: the interior of `P i` may be replaced by `z i`, or by the end that is in the set. -/
lemma lift₀ {A : Finset V} {T : Finset V₀} (hA : ConnIn G A) (hT : ∀ u, h.Old u → (u ∈ T ↔ h.f u ∈ A))
    (h1 : ∀ i, h.x i ∈ T → h.y i ∈ T → h.z i ∈ T) (hz : ∀ i, h.z i ∈ T → h.x i ∈ T ∨ h.y i ∈ T) :
    ConnIn G₀ T := by
  classical
  have hp : ∀ i, ∃ p, (h.x i ∈ T → Reach G₀ (fun v => v ∈ T) (h.x i) p ∧ Reach G₀ (fun v => v ∈ T) p (h.x i)) ∧
      (h.y i ∈ T → Reach G₀ (fun v => v ∈ T) (h.y i) p ∧ Reach G₀ (fun v => v ∈ T) p (h.y i)) := by
    intro i
    by_cases hx : h.x i ∈ T <;> by_cases hy : h.y i ∈ T
    · have := h1 i hx hy
      exact ⟨h.z i, fun _ => ⟨.single ⟨(h.adj_zx i).symm, this⟩, .single ⟨h.adj_zx i, hx⟩⟩,
        fun _ => ⟨.single ⟨(h.adj_zy i).symm, this⟩, .single ⟨h.adj_zy i, hy⟩⟩⟩
    · exact ⟨h.x i, fun _ => ⟨.refl, .refl⟩, fun e => absurd e hy⟩
    · exact ⟨h.y i, fun e => absurd e hx, fun _ => ⟨.refl, .refl⟩⟩
    · exact ⟨h.y i, fun e => absurd e hx, fun e => absurd e hy⟩
  choose p hx hy using hp
  obtain ⟨φ, p1, p2⟩ := h.exists_map id fun i _ => p i
  have part : ∀ i, ∀ u ≠ h.z' i, h.g i u ∈ A → Reach G₀ (fun v => v ∈ T) (φ (h.g i u)) (p i) ∧
      Reach G₀ (fun v => v ∈ T) (p i) (φ (h.g i u)) := by
    intro i u hu huA
    rcases h.new_or i u with e | rfl | rfl | hn
    · exact absurd e hu
    · rw [h.glue_x] at huA ⊢
      rw [p1 _ (h.x_old i)]
      exact hx i ((hT _ (h.x_old i)).2 huA)
    · rw [h.glue_y] at huA ⊢
      rw [p1 _ (h.y_old i)]
      exact hy i ((hT _ (h.y_old i)).2 huA)
    · rw [p2 i _ ⟨u, hn, rfl⟩]
      exact ⟨.refl, .refl⟩
  have step : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → Reach G₀ (fun v => v ∈ T) (φ a) (φ b) := by
    intro a ha b hb hab
    rcases (h.adj a b).1 hab with ⟨u, hu, v, hv, huv, rfl, rfl⟩ | ⟨j, u, hu, v, hv, _, rfl, rfl⟩
    · rw [p1 u hu, p1 v hv]
      exact .single ⟨huv, (hT v hv).2 hb⟩
    · exact (part j u hu ha).1.trans (part j v hv hb).2
  have path : ∀ a b, Reach G (fun v => v ∈ A) a b → a ∈ A →
      Reach G₀ (fun v => v ∈ T) (φ a) (φ b) ∧ b ∈ A := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨.refl, ha⟩
    | tail _ hbc ih => exact ⟨ih.1.trans (step _ ih.2 _ hbc.2 hbc.1), hbc.2⟩
  have anchor : ∀ u ∈ T, ∃ v ∈ T, h.Old v ∧ Reach G₀ (fun v => v ∈ T) u v ∧
      Reach G₀ (fun v => v ∈ T) v u := by
    intro u hu
    rcases h.old_or u with e | ⟨i, rfl⟩
    · exact ⟨u, hu, e, .refl, .refl⟩
    · rcases hz i hu with hv | hv
      · exact ⟨_, hv, h.x_old i, .single ⟨h.adj_zx i, hv⟩, .single ⟨(h.adj_zx i).symm, hu⟩⟩
      · exact ⟨_, hv, h.y_old i, .single ⟨h.adj_zy i, hv⟩, .single ⟨(h.adj_zy i).symm, hu⟩⟩
  intro u hu v hv
  obtain ⟨u', hu', hz1, h1, _⟩ := anchor u hu
  obtain ⟨v', hv', hz2, _, h2⟩ := anchor v hv
  have huA := (hT u' hz1).1 hu'
  have key := (path _ _ (hA _ huA _ ((hT v' hz2).1 hv')) huA).1
  rw [p1 u' hz1, p1 v' hz2] at key
  exact (h1.trans key).trans h2

/-- A connected set without `x i` and `y i` that meets the interior of `P i` is inside it. -/
lemma inside {A : Finset V} (hA : ConnIn G A) {i : ι} (hx : h.f (h.x i) ∉ A) (hy : h.f (h.y i) ∉ A) {a : V}
    (ha : a ∈ A) (hi : h.Int i a) : ∀ b ∈ A, h.Int i b := by
  intro b hb
  have hab := hA a ha b hb
  clear hb
  induction hab with
  | refl => exact hi
  | @tail b c _ hbc ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    obtain ⟨v, hv, rfl, _⟩ := h.inner_adj hu hbc.1
    rcases h.new_or i v with e | rfl | rfl | hn
    · exact absurd e hv
    · exact absurd (h.glue_x i ▸ hbc.2) hx
    · exact absurd (h.glue_y i ▸ hbc.2) hy
    · exact ⟨v, hn, rfl⟩

/-- If the ends of many parts are on different sides, the sum has a `K(2, t)` minor. -/
lemma split_model [Fintype V] [DecidableEq V] [Fintype V₀] [DecidableEq V₀] [∀ i, Fintype (U i)]
    (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i)) {A : Finset V} (hA : ConnIn G A)
    (hA' : ConnIn G Aᶜ) {A₀ : Finset V₀} (hT : ∀ u, h.Old u → (u ∈ A₀ ↔ h.f u ∈ A))
    (hz : ∀ i, h.z i ∈ A₀ ↔ h.f (h.x i) ∈ A) {Z : Finset ι}
    (hZ : ∀ i ∈ Z, ¬ (h.f (h.x i) ∈ A ↔ h.f (h.y i) ∈ A)) {t : ℕ} (ht : 1 ≤ t) (htZ : t ≤ #Z) :
    HasModel G (K2 t) := by
  classical
  obtain ⟨s, hs, hsZ⟩ : ∃ s : Fin t → ι, Function.Injective s ∧ ∀ k, s k ∈ Z :=
    ⟨fun k => (Z.equivFin.symm (Fin.castLE htZ k)).1, fun a b hab =>
      Fin.castLE_injective htZ (Z.equivFin.symm.injective (Subtype.ext hab)), fun k => (Z.equivFin.symm _).2⟩
  have ends : ∀ i ∈ Z, ∀ b : Bool, ∃ n, G₀.Adj (h.z i) n ∧ h.Old n ∧ (n ∈ A₀ ↔ b = true) := by
    intro i hi b
    have hx := hT _ (h.x_old i)
    have hy := hT _ (h.y_old i)
    have hi := hZ i hi
    by_cases hb : (h.x i ∈ A₀ ↔ b = true)
    · exact ⟨_, h.adj_zx i, h.x_old i, hb⟩
    · exact ⟨_, h.adj_zy i, h.y_old i, by tauto⟩
  have old_ns : ∀ u, h.Old u → ¬ ∃ k, h.z (s k) = u := fun u hu ⟨k, hk⟩ => hu ⟨_, hk⟩
  -- the two sides without the chosen vertices are connected
  have side : ∀ b : Bool, ConnIn G₀ {u | (u ∈ A₀ ↔ b = true) ∧ ¬ ∃ k, h.z (s k) = u} := by
    have nz : ∀ i, (h.f (h.x i) ∈ A ↔ h.f (h.y i) ∈ A) → ¬ ∃ k, h.z (s k) = h.z i := by
      rintro i hi ⟨k, hk⟩
      exact hZ _ (hsZ k) (h.z_inj hk ▸ hi)
    intro b
    have hc : ConnIn G (if b = true then A else Aᶜ) := by cases b <;> simpa
    refine h.lift₀ hc (fun u hu => ?_) (fun i hx hy => ?_) fun i hi => ?_
    · simp only [mem_filter, mem_univ, true_and, hT u hu]
      have := old_ns u hu
      cases b <;> simp [this]
    · simp only [mem_filter, mem_univ, true_and, hT _ (h.x_old i), hT _ (h.y_old i), hz i] at hx hy ⊢
      exact ⟨hx.1, nz i (by tauto)⟩
    · simp only [mem_filter, mem_univ, true_and, hT _ (h.x_old i), hz i] at hi ⊢
      exact .inl ⟨hi.1, old_ns _ (h.x_old i)⟩
  obtain ⟨φ, hφ⟩ := h.model₀ hP h4
  set ψ : V₀ → W t := fun u => if hu : ∃ k, h.z (s k) = u then leaf hu.choose else hub (decide (u ∈ A₀)) with hψ
  have leafy : ∀ k, ψ (h.z (s k)) = leaf k := by
    intro k
    have hk : ∃ k', h.z (s k') = h.z (s k) := ⟨k, rfl⟩
    have : hk.choose = k := hs (h.z_inj hk.choose_spec)
    simp only [hψ, dite_eq_left hk, this]
  have hubby : ∀ u, (¬ ∃ k, h.z (s k) = u) → ψ u = hub (decide (u ∈ A₀)) := fun u hu => dite_eq_right hu
  choose m m1 m2 m3 using ends (s ⟨0, ht⟩) (hsZ _)
  have hm : ∀ b, ψ (m b) = hub b := fun b => by
    rw [hubby _ (old_ns _ (m2 b))]
    have := m3 b
    cases b <;> simp_all
  refine ⟨ψ ∘ φ, model_trans hφ (model_of_root (Sum.elim (fun k => h.z (s k)) m) ?_ (fun u => ?_) ?_)⟩
  · rintro (k | b)
    exacts [leafy k, hm b]
  · by_cases hu : ∃ k, h.z (s k) = u
    · obtain ⟨k, rfl⟩ := hu
      rw [leafy]
      exact .refl
    · rw [hubby u hu]
      have := side (decide (u ∈ A₀)) u (by simpa using hu) (m (decide (u ∈ A₀)))
        (by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨m3 _, old_ns _ (m2 _)⟩)
      refine reach_mono this fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv
      rw [hubby v hv.2]
      have e : (v ∈ A₀ ↔ u ∈ A₀) := by simpa using hv.1
      simp only [e]
  · have lh : ∀ k b, ∃ u v, ψ u = leaf k ∧ ψ v = hub b ∧ G₀.Adj u v := by
      intro k b
      obtain ⟨n, n1, n2, n3⟩ := ends (s k) (hsZ k) b
      refine ⟨_, n, leafy k, ?_, n1⟩
      rw [hubby _ (old_ns _ n2)]
      cases b <;> simp_all
    rintro (k | b) (l | b') hkl
    · simp [K2] at hkl
    · exact lh k b'
    · obtain ⟨u, v, hu, hv, huv⟩ := lh l b
      exact ⟨v, u, hv, hu, huv.symm⟩
    · simp [K2] at hkl

end Sides

end TwoSum

/-! ### Orders of 2-sums -/

section Order

variable {V V₀ ι : Type*} {U : ι → Type*} [Fintype V] [DecidableEq V] [Fintype V₀] [DecidableEq V₀] [Fintype ι]
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {G : SimpleGraph V} {G₀ : SimpleGraph V₀}
  {P : ∀ i, SimpleGraph (U i)}

open TwoSum

/-- **Orders of 2-sums.** Replace each `z i` in the order of `G₀` by the interior of `P i`, in the order of `P i`
cut open at `z' i`. Only parts whose ends are on different sides of a bond are crossed in addition to the order
of `G₀`, and there are fewer than `t` of them. -/
theorem twoSum_kLe (h : TwoSum G G₀ P) {κ t : ℕ} (ht : 1 ≤ t) (hG : TwoConn G₀) (hP : ∀ i, TwoConn (P i))
    (h4 : ∀ i, 4 ≤ Fintype.card (U i)) (hK : ¬ HasModel G (K2 t)) (h0 : KLe G₀ κ) (hi : ∀ i, KLe (P i) κ) :
    KLe G (κ + (t - 1) * κ) := by
  classical
  obtain ⟨l₀, n₀, m₀, k₀⟩ := h0
  choose l n m k using hi
  choose r hr hrc using fun i => exists_open (m i (h.z' i))
  obtain ⟨B, B1, B2⟩ := h.exists_ext (fun u => [h.f u])
    fun i => ((r i).filter fun u => decide (h.New i u)).map (h.g i)
  have hrn : ∀ i, (r i).Nodup := fun i => ((hr i).nodup_iff.2 (n i)).of_cons
  have hrm : ∀ i u, u ≠ h.z' i → u ∈ r i := fun i u hu => by
    have := (hr i).mem_iff.2 (m i u)
    exact (List.mem_cons.1 this).resolve_left hu
  have memB : ∀ i v, v ∈ B (h.z i) ↔ h.Int i v := by
    intro i v
    rw [B2]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, TwoSum.Int]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu.2, e⟩, fun ⟨u, hu, e⟩ => ⟨u, ⟨hrm i u hu.1, hu⟩, e⟩⟩
  -- a part is crossed as often as its order
  have block : ∀ (A : Finset V) (i : ι) (T : Finset (U i)), (∀ u ≠ h.z' i, u ∈ T ↔ h.g i u ∈ A) →
      Bond (P i) T → chg (sd T (h.z' i)) ((B (h.z i)).map (sd A)) (sd T (h.z' i)) ≤ κ := by
    intro A i T hT hb
    have : (B (h.z i)).map (sd A) = ((r i).filter fun u => decide (h.New i u)).map (sd T) := by
      rw [B2, List.map_map]
      refine List.map_congr_left fun u hu => ?_
      have hn : h.New i u := by simpa using (List.mem_filter.1 hu).2
      exact (sd_eq (hT u hn.1)).symm
    rw [this]
    refine (chg_sublist (List.filter_sublist.map _) _ _).trans ?_
    rw [hrc]
    exact k i T hb
  have total : ∀ (A : Finset V) (e : V₀ → Bool) (Z : Finset ι), (∀ u, h.Old u → e u = sd A (h.f u)) →
      (∀ i ∉ Z, chg (e (h.z i)) ((B (h.z i)).map (sd A)) (e (h.z i)) = 0) →
      (∀ i ∈ Z, chg (e (h.z i)) ((B (h.z i)).map (sd A)) (e (h.z i)) ≤ κ) → ∀ c l', l₀ = c :: l' →
      crossings (l₀.flatMap B) A ≤ chg (e c) (l'.map e) (e c) + #Z * κ := by
    intro A e Z h1 h2 h3 c l' hl
    refine (crossings_le _ A (e c)).trans ?_
    rw [List.map_flatMap]
    refine (chg_flatMap e (fun u => (B u).map (sd A)) l₀ (e c) (e c)).trans (Nat.add_le_add ?_ ?_)
    · rw [hl]; simp [chg]
    · rw [← List.sum_toFinset _ n₀, ← sum_subset (s₁ := Z.image h.z)]
      · refine (sum_le_card_nsmul _ _ κ fun u hu => ?_).trans ?_
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
          exact h3 i hi
        · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ card_image_le
      · exact fun u _ => List.mem_toFinset.2 (m₀ u)
      · intro u _ hu
        rcases h.old_or u with ho | ⟨i, rfl⟩
        · rw [B1 u ho, h1 u ho]; simp [chg]
        · exact h2 i fun hi => hu (mem_image_of_mem _ hi)
  -- one side inside a part
  have small : ∀ (A : Finset V) (i : ι) (a : V), a ∈ A → ConnIn G A → ConnIn G Aᶜ → (∀ a ∈ A, h.Int i a) →
      crossings (l₀.flatMap B) A ≤ κ := by
    intro A i a ha hA hA' hin
    obtain ⟨c, l', hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (m₀ (h.z i)))
    have hold : ∀ u, h.Old u → h.f u ∉ A := fun u hu hm => h.int_ne_f (hin _ hm) hu rfl
    set T : Finset (U i) := {u | u ≠ h.z' i ∧ h.g i u ∈ A} with hT'
    have hT : ∀ u ≠ h.z' i, u ∈ T ↔ h.g i u ∈ A := fun u hu => by simp [hT', hu]
    have zT : h.z' i ∉ T := by simp [hT']
    have xT : h.x' i ∉ T := fun e => hold _ (h.x_old i) (h.glue_x i ▸ (hT _ (h.x'_ne i)).1 e)
    have yT : h.y' i ∉ T := fun e => hold _ (h.y_old i) (h.glue_y i ▸ (hT _ (h.y'_ne i)).1 e)
    obtain ⟨w, hw, rfl⟩ := hin a ha
    have hb : Bond (P i) T := by
      refine bond_of (hP i).conn (h.lift_part i hA hT (h.z' i) (fun e => absurd e xT) (fun e => absurd e yT)
        fun e => absurd e zT) (h.lift_part i hA' (fun u hu => ?_) (h.z' i) (fun e => ?_) (fun e => ?_)
        fun _ => .inl (mem_compl.2 xT)) ((hT w hw.1).2 ha) zT
      · rw [mem_compl, mem_compl, hT u hu]
      · exact ⟨.single ⟨(h.adj_zx' i).symm, mem_compl.2 zT⟩, .single ⟨h.adj_zx' i, e⟩⟩
      · exact ⟨.single ⟨(h.adj_zy' i).symm, mem_compl.2 zT⟩, .single ⟨h.adj_zy' i, e⟩⟩
    have := total A (fun _ => false) {i} (fun u hu => (sd_false (hold u hu)).symm) (fun j hj => ?_)
      (fun j hj => ?_) c l' hl
    · refine this.trans ?_
      rw [chg_const]
      · simp
      · intro d hd
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd
        rfl
    · refine chg_const _ _ fun d hd => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hd
      refine sd_false fun hvA => hj (mem_singleton.2 ?_)
      exact h.int_unique ((memB j v).1 hv) (hin v hvA)
    · obtain rfl := mem_singleton.1 hj
      have := block A j T hT hb
      rwa [sd_false zT] at this
  refine ⟨l₀.flatMap B, List.nodup_flatMap.2 ⟨fun u _ => ?_, ?_⟩, fun v => ?_, fun A hA => ?_⟩
  · rcases h.old_or u with ho | ⟨i, rfl⟩
    · rw [B1 u ho]; simp
    · rw [B2]
      refine List.Nodup.map_on (fun a ha b hb e => ?_) ((hrn i).filter _)
      have ha' : h.New i a := by simpa using (List.mem_filter.1 ha).2
      have hb' : h.New i b := by simpa using (List.mem_filter.1 hb).2
      exact h.g_inj i a b ha'.1 hb'.1 e
  · refine List.Pairwise.imp (fun {u v} huv => ?_) n₀
    intro a ha hb
    rcases h.old_or u with ho | ⟨i, rfl⟩ <;> rcases h.old_or v with ho' | ⟨j, rfl⟩
    · rw [B1 u ho, List.mem_singleton] at ha
      rw [B1 v ho', List.mem_singleton] at hb
      exact huv (h.f_inj u v ho ho' (ha.symm.trans hb))
    · rw [B1 u ho, List.mem_singleton] at ha
      exact h.int_ne_f ((memB j a).1 hb) ho ha.symm
    · rw [B1 v ho', List.mem_singleton] at hb
      exact h.int_ne_f ((memB i a).1 ha) ho' hb.symm
    · exact huv (congrArg h.z (h.int_unique ((memB i a).1 ha) ((memB j a).1 hb)))
  · rw [List.mem_flatMap]
    rcases h.cases v with ⟨u, hu, rfl⟩ | ⟨i, hi⟩
    · exact ⟨u, m₀ u, by rw [B1 u hu]; simp⟩
    · exact ⟨h.z i, m₀ _, (memB i v).2 hi⟩
  · have hl : ConnIn G A := hA.left
    have hr : ConnIn G Aᶜ := hA.right
    obtain ⟨a, ha, b, hb, _⟩ := hA.adj
    by_cases hI : ∃ i, ∀ a ∈ A, h.Int i a
    · obtain ⟨i, hi⟩ := hI
      exact (small A i a ha hl hr hi).trans (Nat.le_add_right _ _)
    by_cases hI' : ∃ i, ∀ a ∈ Aᶜ, h.Int i a
    · obtain ⟨i, hi⟩ := hI'
      rw [← crossings_compl]
      exact (small Aᶜ i b hb hr (by rwa [compl_compl]) hi).trans (Nat.le_add_right _ _)
    push Not at hI hI'
    set A₀ : Finset V₀ := {u | (h.Old u ∧ h.f u ∈ A) ∨ ∃ i, u = h.z i ∧ h.f (h.x i) ∈ A} with hA₀
    have old : ∀ u, h.Old u → (u ∈ A₀ ↔ h.f u ∈ A) := by
      intro u hu
      simp only [hA₀, mem_filter, mem_univ, true_and]
      exact ⟨fun e => e.elim And.right fun ⟨i, e, _⟩ => absurd e (h.old_ne hu i), fun e => .inl ⟨hu, e⟩⟩
    have zed : ∀ i, h.z i ∈ A₀ ↔ h.f (h.x i) ∈ A := by
      intro i
      simp only [hA₀, mem_filter, mem_univ, true_and]
      refine ⟨fun e => ?_, fun e => .inr ⟨i, rfl, e⟩⟩
      rcases e with e | ⟨j, e, e'⟩
      · exact absurd rfl (h.old_ne e.1 i)
      · rwa [h.z_inj e]
    have hx : ∀ i, h.x i ∈ A₀ ↔ h.f (h.x i) ∈ A := fun i => old _ (h.x_old i)
    -- each side has a vertex of `G₀`
    have some : ∀ A : Finset V, ConnIn G A → (∃ a, a ∈ A) → (∀ i, ∃ a ∈ A, ¬ h.Int i a) →
        ∃ u, h.Old u ∧ h.f u ∈ A := by
      rintro A hA ⟨a, ha⟩ hn
      rcases h.cases a with ⟨u, hu, rfl⟩ | ⟨i, hi⟩
      · exact ⟨u, hu, ha⟩
      · by_cases hx : h.f (h.x i) ∈ A
        · exact ⟨_, h.x_old i, hx⟩
        by_cases hy : h.f (h.y i) ∈ A
        · exact ⟨_, h.y_old i, hy⟩
        · obtain ⟨b, hb, hb'⟩ := hn i
          exact absurd (h.inside hA hx hy ha hi b hb) hb'
    obtain ⟨u, hu, huA⟩ := some A hl ⟨a, ha⟩ hI
    obtain ⟨v, hv, hvA⟩ := some Aᶜ hr ⟨b, hb⟩ hI'
    have bond₀ : Bond G₀ A₀ := by
      refine bond_of hG.conn (h.lift₀ hl old (fun i h1 _ => (zed i).2 ((hx i).1 h1))
        fun i hi => .inl ((hx i).2 ((zed i).1 hi))) (h.lift₀ hr (fun u hu => ?_) (fun i h1 _ => ?_) fun i hi => ?_)
        ((old u hu).2 huA) fun e => mem_compl.1 hvA ((old v hv).1 e)
      · rw [mem_compl, mem_compl, old u hu]
      · rw [mem_compl, zed, ← hx]; exact mem_compl.1 h1
      · rw [mem_compl, zed, ← hx] at hi; exact .inl (mem_compl.2 hi)
    set Z : Finset ι := {i | ¬ (h.f (h.x i) ∈ A ↔ h.f (h.y i) ∈ A)} with hZ'
    have hZ : ∀ i, i ∈ Z ↔ ¬ (h.f (h.x i) ∈ A ↔ h.f (h.y i) ∈ A) := fun i => by simp [hZ']
    have card : #Z ≤ t - 1 := by
      by_contra hc
      exact hK (h.split_model hP h4 hl hr old zed (fun i hi => (hZ i).1 hi) ht (by omega))
    obtain ⟨c, l', hl'⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (m₀ u))
    have := total A (sd A₀) Z (fun u hu => sd_eq (old u hu)) (fun i hi => ?_) (fun i hi => ?_) c l' hl'
    · rw [← crossings_cons, ← hl'] at this
      exact this.trans (Nat.add_le_add (k₀ A₀ bond₀) (Nat.mul_le_mul_right _ card))
    · have hi : h.f (h.x i) ∈ A ↔ h.f (h.y i) ∈ A := by by_contra e; exact hi ((hZ i).2 e)
      refine chg_const _ _ fun d hd => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
      have hw := (memB i w).1 hw
      refine sd_eq ?_
      rw [zed]
      by_cases hxA : h.f (h.x i) ∈ A
      · refine ⟨fun _ => hxA, fun _ => ?_⟩
        by_contra hwA
        obtain ⟨b, hb, hb'⟩ := hI' i
        exact hb' (h.inside hr (by simpa using hxA) (by simpa using hi.1 hxA) (mem_compl.2 hwA) hw b hb)
      · refine ⟨fun hwA => ?_, fun e => absurd e hxA⟩
        obtain ⟨b, hb, hb'⟩ := hI i
        exact absurd (h.inside hl hxA (fun e => hxA (hi.2 e)) hwA hw b hb) hb'
    · have hi := (hZ i).1 hi
      set T : Finset (U i) := {u | (u ≠ h.z' i ∧ h.g i u ∈ A) ∨ (u = h.z' i ∧ h.f (h.x i) ∈ A)} with hT'
      have hT : ∀ u ≠ h.z' i, u ∈ T ↔ h.g i u ∈ A := fun u hu => by simp [hT', hu]
      have zT : h.z' i ∈ T ↔ h.f (h.x i) ∈ A := by simp [hT']
      have xT : h.x' i ∈ T ↔ h.f (h.x i) ∈ A := by rw [hT _ (h.x'_ne i), h.glue_x]
      have yT : h.y' i ∈ T ↔ ¬ h.f (h.x i) ∈ A := by rw [hT _ (h.y'_ne i), h.glue_y]; tauto
      have hTc : ∀ u ≠ h.z' i, u ∈ Tᶜ ↔ h.g i u ∈ Aᶜ := fun u hu => by rw [mem_compl, mem_compl, hT u hu]
      have hb : Bond (P i) T := by
        by_cases hxA : h.f (h.x i) ∈ A
        · have hx := xT.2 hxA
          have hy : h.y' i ∉ T := fun e => yT.1 e hxA
          exact bond_of (hP i).conn (h.lift_part i hl hT (h.x' i) (fun _ => ⟨.refl, .refl⟩) (fun e => absurd e hy)
            fun _ => .inl hx) (h.lift_part i hr hTc (h.y' i) (fun e => absurd hx (mem_compl.1 e))
            (fun _ => ⟨.refl, .refl⟩) fun _ => .inr (mem_compl.2 hy)) hx hy
        · have hy := yT.2 hxA
          have hx : h.x' i ∉ T := fun e => hxA (xT.1 e)
          exact bond_of (hP i).conn (h.lift_part i hl hT (h.y' i) (fun e => absurd e hx) (fun _ => ⟨.refl, .refl⟩)
            fun _ => .inr hy) (h.lift_part i hr hTc (h.x' i) (fun _ => ⟨.refl, .refl⟩)
            (fun e => absurd hy (mem_compl.1 e)) fun _ => .inl (mem_compl.2 hx)) hy hx
      have := block A i T hT hb
      rwa [sd_eq (zT.trans (zed i).symm)] at this

/-- The first summand is a minor of the 2-sum. -/
theorem twoSum_model₀ (h : TwoSum G G₀ P) (hP : ∀ i, TwoConn (P i)) (h4 : ∀ i, 4 ≤ Fintype.card (U i)) :
    HasModel G G₀ := h.model₀ hP h4

/-- The other summands are minors of the 2-sum. If `G₀` is a triangle, this is false: the 2-sum has fewer
vertices than `P i`. -/
theorem twoSum_model (h : TwoSum G G₀ P) (hG : TwoConn G₀) (hP : ∀ i, TwoConn (P i))
    (h4 : ∀ i, 4 ≤ Fintype.card (U i)) (h0 : 4 ≤ Fintype.card V₀) (i : ι) : HasModel G (P i) :=
  h.model hG hP h4 h0 i

end Order

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.twoSum_kLe
#print axioms TourSuperclass.Universal.twoSum_model₀
#print axioms TourSuperclass.Universal.twoSum_model
