import Mathlib

/-!
Cyclic lists and the forward distance around a circle, for `open/tour_blocking/TOUR_BLOCKING.md`.
-/

open Finset

namespace TourSuperclass.Winding

variable {V : Type*}

/-- Steps of the path `x, l, y`. -/
def arcs : V → List V → V → List (V × V)
  | x, [], y => [(x, y)]
  | x, z :: l, y => (x, z) :: arcs z l y

/-- Steps of a cyclic list. -/
def carcs : List V → List (V × V)
  | [] => []
  | x :: l => arcs x l x

/-- Total cost of a list of steps. -/
def cost {R : Type*} [AddCommMonoid R] (c : V → V → R) (L : List (V × V)) : R :=
  (L.map fun p => c p.1 p.2).sum

@[simp] lemma cost_nil {R : Type*} [AddCommMonoid R] (c : V → V → R) : cost c [] = 0 := rfl

@[simp] lemma cost_cons {R : Type*} [AddCommMonoid R] (c : V → V → R) (p : V × V) (L) :
    cost c (p :: L) = c p.1 p.2 + cost c L := by simp [cost]

@[simp] lemma cost_append {R : Type*} [AddCommMonoid R] (c : V → V → R) (L L') :
    cost c (L ++ L') = cost c L + cost c L' := by simp [cost]

lemma cost_perm {R : Type*} [AddCommMonoid R] (c : V → V → R) {L L' : List (V × V)}
    (h : L.Perm L') : cost c L = cost c L' := (h.map _).sum_eq

lemma arcs_append (x : V) (A : List V) (z : V) (B : List V) (y : V) :
    arcs x (A ++ z :: B) y = arcs x A z ++ arcs z B y := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => simp [arcs, ih]

lemma map_fst_arcs (x : V) (l : List V) (y : V) : (arcs x l y).map Prod.fst = x :: l := by
  induction l generalizing x with
  | nil => rfl
  | cons a A ih => simp [arcs, ih]

lemma map_snd_arcs (x : V) (l : List V) (y : V) : (arcs x l y).map Prod.snd = l ++ [y] := by
  induction l generalizing x with
  | nil => rfl
  | cons a A ih => simp [arcs, ih]

lemma arcs_reverse (x : V) (l : List V) (y : V) :
    arcs y l.reverse x = ((arcs x l y).map Prod.swap).reverse := by
  induction l generalizing x with
  | nil => rfl
  | cons a A ih => simp [arcs_append, arcs, ih]

lemma mem_arcs_split {x : V} {l : List V} {y u u' : V} (h : (u, u') ∈ arcs x l y) :
    ∃ A B, x :: l ++ [y] = A ++ u :: u' :: B := by
  induction l generalizing x with
  | nil =>
    simp only [arcs, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl⟩
  | cons a l ih =>
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], l ++ [y], rfl⟩
    · obtain ⟨A, B, e⟩ := ih h
      exact ⟨x :: A, B, by simpa using e⟩

/-- Rotation of a cyclic list. -/
def Rot (t t' : List V) : Prop := ∃ A B, t = A ++ B ∧ t' = B ++ A

lemma Rot.perm {t t' : List V} (h : Rot t t') : t.Perm t' := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  exact List.perm_append_comm

lemma Rot.carcs {t t' : List V} (h : Rot t t') : (carcs t).Perm (carcs t') := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  cases A with
  | nil => simp
  | cons a A =>
    cases B with
    | nil => simp
    | cons b B =>
      simp only [Winding.carcs, List.cons_append, arcs_append]
      exact List.perm_append_comm

/-- A window of the closed path either is everything or can be rotated to the front. -/
lemma window_rot {x : V} {l A B mid : List V} {u u' : V}
    (h : x :: l ++ [x] = A ++ u :: (mid ++ u' :: B)) :
    (u = x ∧ u' = x ∧ l = mid) ∨ ∃ rest, Rot (x :: l) (u :: (mid ++ u' :: rest)) := by
  rcases List.eq_nil_or_concat B with rfl | ⟨B', b, rfl⟩
  · have h' : (x :: l) ++ [x] = (A ++ u :: mid) ++ [u'] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    have hu' : x = u' := by simpa using h2
    subst hu'
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1
      exact Or.inl ⟨h1.1.symm, rfl, h1.2⟩
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr ⟨A, x :: A, u :: mid, by simp, by simp⟩
  · have h' : (x :: l) ++ [x] = (A ++ u :: (mid ++ u' :: B')) ++ [b] := by simpa using h
    obtain ⟨h1, _⟩ := List.append_inj' h' rfl
    refine Or.inr ⟨B' ++ A, A, u :: (mid ++ u' :: B'), h1, by simp⟩

lemma arc_rot {t : List V} (ht : 2 ≤ t.length) {u u' : V} (h : (u, u') ∈ carcs t) :
    ∃ rest, Rot t (u :: u' :: rest) := by
  cases t with
  | nil => simp at ht
  | cons x l =>
    obtain ⟨A, B, e⟩ := mem_arcs_split h
    rcases window_rot (mid := []) (by simpa using e) with ⟨_, _, h3⟩ | h
    · simp [h3] at ht
    · simpa using h

lemma mem_rot {t : List V} {x : V} (h : x ∈ t) : ∃ l, Rot t (x :: l) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  exact ⟨B ++ A, A, x :: B, rfl, by simp⟩

/-- If no step goes from `A` to `B`, there are at most as many `A` as non-`B`. -/
lemma count_arcs {x : V} {l : List V} {y : V} (A B : V → Bool)
    (h : ∀ p ∈ arcs x l y, ¬ (A p.1 = true ∧ B p.2 = true)) :
    (x :: l).countP A ≤ (l ++ [y]).countP fun z => !B z := by
  rw [← map_fst_arcs x l y, ← map_snd_arcs x l y, List.countP_map, List.countP_map]
  refine List.countP_mono_left fun p hp hA => ?_
  have := h p hp
  simp only [Function.comp] at hA ⊢
  cases hB : B p.2
  · rfl
  · exact absurd ⟨hA, hB⟩ this

lemma count_carcs {t : List V} (A B : V → Bool)
    (h : ∀ p ∈ carcs t, ¬ (A p.1 = true ∧ B p.2 = true)) :
    t.countP A ≤ t.countP fun z => !B z := by
  cases t with
  | nil => simp
  | cons x l =>
    refine (count_arcs A B h).trans (le_of_eq ?_)
    exact List.Perm.countP_eq _ (List.perm_append_singleton x l)

/-- Forward distance around a circle of `N` places. -/
structure Circ (N : ℕ) (d : V → V → ℕ) : Prop where
  self : ∀ x, d x x = 0
  add : ∀ x y, x ≠ y → d x y + d y x = N
  tri : ∀ x y z, d x y + d y z = d x z ∨ d x y + d y z = d x z + N

variable {N : ℕ} {d : V → V → ℕ}

lemma path_mod (hc : Circ N d) (x : V) (l : List V) (y : V) :
    ∃ k, cost d (arcs x l y) = d x y + k * N ∧ k ≤ l.length := by
  induction l generalizing x with
  | nil => exact ⟨0, by simp [arcs], by simp⟩
  | cons z l ih =>
    obtain ⟨k, hk, hl⟩ := ih z
    rcases hc.tri x z y with h | h
    · exact ⟨k, by simp only [arcs, cost_cons, hk]; omega, by simp; omega⟩
    · exact ⟨k + 1, by simp only [arcs, cost_cons, hk, add_mul]; omega, by simp; omega⟩

lemma path_le (hc : Circ N d) (x : V) (l : List V) (y : V) :
    cost d (arcs x l y) ≤ d x y + l.length * N := by
  obtain ⟨k, h, hk⟩ := path_mod hc x l y
  rw [h]
  have := Nat.mul_le_mul_right N hk
  omega

lemma le_path (hc : Circ N d) (x : V) (l : List V) (y : V) :
    d x y ≤ cost d (arcs x l y) := by
  obtain ⟨k, h, _⟩ := path_mod hc x l y
  omega

lemma cycle_mod (hc : Circ N d) (t : List V) : ∃ k, cost d (carcs t) = k * N := by
  cases t with
  | nil => exact ⟨0, by simp [carcs]⟩
  | cons x l =>
    obtain ⟨k, h, _⟩ := path_mod hc x l x
    exact ⟨k, by simp [carcs, h, hc.self]⟩

lemma le_cycle (hc : Circ N d) {t : List V} (hn : t.Nodup) (ht : 2 ≤ t.length) :
    N ≤ cost d (carcs t) := by
  match t, ht with
  | x :: y :: l, _ =>
    have hxy : x ≠ y := by
      intro h; subst h; simp at hn
    have h1 := le_path hc y l x
    have h2 := hc.add x y hxy
    simp only [carcs, arcs, cost_cons]
    omega

open Classical in
/-- `1` for steps that do not pass over `v`. -/
noncomputable def miss (d : V → V → ℕ) (v x y : V) : ℕ := if d x v + d v y = d x y then 0 else 1

lemma miss_eq (hc : Circ N d) (v x y : V) : d x v + d v y = d x y + miss d v x y * N := by
  unfold miss
  split_ifs with h
  · omega
  · rcases hc.tri x v y with h' | h'
    · exact absurd h' h
    · omega

/-- Telescoping: steps passing over `v`. -/
lemma miss_path (hc : Circ N d) (v x : V) (l : List V) (y : V) (hl : v ∉ l) :
    cost d (arcs x l y) + cost (miss d v) (arcs x l y) * N = d x v + d v y + l.length * N := by
  induction l generalizing x with
  | nil => have := miss_eq hc v x y; simp [arcs]; omega
  | cons z l ih =>
    simp only [List.mem_cons, not_or] at hl
    have h1 := ih z hl.2
    have h2 := miss_eq hc v x z
    have h3 := hc.add z v (Ne.symm hl.1)
    simp only [arcs, cost_cons, List.length_cons, add_mul] at *
    omega

lemma miss_cycle (hc : Circ N d) (v : V) {t : List V} (ht : t ≠ []) (hv : v ∉ t) :
    cost d (carcs t) + cost (miss d v) (carcs t) * N = t.length * N := by
  cases t with
  | nil => exact absurd rfl ht
  | cons x l =>
    simp only [List.mem_cons, not_or] at hv
    have h1 := miss_path hc v x l x hv.2
    have h2 := hc.add x v (Ne.symm hv.1)
    simp only [carcs, List.length_cons, add_mul] at *
    omega

/-- Either some window between consecutive good vertices is free, or every window costs. -/
lemma window (c : V → V → ℕ) (good : V → Bool) (y : V) (hy : good y = true) :
    ∀ (n : ℕ) (l : List V) (x : V), l.length ≤ n → good x = true →
      (∃ A B mid u u', x :: l ++ [y] = A ++ u :: (mid ++ u' :: B) ∧ good u = true ∧
        good u' = true ∧ (∀ z ∈ mid, good z = false) ∧ cost c (arcs u mid u') = 0) ∨
      (x :: l).countP good ≤ cost c (arcs x l y) := by
  intro n
  induction n with
  | zero =>
    intro l x hl hx
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    by_cases h : cost c (arcs x [] y) = 0
    · exact Or.inl ⟨[], [], [], x, y, rfl, hx, hy, by simp, h⟩
    · right; simp only [List.countP_cons, hx, List.countP_nil, ite_true]; omega
  | succ n ih =>
    intro l x hl hx
    by_cases hall : ∀ z ∈ l, good z = false
    · by_cases h : cost c (arcs x l y) = 0
      · exact Or.inl ⟨[], [], l, x, y, by simp, hx, hy, hall, h⟩
      · right
        have : l.countP good = 0 := List.countP_eq_zero.2 fun z hz => by simp [hall z hz]
        simp only [List.countP_cons, hx, this, ite_true]; omega
    · push Not at hall
      obtain ⟨mid, u', l', rfl, hu', hmid⟩ : ∃ mid u' l', l = mid ++ u' :: l' ∧ good u' = true ∧
          ∀ z ∈ mid, good z = false := by
        clear ih hl
        induction l with
        | nil => simp at hall
        | cons a l ihl =>
          cases ha : good a
          · obtain ⟨z, hz, hz'⟩ := hall
            have : ∃ z ∈ l, good z ≠ false := by
              rcases List.mem_cons.1 hz with rfl | hz
              · exact absurd ha hz'
              · exact ⟨z, hz, hz'⟩
            obtain ⟨mid, u', l', rfl, h1, h2⟩ := ihl this
            refine ⟨a :: mid, u', l', rfl, h1, fun z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz
            · exact ha
            · exact h2 z hz
          · exact ⟨[], a, l, rfl, ha, by simp⟩
      by_cases h : cost c (arcs x mid u') = 0
      · exact Or.inl ⟨[], l' ++ [y], mid, x, u', by simp, hx, hu', hmid, h⟩
      · rcases ih l' u' (by simp at hl; omega) hu' with ⟨A, B, m, u, w, e, h1⟩ | h2
        · refine Or.inl ⟨x :: mid ++ A, B, m, u, w, ?_, h1⟩
          have : u' :: (l' ++ [y]) = A ++ u :: (m ++ w :: B) := by simpa using e
          simp [this]
        · right
          have : mid.countP good = 0 := List.countP_eq_zero.2 fun z hz => by simp [hmid z hz]
          rw [arcs_append, cost_append]
          simp only [List.countP_cons, List.countP_append, this, hx, ite_true] at h2 ⊢
          omega

end TourSuperclass.Winding
