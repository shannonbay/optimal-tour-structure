import TourSuperclass.Star

/-!
Seven vertices, one of them missing exactly three edges: the only case of the proposition on forests
in `open/tour_blocking/TOUR_BLOCKING.md` that is settled by a finite check (in the kernel).
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

/-- Two hubs `u`, `w`, and every other vertex is missing an edge to one of them. -/
def DSt {V : Type*} [DecidableEq V] (H : V → V → Prop) [DecidableRel H] (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ¬ H u w ∧ 3 ≤ #(nb H S u) ∧ 3 ≤ #(nb H S w) ∧
    ∀ x ∈ S, x ≠ u → x ≠ w → ¬ H u x ∨ ¬ H w x

namespace Seven

/-- Sublists with at most `k` elements. -/
def subs {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, a :: l => subs (k + 1) l ++ (subs k l).map (a :: ·)

lemma nil_mem_subs {α : Type*} (k : ℕ) (l : List α) : [] ∈ subs k l := by
  induction l with
  | nil => cases k <;> simp [subs]
  | cons a l ih => cases k <;> simp [subs, ih]

lemma mem_subs {α : Type*} {l' l : List α} (h : l'.Sublist l) : ∀ k, l'.length ≤ k → l' ∈ subs k l := by
  induction h with
  | slnil => intro k _; exact nil_mem_subs k []
  | cons a h ih =>
    intro k hk
    cases k with
    | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)]; exact nil_mem_subs _ _
    | succ k => simp only [subs, List.mem_append]; exact Or.inl (ih _ hk)
  | cons_cons a h ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [subs, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih k (by simpa using hk), rfl⟩

def r6 : List ℕ := [1, 2, 3, 4, 5, 6]

def prs : List (ℕ × ℕ) := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6),
  (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def code (p : ℕ × ℕ) : ℕ := 7 * p.1 + p.2

def mask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => Nat.lor (mask l) (Nat.pow 2 (code p))

lemma testBit_mask {p : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : p ∈ l) : (mask l).testBit (code p) = true := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    show (mask l ||| 2 ^ code q).testBit (code p) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr (by rw [Nat.testBit_two_pow_self])
    · exact Or.inl (ih h)

/-- The tour `m`: from `0` through the vertices in `m`, then through the others. -/
def order (m : ℕ) : List ℕ := r6.filter (fun i => m.testBit i) ++ r6.filter (fun i => !m.testBit i)

def sort2 (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

def tourMask (m : ℕ) : ℕ := mask ((arcs 0 (order m) 0).map sort2)

/-- The 64 tours and their edges. -/
def tab : List (ℕ × ℕ) := [
  (0, 2207646876226), (2, 2207646876226), (4, 2207646746180), (6, 2207646876226),
  (8, 2207613453896), (10, 2207613584450), (12, 2207613324356), (14, 2207646876226),
  (16, 2199090498128), (18, 2199090759746), (20, 2199090629700), (22, 2199124181570),
  (24, 2199057336904), (26, 2199057597506), (28, 2199056947268), (30, 2207646876226),
  (32, 17213559392), (34, 17214083138), (36, 17213953092), (38, 17281057346), (40, 17247244872),
  (42, 17247765570), (44, 17247115332), (46, 25837044290), (48, 8724288080), (50, 8724809794),
  (52, 8724419652), (54, 8791523906), (56, 8624542280), (58, 8625062978), (60, 8623632452),
  (62, 2207646876226), (64, 8623628896), (66, 8624676898), (68, 8624546852), (70, 8758755874),
  (72, 8724423208), (74, 8725464098), (76, 8724293668), (78, 25904153122), (80, 17247117872),
  (82, 17248159778), (84, 17247249444), (86, 17381458466), (88, 17213956648), (90, 17214997538),
  (92, 17213567012), (94, 2216236810786), (96, 2199056949808), (98, 2199057993746),
  (100, 2199057343508), (102, 2199191552530), (104, 2199090635288), (106, 2199091676178),
  (108, 2199090505748), (110, 2216270365202), (112, 2207613329944), (114, 2207614371850),
  (116, 2207613461516), (118, 2207747670538), (120, 2207646753292), (122, 2207647794182),
  (124, 2207646883846), (126, 2207646876226)]

/-- The missing edges. -/
def miss0 (A : List ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := A.map (fun a => (0, a)) ++ E

/-- Pairs not inside `A`. -/
def cand (A : List ℕ) : List (ℕ × ℕ) := prs.filter fun p => !(A.contains p.1 && A.contains p.2)

/-- Some `w` is missing from `0`, and every other vertex is missing from `0` or `w`. -/
def cover (A : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  r6.any fun w => A.contains w &&
    r6.all fun x => x == w || A.contains x || E.contains (sort2 (x, w))

/-- A set of vertices each with two missing edges inside the set. -/
def cyclic (A : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  (subs 7 [0, 1, 2, 3, 4, 5, 6]).any fun T => !T.isEmpty && T.all fun i =>
    Nat.ble 2 (T.filter fun j => i != j && (miss0 A E).contains (sort2 (i, j))).length

def ok (A : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  (tab.any fun t => Nat.beq (Nat.land t.2 (mask (miss0 A E))) 0) || cover A E || cyclic A E

theorem tab_ok : (tab.all fun t => Nat.beq (tourMask t.1) t.2) = true := by decide +kernel

theorem all_ok : ((subs 3 r6).all fun A => A.length != 3 || (subs 3 (cand A)).all fun E => ok A E) =
    true := by
  decide +kernel

end Seven

end TourSuperclass.Winding

#print axioms TourSuperclass.Winding.Seven.all_ok
