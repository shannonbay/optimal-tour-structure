import TourSuperclass.Augment
import TourSuperclass.TwoSum

/-!
Small instances of the definitions that `DingStructure` uses: a fan, a strip that lacks an edge, an augmentation
and a 2-sum. They show that these definitions can be satisfied.
-/

namespace TourSuperclass

namespace Universal

namespace Examples

instance {n : ℕ} (i j : Fin n) : Decidable (CycAdj i j) := by unfold CycAdj; infer_instance

instance {n : ℕ} (a b x : Fin n) : Decidable (Between a b x) := by unfold Between; infer_instance

instance {n : ℕ} (a b c d : Fin n) : Decidable (Crosses a b c d) := by unfold Crosses; infer_instance

instance {n : ℕ} (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] (i j : Fin n) : Decidable (Chord S i j) := by
  unfold Chord; infer_instance

/-- The cycle with four vertices. -/
def C4 : SimpleGraph (Fin 4) where
  Adj x y := CycAdj x y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel C4.Adj := fun x y => inferInstanceAs (Decidable (CycAdj x y))

/-- The 4-cycle with one chord. -/
def D4 : SimpleGraph (Fin 4) where
  Adj x y := CycAdj x y ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel D4.Adj := fun x y =>
  inferInstanceAs (Decidable (CycAdj x y ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)))

/-- The complete graph with four vertices. -/
def K4 : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel K4.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y))

lemma typeOne_D4 : TypeOne D4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma typeOne_K4 : TypeOne K4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A fan with center `0`. -/
def fan : Piece where
  n := 4
  three := by omega
  graph := D4
  typeOne := typeOne_D4
  a := 0
  b := 1
  c := 3
  d := 0
  ab := by decide
  cd := by decide
  ne := by decide
  kind := .inl rfl
  path := {x | x = 0}
  path_cycle := by
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  chord := by
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  removed := ∅
  removed_sub := Set.empty_subset _
  removed_fan := fun _ => rfl
  degree := by
    simp only [SimpleGraph.deleteEdges_empty]
    decide +kernel

/-- A strip with two crossing chords that lacks the edge `01`. -/
def strip : Piece where
  n := 4
  three := by omega
  graph := K4
  typeOne := typeOne_K4
  a := 0
  b := 1
  c := 2
  d := 3
  ab := by decide
  cd := by decide
  ne := by decide
  kind := .inr (by decide)
  path := {x | x = 1 ∨ x = 2}
  path_cycle := by
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  chord := by
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  removed := {s(0, 1)}
  removed_sub := fun e he => .inl he
  removed_fan := fun h => absurd h (by decide)
  degree := by
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    decide +kernel

/-- A strip can lack an edge. -/
example : strip.a ≠ strip.d ∧ strip.removed.Nonempty := ⟨by decide, _, rfl⟩

/-- A fan is an augmentation of three vertices. -/
def augmentation : Augmentation D4 3 where
  Q := {0, 1, 3}
  card := by decide
  base := ⊥
  base_mem := fun _ _ h => h.elim
  J := 1
  piece := fun _ => fan
  emb := fun _ => Function.Embedding.refl (Fin 4)
  corner := by
    intro _
    show ∀ x : Fin 4, x ∈ ({0, 1, 3} : Finset (Fin 4)) ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 0
    decide +kernel
  disjoint := fun j k _ _ _ _ => Subsingleton.elim j k
  cover := fun v => .inr ⟨0, v, rfl⟩
  adj := by
    intro u v
    constructor
    · intro h
      exact .inr ⟨0, u, v, ⟨h, fun h => h.1⟩, rfl, rfl⟩
    · rintro (h | ⟨_, x, y, h, rfl, rfl⟩)
      · exact h.elim
      · exact h.1
  share := fun j k h => absurd (Subsingleton.elim j k) h

/-- The strip is an augmentation of four vertices. -/
def augmentation' : Augmentation strip.shape 4 where
  Q := Finset.univ
  card := by decide
  base := ⊥
  base_mem := fun _ _ h => h.elim
  J := 1
  piece := fun _ => strip
  emb := fun _ => Function.Embedding.refl (Fin 4)
  corner := by
    intro _
    show ∀ x : Fin 4, x ∈ (Finset.univ : Finset (Fin 4)) ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3
    decide +kernel
  disjoint := fun j k _ _ _ _ => Subsingleton.elim j k
  cover := fun v => .inr ⟨0, v, rfl⟩
  adj := by
    intro u v
    constructor
    · intro h
      exact .inr ⟨0, u, v, h, rfl, rfl⟩
    · rintro (h | ⟨_, x, y, h, rfl, rfl⟩)
      · exact h.elim
      · exact h
  share := fun j k h => absurd (Subsingleton.elim j k) h

/-- The 2-sum of two 4-cycles is a 4-cycle. -/
def twoSum : TwoSum (ι := Unit) C4 C4 (fun _ => C4) where
  z := fun _ => 0
  x := fun _ => 1
  y := fun _ => 3
  z' := fun _ => 0
  x' := fun _ => 1
  y' := fun _ => 3
  z_inj := fun _ _ _ => rfl
  z_apart := fun _ _ => by decide +kernel
  x_ne_y := fun _ => by decide
  nbr := fun _ => by decide +kernel
  x_ne_y' := fun _ => by decide
  nbr' := fun _ => by decide +kernel
  f := id
  g := fun _ => ![2, 1, 0, 3]
  f_inj := fun _ _ _ _ h => h
  g_inj := fun _ => by decide +kernel
  glue_x := fun _ => by decide
  glue_y := fun _ => by decide
  apart₀ := by
    intro _
    simp only [Set.range_const, Set.mem_singleton_iff, id_eq]
    decide +kernel
  apart := fun i j _ _ h => absurd (Subsingleton.elim i j) h
  cover := by
    simp only [Set.range_const, Set.mem_singleton_iff, id_eq]
    decide +kernel
  adj := by
    simp only [Set.range_const, Set.mem_singleton_iff, id_eq]
    decide +kernel

end Examples

end Universal

end TourSuperclass

#print axioms TourSuperclass.Universal.Examples.augmentation
#print axioms TourSuperclass.Universal.Examples.augmentation'
#print axioms TourSuperclass.Universal.Examples.twoSum
