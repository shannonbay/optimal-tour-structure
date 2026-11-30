import TourSuperclass.Weights

/-! Lemma 1 is not vacuous: the instance `python closed/engulfment/counterexample_family.py show 5 3`. -/

open Finset

namespace TourSuperclass.Example

abbrev V := ZMod 5

def P : Finset (Sym2 V) := {s(0, 1), s(1, 4), s(4, 3), s(3, 2)}
def F : Finset (Sym2 V) :=
  {s(0, 1), s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}
def e : Sym2 V := s(2, 0)

instance : DecidableEq V := inferInstanceAs (DecidableEq (Fin 5))

lemma tourC : IsTour (insert e P) :=
  ⟨5, inferInstance, Equiv.swap 2 4, by norm_num, by decide⟩

lemma feasibleF : Feasible 3 F :=
  ⟨by decide, ⟨_, ⟨5, inferInstance, Equiv.refl _, by norm_num, rfl⟩, by decide⟩, by decide⟩

theorem counterexample_5_3 :
    IsUniqueMin (theWeight P F e) IsTour (insert e P) ∧
    IsUniqueMin (theWeight P F e) (Feasible 3) F ∧ ¬ insert e P ⊆ F :=
  lemma1 (by decide) (by decide) tourC feasibleF (by decide)

end TourSuperclass.Example

#print axioms TourSuperclass.Example.counterexample_5_3
