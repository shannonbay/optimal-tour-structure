import TourSuperclass.Bonds

/-!
Definitions shared by the parts of the sufficient direction (`open/edge_addition/UNIVERSAL.md`, "Which graphs
have one good tour"): cyclic orders that cross every bond a bounded number of times, and 2-connectedness.
-/

open Finset

namespace TourSuperclass

open Winding

namespace Universal

open Classical in
/-- How often the cyclic order `l` changes sides of the cut `A`. -/
noncomputable def crossings {V : Type*} (l : List V) (A : Finset V) : ℕ :=
  (carcs l).countP fun p => decide ¬ (p.1 ∈ A ↔ p.2 ∈ A)

/-- Some cyclic order of all vertices crosses every bond at most `k` times. -/
def KLe {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l) ∧ ∀ A, Bond S A → crossings l A ≤ k

/-- `H` is a minor of `S`, with branch sets that cover `S`. -/
def HasModel {V K : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V) (H : SimpleGraph K) : Prop :=
  ∃ φ, Model S H φ

/-- At least three vertices, connected, and connected without any one vertex. -/
structure TwoConn {V : Type*} [Fintype V] (S : SimpleGraph V) : Prop where
  card : 3 ≤ Fintype.card V
  conn : S.Connected
  del : ∀ v, (S.induce {x | x ≠ v}).Connected

lemma KLe.mono {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V} {k k' : ℕ} (h : KLe S k)
    (hk : k ≤ k') : KLe S k' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, fun A hA => (h3 A hA).trans hk⟩

lemma cross_le_crossings {V : Type*} [DecidableEq V] (l : List V) (A : Finset V) :
    cross (edgeSet (carcs l)) A ≤ crossings l A := by
  classical
  unfold cross crossings edgeSet
  generalize carcs l = L
  rw [List.countP_eq_length_filter]
  refine (card_le_card (t := ((L.filter fun p => decide ¬ (p.1 ∈ A ↔ p.2 ∈ A)).map
    fun p => s(p.1, p.2)).toFinset) ?_).trans ((List.toFinset_card_le _).trans (by simp))
  intro e he
  simp only [mem_filter, List.mem_toFinset, List.mem_map] at he ⊢
  obtain ⟨⟨⟨a, b⟩, hp, rfl⟩, ⟨u, hu, huA⟩, w, hw, hwA⟩ := he
  refine ⟨(a, b), ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨hp, ?_⟩
  simp only [Sym2.mem_iff] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- An order that crosses every bond at most `k` times is a tour that does. -/
theorem KLe.tour {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V} {k : ℕ} (h : KLe S k)
    (hV : 3 ≤ Fintype.card V) : ∃ C : Finset (Sym2 V), IsTour C ∧ ∀ A, Bond S A → cross C A ≤ k := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨edgeSet (carcs l), tour_of_list h1 h2 ?_, fun A hA => (cross_le_crossings l A).trans (h3 A hA)⟩
  have : (univ : Finset V) ⊆ l.toFinset := fun x _ => List.mem_toFinset.2 (h2 x)
  exact hV.trans ((card_le_card this).trans (List.toFinset_card_le l))

end Universal

end TourSuperclass
