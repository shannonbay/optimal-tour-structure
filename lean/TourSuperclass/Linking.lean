import TourSuperclass.ForestTour

/-!
The linking lemma of `open/edge_addition/ONE_TWO.md`: a fixed sparse graph `Z`, depending only on a
division of the vertices into `M` blocks, links any set of disjoint paths covering all vertices into a
tour. If there are `p` paths, at most `p + 4M` edges of the tour are not edges of the paths.

`Z` joins vertices in the same block and in consecutive blocks.
-/

open Finset

namespace TourSuperclass

open Winding

set_option linter.unusedSectionVars false

namespace Linking

variable {V : Type*} [DecidableEq V] {R : V → V → Prop} {c : V → V → ℕ}

/-- Cost of the steps inside a path. -/
def ic (c : V → V → ℕ) : List V → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => c x y + ic c (y :: l)

lemma ic_append {p q : List V} {a b : V} (ha : p.getLast? = some a) (hb : q.head? = some b) :
    ic c (p ++ q) = ic c p + c a b + ic c q := by
  induction p with
  | nil => simp at ha
  | cons x p ih =>
    cases p with
    | nil =>
      simp at ha
      subst ha
      cases q with
      | nil => simp at hb
      | cons y q => simp at hb; subst hb; simp [ic]
    | cons y p =>
      rw [List.getLast?_cons_cons] at ha
      have := ih ha
      simp only [List.cons_append, ic] at this ⊢
      omega

lemma ic_reverse (hc : ∀ x y, c x y = c y x) (p : List V) : ic c p.reverse = ic c p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p =>
      rw [List.reverse_cons, ic_append (a := y) (b := x) (by simp) rfl, ih]
      simp only [ic]
      rw [hc y x]; omega

lemma cost_arcs (x : V) (l : List V) (y z : V) (h : (x :: l).getLast? = some z) :
    cost c (arcs x l y) = ic c (x :: l) + c z y := by
  induction l generalizing x with
  | nil => simp at h; subst h; simp [arcs, ic]
  | cons w l ih =>
    rw [List.getLast?_cons_cons] at h
    simp only [arcs, cost_cons, ic]
    rw [ih w h]; omega

/-- `e` is an end of the path `p`. -/
def End (e : V) (p : List V) : Prop := p.head? = some e ∨ p.getLast? = some e

lemma End.mem {e : V} {p : List V} (h : End e p) : e ∈ p := by
  rcases h with h | h
  · exact List.mem_of_head? h
  · exact List.mem_of_getLast? h

/-- A set of disjoint paths covering `L₀`, of total cost at most `K`. -/
structure Pc (R : V → V → Prop) (c : V → V → ℕ) (L₀ : List V) (K : ℕ) (Ps : List (List V)) :
    Prop where
  ne : ∀ p ∈ Ps, p ≠ []
  pm : Ps.flatten.Perm L₀
  ch : ∀ p ∈ Ps, p.IsChain R
  cst : (Ps.map (ic c)).sum + Ps.length ≤ K

variable {L₀ : List V} {K : ℕ}

lemma Pc.perm {Ps Qs : List (List V)} (h : Pc R c L₀ K Ps) (hp : Ps.Perm Qs) : Pc R c L₀ K Qs :=
  ⟨fun p hp' => h.ne p (hp.mem_iff.2 hp'), hp.flatten.symm.trans h.pm,
    fun p hp' => h.ch p (hp.mem_iff.2 hp'),
    by rw [← (hp.map _).sum_eq, ← hp.length_eq]; exact h.cst⟩

/-- Join the last vertex of `p` to the first vertex of `q`. -/
lemma Pc.join {p q : List V} {Ps : List (List V)} (h : Pc R c L₀ K (p :: q :: Ps)) {a b : V}
    (ha : p.getLast? = some a) (hb : q.head? = some b) (hR : R a b) (hc : c a b ≤ 1) :
    Pc R c L₀ K ((p ++ q) :: Ps) := by
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_, ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · simp [h.ne p (by simp)]
    · exact h.ne r (by simp [hr])
  · have := h.pm
    simpa using this
  · rcases List.mem_cons.1 hr with rfl | hr
    · rw [List.isChain_append]
      refine ⟨h.ch p (by simp), h.ch q (by simp), fun x hx y hy => ?_⟩
      rw [ha] at hx; rw [hb] at hy
      simp at hx hy
      subst hx hy; exact hR
    · exact h.ch r (by simp [hr])
  · have := h.cst
    simp only [List.map_cons, List.sum_cons, List.length_cons, ic_append ha hb] at this ⊢
    omega

lemma Pc.rev {p : List V} {Ps : List (List V)} (hR : ∀ x y, R x y → R y x)
    (hc : ∀ x y, c x y = c y x) (h : Pc R c L₀ K (p :: Ps)) : Pc R c L₀ K (p.reverse :: Ps) := by
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_, ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · simp [h.ne p (by simp)]
    · exact h.ne r (by simp [hr])
  · refine List.Perm.trans ?_ h.pm
    simp only [List.flatten_cons]
    exact (List.reverse_perm p).append_right _
  · rcases List.mem_cons.1 hr with rfl | hr
    · rw [List.isChain_reverse]
      exact (h.ch p (by simp)).imp fun a b hab => hR _ _ hab
    · exact h.ch r (by simp [hr])
  · have := h.cst
    simpa [ic_reverse hc] using this

lemma End.rev {e : V} {p : List V} : End e p.reverse ↔ End e p := by
  unfold End; rw [List.head?_reverse, List.getLast?_reverse]; exact or_comm

/-- Join two paths at given ends. -/
lemma Pc.joinEnds {p q : List V} {Ps : List (List V)} (hR : ∀ x y, R x y → R y x)
    (hc : ∀ x y, c x y = c y x) (h : Pc R c L₀ K (p :: q :: Ps)) {a b : V} (ha : End a p)
    (hb : End b q) (hab : R a b) (hc1 : c a b ≤ 1) :
    ∃ r, Pc R c L₀ K (r :: Ps) ∧ ∀ e, End e r → End e p ∨ End e q := by
  obtain ⟨p', hp', hpe, hpl⟩ : ∃ p', Pc R c L₀ K (p' :: q :: Ps) ∧ (∀ e, End e p' → End e p) ∧
      p'.getLast? = some a := by
    rcases ha with ha | ha
    · exact ⟨p.reverse, h.rev hR hc, fun e he => End.rev.1 he, by rw [List.getLast?_reverse]; exact ha⟩
    · exact ⟨p, h, fun _ he => he, ha⟩
  obtain ⟨q', hq', hqe, hqh⟩ : ∃ q', Pc R c L₀ K (p' :: q' :: Ps) ∧ (∀ e, End e q' → End e q) ∧
      q'.head? = some b := by
    rcases hb with hb | hb
    · exact ⟨q, hp', fun _ he => he, hb⟩
    · exact ⟨q.reverse, ((hp'.perm (List.Perm.swap _ _ _)).rev hR hc).perm (List.Perm.swap _ _ _),
        fun e he => End.rev.1 he, by rw [List.head?_reverse]; exact hb⟩
  refine ⟨p' ++ q', hq'.join hpl hqh hab hc1, fun e he => ?_⟩
  have n1 : p' ≠ [] := by rintro rfl; simp at hpl
  have n2 : q' ≠ [] := by rintro rfl; simp at hqh
  rcases he with he | he
  · rw [List.head?_append_of_ne_nil _ n1] at he
    exact Or.inl (hpe e (Or.inl he))
  · rw [List.getLast?_append_of_ne_nil _ n2] at he
    exact Or.inr (hqe e (Or.inr he))

/-- Same block or consecutive blocks. -/
def Close (blk : V → ℕ) (a b : V) : Prop := blk a ≤ blk b + 1 ∧ blk b ≤ blk a + 1

variable {blk : V → ℕ}

/-- Clear block `i`: afterwards no path ends in it. -/
lemma clear (hR : ∀ x y, R x y → R y x) (hc : ∀ x y, c x y = c y x) (hc1 : ∀ x y, c x y ≤ 1)
    (hRc : ∀ x y, x ≠ y → Close blk x y → R x y) (hL : L₀.Nodup) {M i : ℕ} {u w : ℕ → V}
    (hu : ∀ k < M, blk (u k) = k) (hw : ∀ k < M, blk (w k) = k) (huw : ∀ k < M, u k ≠ w k)
    (hi : i + 1 < M) :
    ∀ (n : ℕ) (Ps : List (List V)), Ps.length = n → Pc R c L₀ K Ps →
      (∀ p ∈ Ps, ∀ e, End e p → i ≤ blk e) →
      (∀ k, i < k → k < M → [u k] ∈ Ps ∧ [w k] ∈ Ps) →
      ∃ Ps', Pc R c L₀ K Ps' ∧ (∀ p ∈ Ps', ∀ e, End e p → i + 1 ≤ blk e) ∧
        ∀ k, i + 1 < k → k < M → [u k] ∈ Ps' ∧ [w k] ∈ Ps' := by
  intro n
  induction n with
  | zero =>
    intro Ps hn _ _ hs
    have : Ps = [] := List.length_eq_zero_iff.1 hn
    have := (hs (i + 1) (by omega) hi).1
    simp_all
  | succ n ih =>
    intro Ps hn h he hs
    have hdis : ∀ {Qs : List (List V)} {p q : List V}, Pc R c L₀ K (p :: q :: Qs) →
        ∀ a ∈ p, ∀ b ∈ q, a ≠ b := by
      intro Qs p q hQ a ha b hb
      have := hQ.pm.nodup_iff.2 hL
      rw [List.flatten_cons, List.nodup_append] at this
      exact this.2.2 a ha b (by simp [hb])
    by_cases h1 : ∃ p ∈ Ps, ∃ e, End e p ∧ blk e = i
    swap
    · refine ⟨Ps, h, fun p hp e hpe => ?_, fun k hk hkM => hs k (by omega) hkM⟩
      have := he p hp e hpe
      have : blk e ≠ i := fun h' => h1 ⟨p, hp, e, hpe, h'⟩
      omega
    obtain ⟨p, hp, x, hx, hxi⟩ := h1
    have hperm := List.perm_cons_erase hp
    have hP := h.perm hperm
    set Qs := Ps.erase p with hQs
    have hQl : Qs.length = n := by
      have := hperm.length_eq; simp at this; omega
    -- the reserved vertices are not `p`
    have hsing : ∀ k, i < k → k < M → [u k] ∈ Qs ∧ [w k] ∈ Qs := by
      intro k hk hkM
      have key : ∀ v, blk v = k → [v] ∈ Ps → [v] ∈ Qs := fun v hv hmem => by
        rcases List.mem_cons.1 (hperm.mem_iff.1 hmem) with e | e
        · exfalso
          have := hx.mem
          rw [← e] at this
          simp at this
          rw [this] at hxi; omega
        · exact e
      exact ⟨key _ (hu k hkM) (hs k hk hkM).1, key _ (hw k hkM) (hs k hk hkM).2⟩
    have heP : ∀ q ∈ p :: Qs, ∀ e, End e q → i ≤ blk e := fun q hq => he q (hperm.mem_iff.2 hq)
    by_cases h2 : ∃ q ∈ Qs, ∃ e, End e q ∧ blk e = i
    · -- join two paths that end in block `i`
      obtain ⟨q, hq, y, hy, hyi⟩ := h2
      have hperm2 := List.perm_cons_erase hq
      have hP2 := hP.perm (hperm2.cons p)
      have hxy := hdis hP2 x hx.mem y hy.mem
      obtain ⟨r, hr, hre⟩ := hP2.joinEnds hR hc hx hy
        (hRc x y hxy ⟨by omega, by omega⟩) (hc1 x y)
      refine ih (r :: Qs.erase q) ?_ hr (fun s hs' e hse => ?_) (fun k hk hkM => ?_)
      · have := hperm2.length_eq; simp at this ⊢; omega
      · rcases List.mem_cons.1 hs' with rfl | hs'
        · rcases hre e hse with h' | h'
          · exact heP p (by simp) e h'
          · exact heP q (by simp [hq]) e h'
        · exact heP s (List.mem_cons_of_mem _ (List.mem_of_mem_erase hs')) e hse
      · have key : ∀ v, blk v = k → [v] ∈ Qs → [v] ∈ r :: Qs.erase q := fun v hv hmem => by
          rcases List.mem_cons.1 (hperm2.mem_iff.1 hmem) with e | e
          · exfalso
            have := hy.mem
            rw [← e] at this
            simp at this
            rw [this] at hyi; omega
          · exact List.mem_cons_of_mem _ e
        exact ⟨key _ (hu k hkM) (hsing k hk hkM).1, key _ (hw k hkM) (hsing k hk hkM).2⟩
    · -- only `p` ends in block `i`: lead its ends to block `i + 1`
      have hge : ∀ q ∈ Qs, ∀ e, End e q → i + 1 ≤ blk e := fun q hq e hqe => by
        have := heP q (by simp [hq]) e hqe
        have : blk e ≠ i := fun h' => h2 ⟨q, hq, e, hqe, h'⟩
        omega
      obtain ⟨su, sw⟩ := hsing (i + 1) (by omega) hi
      have hub := hu _ hi
      have hwb := hw _ hi
      have pu := List.perm_cons_erase su
      have sw' : [w (i + 1)] ∈ Qs.erase [u (i + 1)] :=
        (List.mem_erase_of_ne (by simpa using (huw _ hi).symm)).2 sw
      have pw := List.perm_cons_erase sw'
      set Q1 := Qs.erase [u (i + 1)] with hQ1
      set Q2 := Q1.erase [w (i + 1)] with hQ2
      have hs1 : ∀ k, i + 1 < k → k < M → [u k] ∈ Q2 ∧ [w k] ∈ Q2 := by
        intro k hk hkM
        have key : ∀ v, blk v = k → [v] ∈ Qs → [v] ∈ Q2 := fun v hv hmem => by
          have n1 : v ≠ u (i + 1) := fun e => by rw [e, hub] at hv; omega
          have n2 : v ≠ w (i + 1) := fun e => by rw [e, hwb] at hv; omega
          exact (List.mem_erase_of_ne (by simpa using n2)).2
            ((List.mem_erase_of_ne (by simpa using n1)).2 hmem)
        exact ⟨key _ (hu k hkM) (hsing k (by omega) hkM).1, key _ (hw k hkM) (hsing k (by omega) hkM).2⟩
      have hQ1s : ∀ q ∈ Q1, q ∈ Qs := fun q hq => List.mem_of_mem_erase hq
      have hQ2s : ∀ q ∈ Q2, q ∈ Q1 := fun q hq => List.mem_of_mem_erase hq
      obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := by
        cases p with
        | nil => exact absurd rfl (h.ne [] hp)
        | cons a l => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, p.getLast? = some b := by
        cases hl : p.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hl) (h.ne p hp)
        | some b => exact ⟨b, rfl⟩
      have hai := heP p (by simp) a (Or.inl ha)
      have hbi := heP p (by simp) b (Or.inr hb)
      have hpn : p ≠ [] := h.ne p hp
      -- prepend `u` if needed
      obtain ⟨p', Qa, hPa, hpa, hpb, hQa⟩ : ∃ (p' : List V) (Qa : List (List V)), Pc R c L₀ K (p' :: Qa) ∧
          (∀ e, p'.head? = some e → i + 1 ≤ blk e) ∧ p'.getLast? = some b ∧
          (Qa = Qs ∨ Qa = Q1) := by
        by_cases hab : blk a = i
        · have hP1 := (hP.perm (pu.cons p)).perm (List.Perm.swap _ _ _)
          have hne := hdis hP1 (u (i + 1)) (by simp) a (End.mem (Or.inl ha))
          refine ⟨[u (i + 1)] ++ p, Q1, hP1.join (a := u (i + 1)) rfl ha
            (hRc _ _ hne ⟨by omega, by omega⟩) (hc1 _ _), fun e he' => ?_, ?_, Or.inr rfl⟩
          · simp at he'; rw [← he', hub]
          · rw [List.getLast?_append_of_ne_nil _ hpn]; exact hb
        · exact ⟨p, Qs, hP, fun e he' => by
            rw [ha] at he'; simp at he'; subst he'; omega, hb, Or.inl rfl⟩
      -- append `w` if needed
      have hwQa : [w (i + 1)] ∈ Qa := by
        rcases hQa with rfl | rfl
        · exact sw
        · exact sw'
      have hQaQ : ∀ q ∈ Qa, q ∈ Qs := by
        rcases hQa with rfl | rfl
        · exact fun q hq => hq
        · exact hQ1s
      have hQ2Qa : ∀ q ∈ Q2, q ∈ Qa := by
        rcases hQa with rfl | rfl
        · exact fun q hq => hQ1s q (hQ2s q hq)
        · exact hQ2s
      by_cases hbb : blk b = i
      · have pq := List.perm_cons_erase hwQa
        have hP2 := hPa.perm (pq.cons p')
        have hne := hdis hP2 b (List.mem_of_getLast? hpb) (w (i + 1)) (by simp)
        have hP3 := hP2.join hpb (b := w (i + 1)) rfl (hRc _ _ hne ⟨by omega, by omega⟩) (hc1 _ _)
        refine ⟨_, hP3, fun q hq e hqe => ?_, fun k hk hkM => ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · rcases hqe with hqe | hqe
            · rw [List.head?_append_of_ne_nil _ (by rintro rfl; simp at hpb)] at hqe
              exact hpa e hqe
            · rw [gl] at hqe; simp at hqe; rw [← hqe, hwb]
          · exact hge q (hQaQ q (List.mem_of_mem_erase hq)) e hqe
        · have key : ∀ v, blk v = k → [v] ∈ Q2 → [v] ∈ Qa.erase [w (i + 1)] := fun v hv hmem => by
            have n2 : v ≠ w (i + 1) := fun e => by rw [e, hwb] at hv; omega
            exact (List.mem_erase_of_ne (by simpa using n2)).2 (hQ2Qa _ hmem)
          exact ⟨List.mem_cons_of_mem _ (key _ (hu k hkM) (hs1 k hk hkM).1),
            List.mem_cons_of_mem _ (key _ (hw k hkM) (hs1 k hk hkM).2)⟩
      · refine ⟨_, hPa, fun q hq e hqe => ?_, fun k hk hkM => ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · rcases hqe with hqe | hqe
            · exact hpa e hqe
            · rw [hpb] at hqe; simp at hqe; subst hqe; omega
          · exact hge q (hQaQ q hq) e hqe
        · exact ⟨List.mem_cons_of_mem _ (hQ2Qa _ (hs1 k hk hkM).1),
            List.mem_cons_of_mem _ (hQ2Qa _ (hs1 k hk hkM).2)⟩

/-- If all paths end in the last block, they can be joined into one. -/
lemma finish (hR : ∀ x y, R x y → R y x) (hc : ∀ x y, c x y = c y x) (hc1 : ∀ x y, c x y ≤ 1)
    (hRc : ∀ x y, x ≠ y → Close blk x y → R x y) (hL : L₀.Nodup) {m : ℕ} :
    ∀ (n : ℕ) (Ps : List (List V)), Ps.length = n + 1 → Pc R c L₀ K Ps →
      (∀ p ∈ Ps, ∀ e, End e p → blk e = m) →
      ∃ p, Pc R c L₀ K [p] ∧ ∀ e, End e p → blk e = m := by
  intro n
  induction n with
  | zero =>
    intro Ps hn h he
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hn
    exact ⟨p, h, he p (by simp)⟩
  | succ n ih =>
    intro Ps hn h he
    match Ps, hn with
    | p :: q :: Qs, hn =>
      have hpn := h.ne p (by simp)
      have hqn := h.ne q (by simp)
      obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := by
        cases p with
        | nil => exact absurd rfl hpn
        | cons a l => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, q.head? = some b := by
        cases q with
        | nil => exact absurd rfl hqn
        | cons b l => exact ⟨b, rfl⟩
      have hne : a ≠ b := by
        have := h.pm.nodup_iff.2 hL
        rw [List.flatten_cons, List.nodup_append] at this
        exact this.2.2 a (List.mem_of_head? ha) b (by simp [List.mem_of_head? hb])
      have ea := he p (by simp) a (Or.inl ha)
      have eb := he q (by simp) b (Or.inl hb)
      obtain ⟨r, hr, hre⟩ := h.joinEnds hR hc (Or.inl ha) (Or.inl hb)
        (hRc a b hne ⟨by omega, by omega⟩) (hc1 a b)
      refine ih (r :: Qs) (by simp at hn ⊢; omega) hr fun s hs e hse => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · rcases hre e hse with h' | h'
        · exact he p (by simp) e h'
        · exact he q (by simp) e h'
      · exact he s (by simp [hs]) e hse

/-- Cut a vertex out of its path: two more paths at most. -/
lemma cut {Ps : List (List V)} (h : Pc R c L₀ K Ps) {v : V} (hv : v ∈ L₀) :
    ∃ Ps', Pc R c L₀ (K + 2) Ps' ∧ [v] ∈ Ps' ∧ ∀ x, [x] ∈ Ps → [x] ∈ Ps' := by
  obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 (h.pm.mem_iff.2 hv)
  have hperm := List.perm_cons_erase hp
  have hP := h.perm hperm
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hvp
  have hch := hP.ch _ (List.mem_cons_self)
  have hcA : A.IsChain R := hch.infix ⟨[], v :: B, by simp⟩
  have hcB : B.IsChain R := hch.infix ⟨A ++ [v], [], by simp⟩
  have hic : ic c A + ic c B ≤ ic c (A ++ v :: B) := by
    have h1 : ic c B ≤ ic c (v :: B) := by
      cases B with
      | nil => simp [ic]
      | cons b B => simp [ic]
    rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
    · simpa [ic] using h1
    · rw [ic_append (a := a) (b := v) (by simp) rfl]; omega
  let N : List (List V) := ([A, [v], B].filter fun l => !l.isEmpty)
  have hNm : ∀ l, l ∈ N ↔ (l = A ∨ l = [v] ∨ l = B) ∧ l ≠ [] := fun l => by
    simp [N]
  refine ⟨N ++ Ps.erase (A ++ v :: B), ⟨fun q hq => ?_, ?_, fun q hq => ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact ((hNm q).1 hq).2
    · exact hP.ne q (List.mem_cons_of_mem _ hq)
  · refine List.Perm.trans ?_ hP.pm
    rw [List.flatten_append, List.flatten_cons]
    refine List.Perm.append_right _ ?_
    have : N.flatten = A ++ v :: B := by
      cases A <;> cases B <;> simp [N]
    rw [this]
  · rcases List.mem_append.1 hq with hq | hq
    · rcases ((hNm q).1 hq).1 with rfl | rfl | rfl
      · exact hcA
      · exact List.isChain_singleton _
      · exact hcB
    · exact hP.ch q (List.mem_cons_of_mem _ hq)
  · have h1 := hP.cst
    have h2 : (N.map (ic c)).sum = ic c A + ic c B := by
      cases A <;> cases B <;> simp [N, ic]
    have h3 : N.length ≤ 3 := by
      refine (List.length_filter_le _ _).trans ?_
      simp
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_append, List.sum_append,
      List.length_append] at h1 ⊢
    omega
  · exact List.mem_append_left _ ((hNm _).2 ⟨Or.inr (Or.inl rfl), by simp⟩)
  · rcases List.mem_cons.1 (hperm.mem_iff.1 hx) with e | e
    · refine List.mem_append_left _ ((hNm _).2 ⟨?_, by simp⟩)
      have : v ∈ [x] := by rw [e]; simp
      simp at this
      exact Or.inr (Or.inl (by rw [this]))
    · exact List.mem_append_right _ e

lemma cuts {Ps : List (List V)} (h : Pc R c L₀ K Ps) (S : List V) (hS : ∀ v ∈ S, v ∈ L₀) :
    ∃ Ps', Pc R c L₀ (K + 2 * S.length) Ps' ∧ (∀ v ∈ S, [v] ∈ Ps') ∧ ∀ x, [x] ∈ Ps → [x] ∈ Ps' := by
  induction S with
  | nil => exact ⟨Ps, by simpa using h, by simp, fun _ hx => hx⟩
  | cons v S ih =>
    obtain ⟨Qs, q1, q2, q3⟩ := ih fun x hx => hS x (List.mem_cons_of_mem _ hx)
    obtain ⟨Rs, r1, r2, r3⟩ := cut q1 (hS v (by simp))
    refine ⟨Rs, ?_, fun x hx => ?_, fun x hx => r3 x (q3 x hx)⟩
    · have e : K + 2 * (v :: S).length = K + 2 * S.length + 2 := by simp; ring
      rw [e]; exact r1
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact r2
      · exact r3 x (q2 x hx)

/-- Consecutive in one of the paths. -/
def Nxt (Ps : List (List V)) (a b : V) : Prop := ∃ p ∈ Ps, [a, b] <:+: p ∨ [b, a] <:+: p

lemma ic_zero {Ps : List (List V)} (hc : ∀ a b, Nxt Ps a b → c a b = 0) {p : List V} (hp : p ∈ Ps) :
    ic c p = 0 := by
  have : ∀ q : List V, q <:+: p → ic c q = 0 := by
    intro q
    induction q with
    | nil => intro _; rfl
    | cons x q ih =>
      intro hq
      cases q with
      | nil => rfl
      | cons y q =>
        have h1 : c x y = 0 := hc x y ⟨p, hp, Or.inl (List.IsInfix.trans ⟨[], q, by simp⟩ hq)⟩
        have h2 := ih (List.IsInfix.trans ⟨[x], [], by simp⟩ hq)
        simp only [ic]
        omega
  exact this p (List.infix_refl p)

end Linking

open Linking

/-- **Linking lemma.** Divide the vertices into `M` blocks, each containing two given vertices. Any
list of disjoint paths covering all vertices can be turned into a tour `t`, every step of which is a
step of a path or joins vertices in the same block or in consecutive blocks. At most `p + 4 M` steps
of the tour are not steps of the paths, where `p` is the number of paths. -/
theorem linking {V : Type*} [Fintype V] [DecidableEq V] (hV : 3 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    (blk : V → ℕ) (hblk : ∀ v, blk v < M) (u w : ℕ → V) (hu : ∀ k < M, blk (u k) = k)
    (hw : ∀ k < M, blk (w k) = k) (huw : ∀ k < M, u k ≠ w k) (Ps : List (List V))
    (hne : ∀ p ∈ Ps, p ≠ []) (hnd : Ps.flatten.Nodup) (hcov : ∀ v, v ∈ Ps.flatten)
    (c : V → V → ℕ) (hcs : ∀ x y, c x y = c y x) (hc1 : ∀ x y, c x y ≤ 1)
    (hc0 : ∀ a b, Nxt Ps a b → c a b = 0) :
    ∃ t : List V, t.Nodup ∧ (∀ v, v ∈ t) ∧ IsTour (edgeSet (carcs t)) ∧
      (∀ e ∈ carcs t, Nxt Ps e.1 e.2 ∨ (e.1 ≠ e.2 ∧ Close blk e.1 e.2)) ∧
      cost c (carcs t) ≤ Ps.length + 4 * M := by
  let R : V → V → Prop := fun a b => Nxt Ps a b ∨ (a ≠ b ∧ Close blk a b)
  have hR : ∀ x y, R x y → R y x := by
    rintro x y (⟨p, hp, h⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨p, hp, h.symm⟩
    · exact Or.inr ⟨h1.symm, h3, h2⟩
  classical
  have hRc : ∀ x y, x ≠ y → Close blk x y → R x y := fun x y h1 h2 => Or.inr ⟨h1, h2⟩
  have hstart : Pc R c Ps.flatten Ps.length Ps := by
    refine ⟨hne, .refl _, fun p hp => ?_, ?_⟩
    · have : ∀ q : List V, q <:+: p → q.IsChain R := by
        intro q
        induction q with
        | nil => intro _; exact List.isChain_nil
        | cons x q ih =>
          intro hq
          cases q with
          | nil => exact List.isChain_singleton _
          | cons y q =>
            rw [List.isChain_cons_cons]
            exact ⟨Or.inl ⟨p, hp, Or.inl (List.IsInfix.trans ⟨[], q, by simp⟩ hq)⟩,
              ih (List.IsInfix.trans ⟨[x], [], by simp⟩ hq)⟩
      exact this p (List.infix_refl p)
    · have : (Ps.map (ic c)).sum = 0 := by
        refine List.sum_eq_zero fun n hn => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
        exact ic_zero hc0 hp
      omega
  -- reserve two vertices in every block
  let S : List V := (List.range M).flatMap fun k => [u k, w k]
  have hSl : S.length = 2 * M := by simp [S, List.length_flatMap, mul_comm]
  obtain ⟨Qs, hQ, hQs, _⟩ := cuts hstart S fun v _ => hcov v
  have hKe : Ps.length + 2 * S.length = Ps.length + 4 * M := by rw [hSl]; ring
  rw [hKe] at hQ
  have hres : ∀ k < M, [u k] ∈ Qs ∧ [w k] ∈ Qs := fun k hk =>
    ⟨hQs _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩),
      hQs _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩)⟩
  -- clear the blocks one by one
  have hclear : ∀ i, i < M → ∃ Rs, Pc R c Ps.flatten (Ps.length + 4 * M) Rs ∧
      (∀ p ∈ Rs, ∀ e, End e p → i ≤ blk e) ∧ ∀ k, i < k → k < M → [u k] ∈ Rs ∧ [w k] ∈ Rs := by
    intro i
    induction i with
    | zero => intro _; exact ⟨Qs, hQ, fun _ _ _ _ => Nat.zero_le _, fun k _ hk => hres k hk⟩
    | succ i ih =>
      intro hi
      obtain ⟨Rs, h1, h2, h3⟩ := ih (by omega)
      exact clear hR hcs hc1 hRc hnd hu hw huw hi _ Rs rfl h1 h2 h3
  obtain ⟨Rs, h1, h2, _⟩ := hclear (M - 1) (by omega)
  have hRne : Rs ≠ [] := by
    rintro rfl
    have := h1.pm.mem_iff.2 (hcov (u 0))
    simp at this
  obtain ⟨n, hn⟩ : ∃ n, Rs.length = n + 1 :=
    ⟨Rs.length - 1, by have := List.length_pos_iff.2 hRne; omega⟩
  obtain ⟨t, ht, hte⟩ := finish hR hcs hc1 hRc hnd (m := M - 1) n Rs hn h1 fun p hp e he => by
    have := h2 p hp e he; have := hblk e; omega
  have htp : t.Perm Ps.flatten := by simpa using ht.pm
  have htn := htp.nodup_iff.2 hnd
  have htm : ∀ v, v ∈ t := fun v => htp.mem_iff.2 (hcov v)
  have htl : 3 ≤ t.length := by
    rw [← List.toFinset_card_of_nodup htn]
    have : t.toFinset = univ := by ext v; simp [htm v]
    rw [this, card_univ]; exact hV
  cases t with
  | nil => simp at htl
  | cons a l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
    · simp at htl
    rw [List.concat_eq_append] at *
    have hb : (a :: (l' ++ [b])).getLast? = some b := glc _
    have hab : a ≠ b := by
      rintro rfl; simp at htn
    have ea := hte a (Or.inl rfl)
    have eb := hte b (Or.inr hb)
    have hRba : R b a := hRc b a hab.symm ⟨by omega, by omega⟩
    refine ⟨_, htn, htm, tour_of_list htn htm htl, ?_, ?_⟩
    · have : Cyc R (a :: (l' ++ [b])) := by
        rw [cyc_iff, List.isChain_append]
        refine ⟨ht.ch _ (by simp), by simp, fun x hx y hy => ?_⟩
        rw [hb] at hx
        simp at hx hy
        subst hx hy; exact hRba
      exact this
    · have h3 := ht.cst
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton] at h3
      have := cost_arcs (c := c) a (l' ++ [b]) a b hb
      simp only [carcs]
      have := hc1 b a
      omega

/-- `Z` is sparse: if blocks have at most `s` vertices, every vertex is close to at most `3 s`. -/
theorem linking_sparse {V : Type*} [Fintype V] [DecidableEq V] (blk : V → ℕ) {s : ℕ}
    (hs : ∀ k, #{v | blk v = k} ≤ s) (a : V) :
    #{b | blk a ≤ blk b + 1 ∧ blk b ≤ blk a + 1} ≤ 3 * s := by
  have hsub : ({b | blk a ≤ blk b + 1 ∧ blk b ≤ blk a + 1} : Finset V) ⊆
      (({v | blk v = blk a - 1} : Finset V) ∪ ({v | blk v = blk a} : Finset V)) ∪
        ({v | blk v = blk a + 1} : Finset V) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    omega
  have h1 := card_le_card hsub
  have h2 := card_union_le (({v | blk v = blk a - 1} : Finset V) ∪ ({v | blk v = blk a} : Finset V))
    ({v | blk v = blk a + 1} : Finset V)
  have h3 := card_union_le ({v | blk v = blk a - 1} : Finset V) ({v | blk v = blk a} : Finset V)
  have := hs (blk a - 1)
  have := hs (blk a)
  have := hs (blk a + 1)
  omega

end TourSuperclass

#print axioms TourSuperclass.linking
#print axioms TourSuperclass.linking_sparse
