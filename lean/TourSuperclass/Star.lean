import TourSuperclass.Laps

/-!
Cases 1 and 2 of the proposition on forests in `open/tour_blocking/TOUR_BLOCKING.md`: some vertex `u`
has only two or three neighbours.
-/

open Finset

namespace TourSuperclass.Winding

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {N : ℕ} {d : V → V → ℕ} {H : V → V → Prop} [DecidableRel H]
  {S : Finset V}

lemma gl {l : V} (A : List V) : (A ++ [l]).getLast? = some l := by simp

@[simp] lemma glc {h l : V} (A : List V) : (h :: (A ++ [l])).getLast? = some l := gl (h :: A)

/-- A tour that goes round at most twice. -/
def Two (H : V → V → Prop) (d : V → V → ℕ) (N : ℕ) (S : Finset V) : Prop :=
  ∃ t, HamC H S t ∧ cost d (carcs t) ≤ 2 * N

lemma mk2 (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u : V} (hu : u ∈ S) {L A B : List V}
    (hL : L.Nodup) (hm : ∀ x, x ∈ L ↔ x ∈ S.erase u) (hA : Srt d u A) (hB : Srt d u B)
    (hp : (A ++ B).Perm L) (hch : (u :: (A ++ B) ++ [u]).IsChain H) : Two H d N S := by
  have hmm : ∀ x, x ∈ A ++ B ↔ x ∈ S.erase u := fun x => by rw [hp.mem_iff, hm]
  have huL : u ∉ A ++ B := fun h => (mem_erase.1 ((hmm u).1 h)).1 rfl
  refine ⟨u :: (A ++ B), ⟨List.nodup_cons.2 ⟨huL, hp.nodup_iff.2 hL⟩, ?_, cyc_iff.2 hch⟩,
    two_laps hc hpos hA hB (fun h => huL (by simp [h])) (fun h => huL (by simp [h]))⟩
  ext x
  rw [List.mem_toFinset, List.mem_cons, hmm, mem_erase]
  constructor
  · rintro (rfl | h)
    · exact hu
    · exact h.2
  · intro h
    by_cases hx : x = u
    · exact Or.inl hx
    · exact Or.inr ⟨hx, h⟩

lemma decomp {u x v : V} {L : List V} (hL : Srt d u L) (hx : x ∈ L) (hv : v ∈ L)
    (h : d u x < d u v) : ∃ P Q Z, L = P ++ x :: (Q ++ v :: Z) := by
  obtain ⟨P, M, rfl⟩ := List.append_of_mem hx
  have hP := (List.pairwise_append.1 hL).2.2
  rcases List.mem_append.1 hv with h' | h'
  · have := hP v h' x (by simp); omega
  · rcases List.mem_cons.1 h' with rfl | h'
    · omega
    · obtain ⟨Q, Z, rfl⟩ := List.append_of_mem h'
      exact ⟨P, Q, Z, rfl⟩

lemma srt_sub {u : V} {l l' : List V} (h : Srt d u l) (hs : l'.Sublist l) : Srt d u l' :=
  List.Pairwise.sublist hs h

/-- The path `v, u, x` goes into a step between `x` and `v`. -/
lemma forward (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u x v : V} (hu : u ∈ S)
    {P Q₁ Q₂ Z : List V} (hL : Srt d u (P ++ x :: ((Q₁ ++ Q₂) ++ v :: Z)))
    (hm : ∀ y, y ∈ P ++ x :: ((Q₁ ++ Q₂) ++ v :: Z) ↔ y ∈ S.erase u) (hux : H u x) (hvu : H v u)
    (hch : (x :: (Q₂ ++ (Z ++ P) ++ Q₁) ++ [v]).IsChain H) : Two H d N S := by
  refine mk2 hc hpos hu hL.nodup hm (A := x :: (Q₂ ++ Z)) (B := P ++ Q₁ ++ [v]) ?_ ?_ ?_ ?_
  · refine srt_sub hL ?_
    refine List.Sublist.trans ?_ (List.sublist_append_right P _)
    refine List.Sublist.cons_cons x ?_
    exact (List.sublist_append_right Q₁ Q₂).append (List.sublist_cons_self v Z)
  · refine srt_sub hL ?_
    rw [List.append_assoc]
    refine List.Sublist.append (List.Sublist.refl P) ?_
    refine List.Sublist.trans ?_ (List.sublist_cons_self x _)
    exact (List.sublist_append_left Q₁ Q₂).append (by simp)
  · refine List.perm_iff_count.2 fun y => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    ring
  · have e : u :: ((x :: (Q₂ ++ Z)) ++ (P ++ Q₁ ++ [v])) ++ [u] =
        u :: ((x :: (Q₂ ++ (Z ++ P) ++ Q₁) ++ [v]) ++ [u]) := by simp
    rw [e, List.isChain_cons, List.isChain_append]
    refine ⟨by simpa using hux, hch, by simp, fun y hy w hw => ?_⟩
    rw [gl] at hy
    simp at hy hw
    subst hy hw; exact hvu

/-- If `x` and `v` are consecutive, so does `x, u, v`. -/
lemma backward (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) {u x v : V} (hu : u ∈ S)
    {P Z : List V} (hL : Srt d u (P ++ x :: ([] ++ v :: Z)))
    (hm : ∀ y, y ∈ P ++ x :: ([] ++ v :: Z) ↔ y ∈ S.erase u) (huv : H u v) (hxu : H x u)
    (hch : (v :: (Z ++ P) ++ [x]).IsChain H) : Two H d N S := by
  refine mk2 hc hpos hu hL.nodup hm (A := v :: Z) (B := P ++ [x]) ?_ ?_ ?_ ?_
  · refine srt_sub hL ?_
    refine List.Sublist.trans ?_ (List.sublist_append_right P _)
    exact List.sublist_cons_self x _
  · refine srt_sub hL ?_
    exact List.Sublist.append (List.Sublist.refl P) (by simp)
  · refine List.perm_iff_count.2 fun y => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    ring
  · have e : u :: ((v :: Z) ++ (P ++ [x])) ++ [u] = u :: ((v :: (Z ++ P) ++ [x]) ++ [u]) := by simp
    rw [e, List.isChain_cons, List.isChain_append]
    refine ⟨by simpa using huv, hch, by simp, fun y hy w hw => ?_⟩
    rw [gl] at hy
    simp at hy hw
    subst hy hw; exact hxu

/-- A path through pairwise adjacent vertices. -/
lemma chainK {x v h l : V} {K : List V} (hK : K.Pairwise H) (hh : K.head? = some h)
    (hl : K.getLast? = some l) (h1 : H x h) (h2 : H l v) : (x :: K ++ [v]).IsChain H := by
  rw [List.cons_append, List.isChain_cons, List.isChain_append]
  have hne : K ≠ [] := by rintro rfl; simp at hh
  refine ⟨?_, List.Pairwise.isChain hK, by simp, ?_⟩
  · intro y hy
    rw [List.head?_append, hh] at hy
    simp at hy
    subst hy; exact h1
  · intro y hy w hw
    rw [hl] at hy
    simp at hy hw
    subst hy hw; exact h2

/-- The exceptional tour of a spider: it covers every edge of the circle at most twice, if some
steps are drawn backwards. -/
def Spid (H : V → V → Prop) (d : V → V → ℕ) (N : ℕ) (S : Finset V) (u : V) : Prop :=
  ∃ x m v z z' mid, HamC H S (u :: x :: z :: (mid ++ [z', m, v])) ∧
    d v u + d u x + d z x + cost d (arcs z' mid.reverse z) + d m z' + d m v + 2 * d x m = 2 * N

/-- Case 1: `u` has only two neighbours. -/
lemma case1 (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hF : Fo H S) (hS : 5 ≤ #S) {u : V} (hu : u ∈ S)
    (hg : #(nb H S u) + 3 = #S) :
    Two H d N S ∨
      (∃ x v z, x ∈ S ∧ v ∈ S ∧ z ∈ S ∧ x ≠ v ∧ x ≠ u ∧ v ≠ u ∧ z ≠ x ∧ z ≠ v ∧ z ≠ u ∧
        ¬ H x z ∧ ¬ H v z ∧ ¬ H u z ∧ ∀ r ∈ S, r ≠ u → r ≠ x → r ≠ v → ¬ H u r) ∨
      Spid H d N S u := by
  obtain ⟨L, hL, hLm⟩ := exists_sorted hc hpos u (S.erase u)
  -- the two neighbours of `u`
  let Y : Finset V := {y ∈ S.erase u | H u y}
  have hYc : #Y = 2 := by
    have e1 : #{y ∈ S.erase u | H u y} + #{y ∈ S.erase u | ¬ H u y} = #(S.erase u) :=
      card_filter_add_card_filter_not _
    have e2 : nb H S u = {y ∈ S.erase u | ¬ H u y} := by ext y; simp [nb]; tauto
    have e3 := card_erase_add_one hu
    rw [← e2] at e1
    show #{y ∈ S.erase u | H u y} = 2
    omega
  have hord : ∃ x v, x ∈ Y ∧ v ∈ Y ∧ d u x < d u v ∧ ∀ r ∈ Y, r = x ∨ r = v := by
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 hYc
    have hp : p ∈ Y := by rw [e]; simp
    have hq : q ∈ Y := by rw [e]; simp
    rcases lt_trichotomy (d u p) (d u q) with h | h | h
    · exact ⟨p, q, hp, hq, h, fun r hr => by rw [e] at hr; simpa using hr⟩
    · exfalso
      have := hc.tri u p q
      have := hpos p q hpq
      have := hpos q p hpq.symm
      have := hc.add p q hpq
      omega
    · exact ⟨q, p, hq, hp, h, fun r hr => by
        rw [e] at hr; simp only [mem_insert, mem_singleton] at hr; exact hr.symm⟩
  obtain ⟨x, v, hxY, hvY, hlt, honly⟩ := hord
  obtain ⟨hxS, hux⟩ := mem_filter.1 hxY
  obtain ⟨hvS, huv⟩ := mem_filter.1 hvY
  obtain ⟨hxu, hxS⟩ := mem_erase.1 hxS
  obtain ⟨hvu, hvS⟩ := mem_erase.1 hvS
  have hxv : x ≠ v := by rintro rfl; omega
  have hR : ∀ r ∈ S, r ≠ u → r ≠ x → r ≠ v → ¬ H u r := fun r hr h1 h2 h3 h4 => by
    rcases honly r (mem_filter.2 ⟨mem_erase.2 ⟨h1, hr⟩, h4⟩) with h | h
    · exact h2 h
    · exact h3 h
  obtain ⟨P, Q, Z, rfl⟩ := decomp hL ((hLm x).2 (mem_erase.2 ⟨hxu, hxS⟩))
    ((hLm v).2 (mem_erase.2 ⟨hvu, hvS⟩)) hlt
  have hnd := hL.nodup
  have hlen : P.length + Q.length + Z.length + 3 = #S := by
    have h1 : (P ++ x :: (Q ++ v :: Z)).toFinset = S.erase u := by
      ext y; rw [List.mem_toFinset, hLm]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1] at h2
    have := card_erase_add_one hu
    simp at h2
    omega
  -- the other vertices
  have hp : (Q ++ (Z ++ P) ++ [x, v]).Perm (P ++ x :: (Q ++ v :: Z)) := by
    refine List.perm_iff_count.2 fun y => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    ring
  obtain ⟨hKn, _, hKd⟩ := List.nodup_append.1 (hp.nodup_iff.2 hnd)
  have hKR : ∀ r ∈ Q ++ (Z ++ P), r ∈ S ∧ r ≠ u ∧ r ≠ x ∧ r ≠ v := fun r hr => by
    have h1 := (hLm r).1 (hp.mem_iff.1 (List.mem_append_left _ hr))
    exact ⟨(mem_erase.1 h1).2, (mem_erase.1 h1).1, fun e => hKd r hr x (by simp) e,
      fun e => hKd r hr v (by simp) e⟩
  have hpair : ∀ K : List V, K.Perm (Q ++ (Z ++ P)) → K.Pairwise H := fun K hK => by
    have h1 : K.Nodup := hK.nodup_iff.2 hKn
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h1
    obtain ⟨a1, a2, a3, a4⟩ := hKR a (hK.mem_iff.1 ha)
    obtain ⟨b1, b2, b3, b4⟩ := hKR b (hK.mem_iff.1 hb)
    exact hF.tri hs hu a1 b1 a2.symm b2.symm hab (hR a a1 a2 a3 a4) (hR b b1 b2 b3 b4)
  have uniq : ∀ w ∈ S, w ≠ u → ∀ a ∈ Q ++ (Z ++ P), ∀ b ∈ Q ++ (Z ++ P), w ∉ Q ++ (Z ++ P) →
      ¬ H w a → ¬ H w b → a = b := fun w hw hwu a ha b hb hwK h1 h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := hKR a ha
    obtain ⟨b1, b2, b3, b4⟩ := hKR b hb
    exact hF.quad hs hu hw a1 b1 hwu.symm a2 (fun e => hwK (e ▸ ha)) b2 (fun e => hwK (e ▸ hb))
      (hR a a1 a2 a3 a4) (hR b b1 b2 b3 b4) h1 h2
  have ux : ∀ a ∈ Q ++ (Z ++ P), ∀ b ∈ Q ++ (Z ++ P), ¬ H x a → ¬ H x b → a = b :=
    fun a ha b hb => uniq x hxS hxu a ha b hb fun h => (hKR x h).2.2.1 rfl
  have uv : ∀ a ∈ Q ++ (Z ++ P), ∀ b ∈ Q ++ (Z ++ P), ¬ H v a → ¬ H v b → a = b :=
    fun a ha b hb => uniq v hvS hvu a ha b hb fun h => (hKR v h).2.2.2 rfl
  by_contra hno
  push Not at hno
  obtain ⟨hno1, hno2, hno3⟩ := hno
  have both : ∀ a ∈ Q ++ (Z ++ P), ¬ H x a → ¬ H v a → False := fun a ha h1 h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := hKR a ha
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := hno2 x v a hxS hvS a1 hxv hxu hvu a3 a4 a2 h1 h2
      (hR a a1 a2 a3 a4)
    exact hR r r1 r2 r3 r4 r5
  -- every way of putting `v, u, x` back is blocked
  have hfw : ∀ Q₁ Q₂ : List V, Q = Q₁ ++ Q₂ → ∀ h l, (Q₂ ++ (Z ++ P) ++ Q₁).head? = some h →
      (Q₂ ++ (Z ++ P) ++ Q₁).getLast? = some l → ¬ H x h ∨ ¬ H v l := by
    rintro Q₁ Q₂ rfl h l hh hl
    by_contra hb
    push Not at hb
    refine hno1 (forward hc hpos hu hL hLm hux (hs _ _ huv)
      (chainK (hpair _ ?_) hh hl hb.1 (hs _ _ hb.2)))
    refine List.perm_iff_count.2 fun y => ?_
    simp only [List.count_append]
    ring
  rcases Q with _ | ⟨m, _ | ⟨m₂, Q⟩⟩
  · -- no vertex between
    have hbw : ∀ h l, (Z ++ P).head? = some h → (Z ++ P).getLast? = some l → ¬ H v h ∨ ¬ H x l := by
      intro h l hh hl
      by_contra hb
      push Not at hb
      exact hno1 (backward hc hpos hu hL hLm huv (hs _ _ hux)
        (chainK (hpair _ (List.Perm.refl _)) hh hl hb.1 (hs _ _ hb.2)))
    have hlen' : 2 ≤ (Z ++ P).length := by simp at hlen ⊢; omega
    generalize hY : Z ++ P = Y' at *
    rcases Y' with _ | ⟨h, Y'⟩
    · simp at hlen'
    rcases List.eq_nil_or_concat Y' with rfl | ⟨mid, l, rfl⟩
    · simp at hlen'
    have f := hfw [] [] rfl h l (by simp) (by simp)
    have b := hbw h l (by simp) (by simp)
    have hhm : h ∈ ([] : List V) ++ h :: (mid.concat l) := by simp
    have hlm : l ∈ ([] : List V) ++ h :: (mid.concat l) := by simp
    have hhl : h ≠ l := by
      rintro rfl; simp at hKn
    rcases f with f | f <;> rcases b with b | b
    · exact both h hhm f b
    · exact hhl (ux h hhm l hlm f b)
    · exact hhl (uv h hhm l hlm b f)
    · exact both l hlm b f
  · -- one vertex between
    have hlen' : 1 ≤ (Z ++ P).length := by simp at hlen ⊢; omega
    have hcyc : Rot (P ++ x :: ([m] ++ v :: Z)) (x :: m :: v :: (Z ++ P)) :=
      ⟨P, x :: m :: v :: Z, by simp, by simp⟩
    have hN : cost d (carcs (x :: m :: v :: (Z ++ P))) = N := by
      rw [← cost_perm d hcyc.carcs]
      refine le_antisymm ?_ (le_cycle hc hnd (by simp; omega))
      cases hPx : P ++ x :: ([m] ++ v :: Z) with
      | nil => simp at hPx
      | cons a l =>
        rw [hPx] at hL hLm
        have hau : u ≠ a := fun e => (mem_erase.1 ((hLm a).1 (by simp))).1 e.symm
        have := lap_to hc hpos (b := a) l a hL
        simp only [carcs]; omega
    have hxm : d u x < d u m := (List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).1 m (by simp)
    have hmv : d u m < d u v := by
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).2
      exact (List.pairwise_append.1 this).2.2 m (by simp) v (by simp)
    generalize hY : Z ++ P = Y' at *
    rcases Y' with _ | ⟨h, Y'⟩
    · simp at hlen'
    rcases List.eq_nil_or_concat Y' with rfl | ⟨mid, l, rfl⟩
    · have f0 := hfw [] [m] rfl m h (by simp) (by simp)
      have f1 := hfw [m] [] rfl h m (by simp) (gl _)
      have hmh : m ≠ h := by rintro rfl; simp at hKn
      have m1 : m ∈ [m] ++ [h] := by simp
      have m2 : h ∈ [m] ++ [h] := by simp
      rcases f0 with f0 | f0 <;> rcases f1 with f1 | f1
      · exact hmh (ux m m1 h m2 f0 f1)
      · exact both m m1 f0 f1
      · exact both h m2 f1 f0
      · exact hmh (uv m m1 h m2 f1 f0)
    · have f0 := hfw [] [m] rfl m l (by simp) (by simp)
      have f1 := hfw [m] [] rfl h m (by simp) (gl _)
      have hd3 : m ≠ h ∧ m ≠ l ∧ h ≠ l := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hKn
      have m1 : m ∈ [m] ++ h :: (mid.concat l) := by simp
      have m2 : h ∈ [m] ++ h :: (mid.concat l) := by simp
      have m3 : l ∈ [m] ++ h :: (mid.concat l) := by simp
      rcases f0 with f0 | f0 <;> rcases f1 with f1 | f1
      · exact hd3.1 (ux m m1 h m2 f0 f1)
      · exact both m m1 f0 f1
      · -- the spider
        refine hno3 ⟨x, m, v, l, h, mid.reverse, ⟨?_, ?_, ?_⟩, ?_⟩
        · have hp2 : (x :: l :: (mid.reverse ++ [h, m, v])).Perm
              (P ++ x :: ([m] ++ v :: Z)) := by
            refine List.perm_iff_count.2 fun y => ?_
            have := congrArg (List.count y) hY
            simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse,
              List.concat_eq_append] at this ⊢
            omega
          refine List.nodup_cons.2 ⟨fun hh => ?_, hp2.nodup_iff.2 hnd⟩
          exact (mem_erase.1 ((hLm u).1 (hp2.mem_iff.1 hh))).1 rfl
        · have hp2 : (x :: l :: (mid.reverse ++ [h, m, v])).Perm
              (P ++ x :: ([m] ++ v :: Z)) := by
            refine List.perm_iff_count.2 fun y => ?_
            have := congrArg (List.count y) hY
            simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse,
              List.concat_eq_append] at this ⊢
            omega
          ext y
          rw [List.mem_toFinset, List.mem_cons, hp2.mem_iff, hLm, mem_erase]
          constructor
          · rintro (rfl | h)
            · exact hu
            · exact h.2
          · intro h
            by_cases hy : y = u
            · exact Or.inl hy
            · exact Or.inr ⟨hy, h⟩
        · rw [cyc_iff]
          have hxl : H x l := by
            by_contra hh; exact hd3.2.2 (ux h m2 l m3 f1 hh)
          have hmvH : H m v := by
            by_contra hh; exact hd3.2.1 (uv m m1 l m3 (fun h' => hh (hs _ _ h')) f0)
          have hK := hpair (l :: (mid.reverse ++ [h, m])) (by
            refine List.perm_iff_count.2 fun y => ?_
            simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse,
              List.concat_eq_append]
            omega)
          have := chainK (x := x) (v := v) hK (h := l) (l := m) rfl
            (by rw [show l :: (mid.reverse ++ [h, m]) = (l :: (mid.reverse ++ [h])) ++ [m] by simp]
                exact gl _) hxl hmvH
          have e : u :: x :: l :: (mid.reverse ++ [h, m, v]) ++ [u] =
              u :: ((x :: (l :: (mid.reverse ++ [h, m])) ++ [v]) ++ [u]) := by simp
          rw [e, List.isChain_cons, List.isChain_append]
          refine ⟨by simpa using hux, this, by simp, fun y hy w hw => ?_⟩
          rw [gl] at hy
          simp at hy hw
          subst hy hw; exact hs _ _ huv
        · simp only [carcs, arcs, cost_cons, List.concat_eq_append, arcs_append, cost_append,
            cost_nil] at hN
          rw [List.reverse_reverse]
          have s1 := step_of_lt hc hpos hxm
          have s2 := step_of_lt hc hpos hmv
          have s3 := hc.add u x hxu.symm
          have s4 := hc.add u v hvu.symm
          have s5 := hc.tri m v h
          have s6 := hpos x m (by rintro rfl; omega)
          omega
      · exact hd3.2.1 (uv m m1 l m3 f1 f0)
  · -- at least two vertices between
    obtain ⟨e, he⟩ : ∃ e, (m :: m₂ :: Q ++ (Z ++ P)).getLast? = some e := by
      cases h : (m :: m₂ :: Q ++ (Z ++ P)).getLast? with
      | none => simp at h
      | some e => exact ⟨e, rfl⟩
    have hem : e ∈ m :: m₂ :: Q ++ (Z ++ P) := List.mem_of_getLast? he
    have hm1 : m ∈ m :: m₂ :: Q ++ (Z ++ P) := by simp
    have hm2 : m₂ ∈ m :: m₂ :: Q ++ (Z ++ P) := by simp
    have hmm : m ≠ m₂ := by rintro rfl; simp at hKn
    have f0 := hfw [] (m :: m₂ :: Q) rfl m e (by simp) (by simpa using he)
    have f1 := hfw [m] (m₂ :: Q) rfl m₂ m (by simp) (gl _)
    rcases f0 with f0 | f0 <;> rcases f1 with f1 | f1
    · exact hmm (ux m hm1 m₂ hm2 f0 f1)
    · exact both m hm1 f0 f1
    · by_cases hem2 : e = m₂
      · subst hem2; exact both e hem f1 f0
      · cases hW : Q ++ (Z ++ P) with
        | nil =>
          have : (m :: m₂ :: Q ++ (Z ++ P)) = [m, m₂] := by simp [hW]
          rw [this] at he
          simp at he
          exact hem2 he.symm
        | cons n W =>
          have hn : n ∈ m :: m₂ :: Q ++ (Z ++ P) := by
            have : n ∈ Q ++ (Z ++ P) := by rw [hW]; simp
            simp only [List.cons_append, List.mem_cons]
            exact Or.inr (Or.inr this)
          have hnm : n ≠ m₂ := by
            rintro rfl
            have : n ∈ Q ++ (Z ++ P) := by rw [hW]; simp
            exact (List.nodup_cons.1 (List.nodup_cons.1 hKn).2).1 this
          have f2 := hfw [m, m₂] Q rfl n m₂ (by rw [List.head?_append, hW]; simp)
            (by rw [show Q ++ (Z ++ P) ++ [m, m₂] = Q ++ (Z ++ P) ++ [m] ++ [m₂] by simp]; exact gl _)
          rcases f2 with f2 | f2
          · exact hnm (ux n hn m₂ hm2 f2 f1)
          · exact hem2 (uv e hem m₂ hm2 f0 f2)
    · by_cases hem1 : e = m
      · subst hem1
        have hmem : e ∈ m₂ :: (Q ++ (Z ++ P)) := by
          have : (e :: m₂ :: Q ++ (Z ++ P)) = [e] ++ (m₂ :: (Q ++ (Z ++ P))) := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (by simp)] at he
          exact List.mem_of_getLast? he
        exact (List.nodup_cons.1 hKn).1 hmem
      · exact hem1 (uv e hem m hm1 f0 f1)

/-- Case 2: `u` has three neighbours, no two of them consecutive, in a circular order that is a tour
without `u`. -/
lemma case2 (hc : Circ N d) (hpos : ∀ x y, x ≠ y → 0 < d x y) (hs : ∀ x y, H x y → H y x)
    (hF : Fo H S) {u : V} (hu : u ∈ S) (hg : #(nb H S u) + 4 = #S)
    (hst : Stuck H d N S u) : Two H d N S := by
  obtain ⟨c, hcH, hcN, hcno⟩ := hst
  let Y : Finset V := {y ∈ S.erase u | H u y}
  have hYc : #Y = 3 := by
    have e1 : #{y ∈ S.erase u | H u y} + #{y ∈ S.erase u | ¬ H u y} = #(S.erase u) :=
      card_filter_add_card_filter_not _
    have e2 : nb H S u = {y ∈ S.erase u | ¬ H u y} := by ext y; simp [nb]; tauto
    have e3 := card_erase_add_one hu
    rw [← e2] at e1
    show #{y ∈ S.erase u | H u y} = 3
    omega
  have hYS : ∀ y, y ∈ Y ↔ y ≠ u ∧ y ∈ S ∧ H u y := fun y => by simp [Y]; tauto
  have hcne : c ≠ [] := by
    rintro rfl
    have : S.erase u = ∅ := by rw [← hcH.2.1]; rfl
    have h1 : #Y ≤ #(S.erase u) := card_le_card (filter_subset _ _)
    rw [this, card_empty] at h1; omega
  have hcu : u ∉ c := fun h => by
    have := List.mem_toFinset.2 h
    rw [hcH.2.1] at this
    exact (mem_erase.1 this).1 rfl
  obtain ⟨L, hL, hcp, hca⟩ := one_lap hc hpos hcH.1 hcN hcu hcne
  have hLm : ∀ x, x ∈ L ↔ x ∈ S.erase u := fun x => by
    rw [← hcp.mem_iff, ← List.mem_toFinset, hcH.2.1]
  have hLc : Cyc H L := fun p hp => hcH.2.2 p (hca.mem_iff.2 hp)
  have hLno : ∀ e ∈ carcs L, ¬ (H u e.1 ∧ H u e.2) := fun e he => hcno e (hca.mem_iff.2 he)
  -- the first and the last neighbour
  have hYn : Y.Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hxY, hxmin⟩ := exists_min_image Y (fun y => d u y) hYn
  obtain ⟨v, hvY, hvmax⟩ := exists_max_image Y (fun y => d u y) hYn
  have inj : ∀ a b, d u a = d u b → a = b := fun a b h => by
    by_contra hab
    have := hc.tri u a b
    have := hpos a b hab
    have := hpos b a (Ne.symm hab)
    have := hc.add a b hab
    omega
  obtain ⟨hxu, hxS, hux⟩ := (hYS x).1 hxY
  obtain ⟨hvu, hvS, huv⟩ := (hYS v).1 hvY
  have hxv : x ≠ v := by
    rintro rfl
    have : Y ⊆ {x} := fun y hy => mem_singleton.2 (inj y x
      (le_antisymm (hvmax y hy) (hxmin y hy)))
    have := card_le_card this
    rw [card_singleton] at this; omega
  have hlt : d u x < d u v := lt_of_le_of_ne (hxmin v hvY) fun h => hxv (inj x v h)
  obtain ⟨P, Q, Z, rfl⟩ := decomp hL ((hLm x).2 (mem_erase.2 ⟨hxu, hxS⟩))
    ((hLm v).2 (mem_erase.2 ⟨hvu, hvS⟩)) hlt
  have hnd := hL.nodup
  have hrot : Rot (P ++ x :: (Q ++ v :: Z)) (x :: (Q ++ v :: (Z ++ P))) :=
    ⟨P, x :: (Q ++ v :: Z), by simp, by simp⟩
  have hnd' := hrot.perm.nodup_iff.1 hnd
  have hcy' := hrot.cyc hLc
  have hno' : ∀ e ∈ carcs (x :: (Q ++ v :: (Z ++ P))), ¬ (H u e.1 ∧ H u e.2) :=
    fun e he => hLno e (hrot.carcs.mem_iff.2 he)
  have hmem' : ∀ r ∈ Q ++ v :: (Z ++ P), r ∈ S.erase u := fun r hr =>
    (hLm r).1 (hrot.perm.mem_iff.2 (List.mem_cons_of_mem _ hr))
  have hYout : ∀ r ∈ Z ++ P, r ∉ Y := by
    intro r hr hrY
    rcases List.mem_append.1 hr with h | h
    · have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).2
      have h2 := (List.pairwise_cons.1 (List.pairwise_append.1 h1).2.1).1 r h
      have := hvmax r hrY
      omega
    · have h1 := (List.pairwise_append.1 hL).2.2 r h x (by simp)
      have := hxmin r hrY
      omega
  have hnb : ∀ r ∈ Q ++ v :: (Z ++ P), r ∉ Y → ¬ H u r := fun r hr h1 h2 => by
    have := mem_erase.1 (hmem' r hr)
    exact h1 ((hYS r).2 ⟨this.1, this.2, h2⟩)
  -- the third neighbour is in `Q`
  obtain ⟨o, hoY, hox, hov⟩ : ∃ o ∈ Y, o ≠ x ∧ o ≠ v := by
    by_contra hno
    push Not at hno
    have : Y ⊆ {x, v} := fun y hy => by
      by_cases h : y = x
      · simp [h]
      · simp [hno y hy h]
    have := card_le_card this
    rw [card_pair hxv] at this; omega
  have hoQ : o ∈ Q := by
    obtain ⟨o1, o2, o3⟩ := (hYS o).1 hoY
    have h1 := hrot.perm.mem_iff.1 ((hLm o).2 (mem_erase.2 ⟨o1, o2⟩))
    rcases List.mem_cons.1 h1 with h | h
    · exact absurd h hox
    rcases List.mem_append.1 h with h | h
    · exact h
    rcases List.mem_cons.1 h with h | h
    · exact absurd h hov
    · exact absurd hoY (hYout o h)
  have huo : H u o := ((hYS o).1 hoY).2.2
  have hYne : Z ++ P ≠ [] := by
    intro h
    rw [h] at hno'
    exact hno' (v, x) (by simp [carcs, arcs_append, arcs]) ⟨huv, hux⟩
  generalize hYe : Z ++ P = Y' at *
  obtain ⟨y₁, Y₁, rfl⟩ := List.exists_cons_of_ne_nil hYne
  obtain ⟨yi, yl, hyl⟩ : ∃ yi yl, y₁ :: Y₁ = yi ++ [yl] := by
    rcases List.eq_nil_or_concat (y₁ :: Y₁) with h | ⟨i, l, h⟩
    · simp at h
    · exact ⟨i, l, by rw [h]; simp⟩
  have hylm : yl ∈ y₁ :: Y₁ := by rw [hyl]; simp
  -- the two ends of `Q` are not neighbours of `u`
  obtain ⟨q₁, Q', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hoQ)
  have hq1 : ¬ H u q₁ := fun h => hno' (x, q₁) (by simp [carcs, arcs]) ⟨hux, h⟩
  obtain ⟨Qi, ql, hql⟩ : ∃ Qi ql, q₁ :: Q' = Qi ++ [ql] := by
    rcases List.eq_nil_or_concat (q₁ :: Q') with h | ⟨i, l, h⟩
    · simp at h
    · exact ⟨i, l, by rw [h]; simp⟩
  have hql' : ¬ H u ql := fun h => by
    refine hno' (ql, v) ?_ ⟨h, huv⟩
    rw [hql]
    simp [carcs, arcs_append, arcs]
  have hQlen : 3 ≤ (q₁ :: Q').length := by
    by_contra hlt3
    have h1 : o ≠ q₁ := by rintro rfl; exact hq1 huo
    have h2 : o ∈ Q' := (List.mem_cons.1 hoQ).resolve_left h1
    cases Q' with
    | nil => simp at h2
    | cons b Q'' =>
      have : Q'' = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hlt3; omega)
      subst this
      have hb : o = b := by simpa using h2
      have : ql = b := by
        have := congrArg List.getLast? hql
        simpa using this.symm
      exact hql' (this ▸ hb ▸ huo)
  have hy1 : ¬ H u y₁ := hnb y₁ (by simp) (hYout y₁ (by simp))
  have hyl' : ¬ H u yl := hnb yl (by simp only [List.mem_append, List.mem_cons] at hylm ⊢; tauto)
    (hYout yl hylm)
  -- `Q, Y, Q` is a path
  have hQm : ∀ r ∈ q₁ :: Q', r ∈ S ∧ r ≠ u := fun r hr => by
    have := mem_erase.1 (hmem' r (List.mem_append_left _ hr)); exact ⟨this.2, this.1⟩
  have hYm : ∀ r ∈ y₁ :: Y₁, r ∈ S ∧ r ≠ u := fun r hr => by
    have := mem_erase.1 (hmem' r (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    exact ⟨this.2, this.1⟩
  have hnd2 := List.nodup_cons.1 hnd'
  have hnd3 := List.nodup_append.1 hnd2.2
  have hQY : ∀ a ∈ q₁ :: Q', ∀ b ∈ y₁ :: Y₁, ¬ H u a → ¬ H u b → H a b := fun a ha b hb h1 h2 =>
    hF.tri hs hu (hQm a ha).1 (hYm b hb).1 (hQm a ha).2.symm (hYm b hb).2.symm
      (hnd3.2.2 a ha b (List.mem_cons_of_mem _ hb)) h1 h2
  have hqlm : ql ∈ q₁ :: Q' := by rw [hql]; simp
  have hch := cyc_iff.1 hcy'
  have hchQ : (q₁ :: Q').IsChain H := hch.infix ⟨[x], v :: (y₁ :: Y₁) ++ [x], by simp⟩
  have hchY : (y₁ :: Y₁).IsChain H := hch.infix ⟨x :: (q₁ :: Q') ++ [v], [x], by simp⟩
  have hchYQ : ((y₁ :: Y₁) ++ (q₁ :: Q')).IsChain H := by
    rw [List.isChain_append]
    refine ⟨hchY, hchQ, fun a ha b hb => ?_⟩
    rw [hyl] at ha
    simp at ha hb
    subst ha hb
    exact hs _ _ (hQY _ (by simp) _ hylm hq1 hyl')
  have hchQYQ : ((q₁ :: Q') ++ ((y₁ :: Y₁) ++ (q₁ :: Q'))).IsChain H := by
    rw [List.isChain_append]
    refine ⟨hchQ, hchYQ, fun a ha b hb => ?_⟩
    rw [hql] at ha
    simp at ha hb
    subst ha hb
    exact hQY _ hqlm _ (by simp) hql' hy1
  -- count the blocked steps
  have hvE : v ∈ S.erase u := mem_erase.2 ⟨hvu, hvS⟩
  have hxE : x ∈ (S.erase u).erase v := mem_erase.2 ⟨hxv, mem_erase.2 ⟨hxu, hxS⟩⟩
  have hcnt : #(nb H (S.erase u) v) + #(nb H ((S.erase u).erase v) x) ≤ 3 := by
    have e1 := mis_erase hs hu
    have e2 := mis_erase hs hvE
    have e3 := mis_erase hs hxE
    have e4 := hF S subset_rfl ⟨u, hu⟩
    omega
  have hex : ∃ e ∈ arcs yl (q₁ :: Q') y₁, H e.1 v ∧ H e.2 x := by
    by_contra hno
    push Not at hno
    have hcount := count_arcs (x := yl) (l := q₁ :: Q') (y := y₁) (fun z => decide (H z v))
      (fun z => decide (H z x)) (fun p hp => by simpa using hno p hp)
    have hylQ : yl ∉ q₁ :: Q' := fun h => hnd3.2.2 yl h yl (List.mem_cons_of_mem _ hylm) rfl
    have hy1Q : y₁ ∉ q₁ :: Q' := fun h => hnd3.2.2 y₁ h y₁ (by simp) rfl
    have hvY' : v ∉ y₁ :: Y₁ := (List.nodup_cons.1 hnd3.2.1).1
    have hvQ : v ∉ q₁ :: Q' := fun h => hnd3.2.2 v h v (by simp) rfl
    have hxQ : x ∉ q₁ :: Q' := fun h => hnd2.1 (List.mem_append_left _ h)
    have hxY' : x ∉ y₁ :: Y₁ := fun h =>
      hnd2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have b1 : (yl :: q₁ :: Q').countP (fun z => !decide (H z v)) ≤ #(nb H (S.erase u) v) := by
      refine countP_le_nb (List.nodup_cons.2 ⟨hylQ, hnd3.1⟩) (fun z hz => ?_) ?_ hs
      · rcases List.mem_cons.1 hz with rfl | h
        · exact mem_erase.2 ⟨(hYm _ hylm).2, (hYm _ hylm).1⟩
        · exact mem_erase.2 ⟨(hQm z h).2, (hQm z h).1⟩
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact hvY' (h ▸ hylm)
        · exact hvQ h
    have b2 : ((q₁ :: Q') ++ [y₁]).countP (fun z => !decide (H z x)) ≤
        #(nb H ((S.erase u).erase v) x) := by
      refine countP_le_nb ?_ (fun z hz => ?_) ?_ hs
      · rw [(List.perm_append_singleton y₁ _).nodup_iff]
        exact List.nodup_cons.2 ⟨hy1Q, hnd3.1⟩
      · rcases List.mem_append.1 hz with h | h
        · exact mem_erase.2 ⟨fun e => hvQ (e ▸ h), mem_erase.2 ⟨(hQm z h).2, (hQm z h).1⟩⟩
        · rw [List.mem_singleton.1 h]
          exact mem_erase.2 ⟨fun e => hvY' (e ▸ by simp), mem_erase.2 ⟨(hYm y₁ (by simp)).2,
            (hYm y₁ (by simp)).1⟩⟩
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact hxQ h
        · exact hxY' (by rw [List.mem_singleton.1 h]; simp)
    have b3 : (yl :: q₁ :: Q').length = (yl :: q₁ :: Q').countP (fun z => decide (H z v)) +
        (yl :: q₁ :: Q').countP (fun z => !decide (H z v)) := by
      have := List.length_eq_countP_add_countP (fun z => decide (H z v)) (l := yl :: q₁ :: Q')
      rw [this]; congr 1
    rw [List.length_cons] at b3
    omega
  obtain ⟨⟨a, b⟩, hab, hav, hbx⟩ := hex
  simp only at hav hbx
  -- the split of `Q` at that step
  obtain ⟨Q₁, Q₂, hQ, hhead, hlast⟩ : ∃ Q₁ Q₂, q₁ :: Q' = Q₁ ++ Q₂ ∧
      (Q₂ ++ (y₁ :: Y₁) ++ Q₁).head? = some b ∧ (Q₂ ++ (y₁ :: Y₁) ++ Q₁).getLast? = some a := by
    obtain ⟨X, X', e⟩ := mem_arcs_split hab
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨e1, e2, _⟩ := e
      refine ⟨[], q₁ :: Q', rfl, by simp [e2], ?_⟩
      rw [List.append_nil, hyl, ← e1, ← List.append_assoc]
      exact gl _
    | cons w X =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨_, e⟩ := e
      rcases List.eq_nil_or_concat X' with rfl | ⟨X'', w', rfl⟩
      · have e' : (q₁ :: Q') ++ [y₁] = (X ++ [a]) ++ [b] := by simpa using e
        obtain ⟨h1, h2⟩ := List.append_inj' e' rfl
        have h2' : y₁ = b := by simpa using h2
        refine ⟨q₁ :: Q', [], by simp, by simp [h2'], ?_⟩
        rw [h1, ← List.append_assoc]
        exact gl _
      · have e' : (q₁ :: Q') ++ [y₁] = (X ++ a :: b :: X'') ++ [w'] := by simpa using e
        obtain ⟨h1, h2⟩ := List.append_inj' e' rfl
        refine ⟨X ++ [a], b :: X'', by rw [h1]; simp, by simp, ?_⟩
        rw [← List.append_assoc]
        exact gl _
  have hKch : (Q₂ ++ (y₁ :: Y₁) ++ Q₁).IsChain H := by
    refine hchQYQ.infix ⟨Q₁, Q₂, ?_⟩
    rw [hQ]; simp
  have hfin : (x :: (Q₂ ++ (Z ++ P) ++ Q₁) ++ [v]).IsChain H := by
    rw [hYe, List.cons_append, List.isChain_cons, List.isChain_append]
    refine ⟨fun y hy => ?_, hKch, by simp, fun y hy w hw => ?_⟩
    · rw [List.head?_append, hhead] at hy
      simp at hy
      subst hy; exact hs _ _ hbx
    · rw [hlast] at hy
      simp at hy hw
      subst hy hw; exact hav
  rw [hQ] at hL hLm
  exact forward hc hpos hu hL hLm hux (hs _ _ huv) hfin

end TourSuperclass.Winding
