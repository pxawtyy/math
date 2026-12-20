import Mathlib

open Finset SimpleGraph

namespace Erdos159

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

open scoped Classical in
/-- Independent finsets contained in `s`. -/
noncomputable def indepFinset (H : SimpleGraph V) (s : Finset V) : Finset (Finset V) :=
  s.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ H.Adj a b)

/-- Hard‑core partition function restricted to a finset `s`. -/
noncomputable def hardCoreZOn (H : SimpleGraph V) (s : Finset V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indepFinset H s, lam ^ I.card

/-- Vertices of `s` isolated inside `s`. -/
noncomputable def isoIn (H : SimpleGraph V) [DecidableRel H.Adj] (s : Finset V) : ℕ :=
  letI : ∀ v : V, DecidablePred (· ∈ H.neighborSet v) :=
    fun v => SimpleGraph.neighborSet.memDecidable (G := H) v
  (s.filter (fun v => (s.filter (· ∈ H.neighborSet v)).card = 0)).card

theorem mem_indepFinset {s I : Finset V} :
    I ∈ indepFinset H s ↔
      I ⊆ s ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ H.Adj a b := by
  simp [indepFinset]

theorem isoIn_iff {s : Finset V} {w : V} :
    w ∈ s.filter (fun v => (s.filter (· ∈ H.neighborSet v)).card = 0) ↔
      w ∈ s ∧ ∀ x ∈ s, ¬ H.Adj w x := by
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hws, hcard⟩
    refine ⟨hws, fun x hx hbad => ?_⟩
    have hxmem : x ∈ s.filter (· ∈ H.neighborSet w) := Finset.mem_filter.mpr ⟨hx, hbad⟩
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hxmem
    exact absurd hxmem (Finset.notMem_empty x)
  · rintro ⟨hws, hfor⟩
    refine ⟨hws, ?_⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    exact hfor x hx.1 hx.2

/-- One‑vertex recurrence for the hard‑core partition function on a finset:
splitting independent sets by whether they contain `v`. -/
theorem hardCoreZOn_erase_add {s : Finset V} {v : V} (hv : v ∈ s) (lam : ℝ) :
    hardCoreZOn H s lam = hardCoreZOn H (s.erase v) lam +
      lam * hardCoreZOn H (s.filter (fun x => x ≠ v ∧ ¬ H.Adj v x)) lam := by
  set t := s.filter (fun x => x ≠ v ∧ ¬ H.Adj v x) with ht
  have hA : (indepFinset H s).filter (fun I => v ∉ I) = indepFinset H (s.erase v) := by
    ext I
    simp only [mem_indepFinset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hsub, hindep⟩, hvI⟩
      exact ⟨Finset.subset_erase.mpr ⟨hsub, hvI⟩, hindep⟩
    · rintro ⟨hsub, hindep⟩
      exact ⟨⟨(Finset.subset_erase.mp hsub).1, hindep⟩, (Finset.subset_erase.mp hsub).2⟩
  have hB : ∑ I ∈ (indepFinset H s).filter (fun I => v ∈ I), lam ^ I.card =
      lam * hardCoreZOn H t lam := by
    rw [hardCoreZOn, Finset.mul_sum]
    refine Finset.sum_bij (fun I _ => I.erase v) ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨hImem, hvI⟩ := Finset.mem_filter.mp hI
      obtain ⟨hsubI, hindepI⟩ := mem_indepFinset.mp hImem
      rw [mem_indepFinset]
      constructor
      · intro x hx
        rw [Finset.mem_erase] at hx
        rw [ht, Finset.mem_filter]
        exact ⟨hsubI hx.2, hx.1, hindepI v hvI x hx.2 (Ne.symm hx.1)⟩
      · intro a ha b hb hab
        exact hindepI a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab
    · intro I hI J hJ hEq
      have hvI : v ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      have hvJ : v ∈ J := (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
      calc I = insert v (I.erase v) := (Finset.insert_erase hvI).symm
        _ = insert v (J.erase v) := by rw [hEq]
        _ = J := Finset.insert_erase hvJ
    · intro J hJ
      obtain ⟨hsubJ, hindepJ⟩ := mem_indepFinset.mp (Finset.mem_coe.mp hJ)
      have hvJ : v ∉ J := by
        intro hvJ
        have := hsubJ hvJ
        rw [ht, Finset.mem_filter] at this
        exact this.2.1 rfl
      refine ⟨insert v J, ?_, Finset.erase_insert hvJ⟩
      show insert v J ∈ (indepFinset H s).filter (fun I => v ∈ I)
      rw [Finset.mem_filter, mem_indepFinset]
      constructor
      · constructor
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact (Finset.mem_filter.mp (hsubJ hx)).1
        · intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha
          · rcases hb with hb | hb
            · exact absurd hb.symm hab
            · have hb2 := hsubJ hb
              rw [ht, Finset.mem_filter] at hb2
              exact hb2.2.2
          · rcases hb with rfl | hb
            · have ha2 := hsubJ ha
              rw [ht, Finset.mem_filter] at ha2
              intro hadj
              exact ha2.2.2 hadj.symm
            · exact hindepJ a ha b hb hab
      · exact Finset.mem_insert_self v J
    · intro I hI
      have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
      rw [← Finset.card_erase_add_one hvI, pow_succ']
  calc hardCoreZOn H s lam
      = (∑ I ∈ (indepFinset H s).filter (fun I => v ∈ I), lam ^ I.card) +
          ∑ I ∈ (indepFinset H s).filter (fun I => v ∉ I), lam ^ I.card :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = hardCoreZOn H (s.erase v) lam + lam * hardCoreZOn H t lam := by
        simp only [hB, hA, hardCoreZOn, add_comm]

set_option maxHeartbeats 1600000 in
/-- Formula for the hard‑core partition function on any finset in a graph of
maximum degree at most `1`, by induction on a bound for `s.card`:
`Z_s(λ) = (1+λ)^{a(s)} (1+2λ)^b` for some `b` with `a(s) + 2b = |s|`,
where `a(s)` counts vertices isolated inside `s`. -/
theorem hardCoreZOn_formula_aux (hdeg : ∀ v : V, H.degree v ≤ 1) (lam : ℝ) :
    ∀ n : ℕ, ∀ s : Finset V, s.card ≤ n →
      ∃ b : ℕ, hardCoreZOn H s lam = (1 + lam) ^ isoIn H s * (1 + 2 * lam) ^ b ∧
        isoIn H s + 2 * b = s.card := by
  have hempty : indepFinset H (∅ : Finset V) = {∅} := by
    ext I
    simp only [indepFinset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.subset_empty.mp h.1
    · intro h
      subst h
      exact ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  have huniq1 : ∀ {a w1 w2 : V}, H.Adj a w1 → H.Adj a w2 → w1 = w2 := by
    intro a w1 w2 h1 h2
    have hcard : (H.neighborFinset a).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg a
    exact (Finset.card_le_one_iff.mp hcard) ((H.mem_neighborFinset a w1).mpr h1)
      ((H.mem_neighborFinset a w2).mpr h2)
  intro n
  induction n with
  | zero =>
      intro s hs
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
      subst hs0
      exact ⟨0, by simp [hardCoreZOn, hempty, isoIn], by simp [isoIn]⟩
  | succ n ih =>
      intro s hs
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨v, hv⟩
      · exact ⟨0, by simp [hardCoreZOn, hempty, isoIn], by simp [isoIn]⟩
      · by_cases hiso : (s.filter (· ∈ H.neighborSet v)).card = 0
        · -- `v` is isolated inside `s`
          have hiso_forall : ∀ x ∈ s, ¬ H.Adj v x :=
            (isoIn_iff.mp (Finset.mem_filter.mpr ⟨hv, hiso⟩)).2
          have ht_eq : s.filter (fun x => x ≠ v ∧ ¬ H.Adj v x) = s.erase v := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hxs, hxv, -⟩
              exact ⟨hxv, hxs⟩
            · rintro ⟨hxv, hxs⟩
              exact ⟨hxs, hxv, hiso_forall x hxs⟩
          have hcard_erase : (s.erase v).card ≤ n := by
            have h1 := Finset.card_erase_add_one hv
            omega
          obtain ⟨b, ihZ, ihcard⟩ := ih (s.erase v) hcard_erase
          have hiso_filter : s.filter (fun v => (s.filter (· ∈ H.neighborSet v)).card = 0)
              = insert v ((s.erase v).filter
                  (fun v => ((s.erase v).filter (· ∈ H.neighborSet v)).card = 0)) := by
            ext w
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem, SimpleGraph.mem_neighborSet, not_and]
            constructor
            · rintro ⟨hws, hfor⟩
              by_cases hwv : w = v
              · exact Or.inl hwv
              · refine Or.inr ⟨Finset.mem_erase.mpr ⟨hwv, hws⟩, fun x hx =>
                  hfor x (Finset.mem_erase.mp hx).2⟩
            · rintro (rfl | ⟨hw_erase, hfor⟩)
              · exact ⟨hv, hiso_forall⟩
              · obtain ⟨hwv, hws⟩ := Finset.mem_erase.mp hw_erase
                refine ⟨hws, fun x hx hxadj => ?_⟩
                by_cases hxv : x = v
                · subst hxv
                  exact hiso_forall w hws hxadj.symm
                · have hmem : x ∈ s.erase w :=
                    Finset.mem_erase.mpr ⟨(H.ne_of_adj hxadj).symm, hx⟩
                  exact hfor x hmem hxadj
          have hnotmem : v ∉ (s.erase v).filter
              (fun v => ((s.erase v).filter (· ∈ H.neighborSet v)).card = 0) := by
            simp
          have hiso_card : isoIn H s = isoIn H (s.erase v) + 1 := by
            have h1 := congrArg Finset.card hiso_filter
            rw [Finset.card_insert_of_notMem hnotmem] at h1
            unfold isoIn
            convert h1 using 2
            · congr 1
              ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨h1, ?_⟩
                have hfilter_eq : (s.erase v).filter (· ∈ H.neighborSet w) =
                    (s.erase w).filter (· ∈ H.neighborSet w) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborSet]
                  constructor
                  · rintro ⟨⟨hxv, hxs⟩, hadj⟩
                    exact ⟨⟨(H.ne_of_adj hadj).symm, hxs⟩, hadj⟩
                  · rintro ⟨⟨hxw, hxs⟩, hadj⟩
                    refine ⟨⟨?_, hxs⟩, hadj⟩
                    intro hxv
                    subst hxv
                    exact hiso_forall w (Finset.mem_erase.mp h1).2 hadj.symm
                rw [hfilter_eq] at h2
                exact h2
              · rintro ⟨h1, h2⟩
                refine ⟨h1, ?_⟩
                have hfilter_eq : (s.erase w).filter (· ∈ H.neighborSet w) =
                    (s.erase v).filter (· ∈ H.neighborSet w) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborSet]
                  constructor
                  · rintro ⟨⟨hxw, hxs⟩, hadj⟩
                    refine ⟨⟨?_, hxs⟩, hadj⟩
                    intro hxv
                    subst hxv
                    exact hiso_forall w (Finset.mem_erase.mp h1).2 hadj.symm
                  · rintro ⟨⟨hxv, hxs⟩, hadj⟩
                    exact ⟨⟨(H.ne_of_adj hadj).symm, hxs⟩, hadj⟩
                rw [hfilter_eq] at h2
                exact h2
          refine ⟨b, ?_, ?_⟩
          · have hZ := hardCoreZOn_erase_add (H := H) hv lam
            rw [ht_eq] at hZ
            rw [hZ, ihZ, hiso_card]
            ring
          · have h1 := Finset.card_erase_add_one hv
            omega
        · -- `v` has a neighbour `u` in `s`; the pair `{v,u}` is a component
          have hnonempty : (s.filter (H.Adj v)).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hiso)
          obtain ⟨u, hu⟩ := hnonempty
          rw [Finset.mem_filter] at hu
          have hus : u ∈ s := hu.1
          have hadjvu : H.Adj v u := hu.2
          have huv_ne : u ≠ v := Ne.symm (H.ne_of_adj hadjvu)
          set s2 := (s.erase v).erase u with hs2
          have ht_eq : s.filter (fun x => x ≠ v ∧ ¬ H.Adj v x) = s2 := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase, hs2]
            constructor
            · rintro ⟨hxs, hxv, hnot⟩
              refine ⟨fun hxu => ?_, hxv, hxs⟩
              subst hxu
              exact hnot hadjvu
            · rintro ⟨hxu, hxv, hxs⟩
              exact ⟨hxs, hxv, fun hadj => hxu (huniq1 hadjvu hadj).symm⟩
          have ht_eq2 : (s.erase v).filter (fun x => x ≠ u ∧ ¬ H.Adj u x) = s2 := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase, hs2]
            constructor
            · rintro ⟨⟨hxv, hxs⟩, hxu, -⟩
              exact ⟨hxu, hxv, hxs⟩
            · rintro ⟨hxu, hxv, hxs⟩
              exact ⟨⟨hxv, hxs⟩, hxu, fun hadj => hxv (huniq1 hadjvu.symm hadj).symm⟩
          have hiso_filter : s.filter (fun v => (s.filter (· ∈ H.neighborSet v)).card = 0)
              = s2.filter (fun v => (s2.filter (· ∈ H.neighborSet v)).card = 0) := by
            ext w
            simp only [isoIn_iff, hs2, Finset.mem_erase]
            constructor
            · rintro ⟨hws, hfor⟩
              have hwv : w ≠ v := fun h => by
                subst h
                exact hfor u hus hadjvu
              have hwu : w ≠ u := fun h => by
                subst h
                exact hfor v hv hadjvu.symm
              exact ⟨⟨hwu, hwv, hws⟩, fun x hx => hfor x hx.2.2⟩
            · rintro ⟨⟨hwu, hwv, hws⟩, hfor⟩
              refine ⟨hws, fun x hx hxadj => ?_⟩
              by_cases hxv : x = v
              · subst hxv
                exact hwu (huniq1 hadjvu hxadj.symm).symm
              · by_cases hxu : x = u
                · subst hxu
                  exact hwv (huniq1 hadjvu.symm hxadj.symm).symm
                · exact hfor x ⟨hxu, hxv, hx⟩ hxadj
          have hiso_card : isoIn H s = isoIn H s2 := by
            unfold isoIn
            exact congrArg Finset.card hiso_filter
          have hcard_s2 : s2.card ≤ n := by
            have h1 := Finset.card_erase_add_one hv
            have h2 := Finset.card_erase_add_one
              (s := s.erase v) (Finset.mem_erase.mpr ⟨huv_ne, hus⟩)
            rw [← hs2] at h2
            omega
          obtain ⟨b, ihZ, ihcard⟩ := ih s2 hcard_s2
          refine ⟨b + 1, ?_, ?_⟩
          · have hZ1 := hardCoreZOn_erase_add (H := H) hv lam
            rw [ht_eq] at hZ1
            have hZ2 := hardCoreZOn_erase_add (H := H) (s := s.erase v) (v := u)
              (Finset.mem_erase.mpr ⟨huv_ne, hus⟩) lam
            rw [ht_eq2, ← hs2] at hZ2
            rw [hZ1, hZ2, ihZ, hiso_card]
            ring
          · have h1 := Finset.card_erase_add_one hv
            have h2 := Finset.card_erase_add_one
              (s := s.erase v) (Finset.mem_erase.mpr ⟨huv_ne, hus⟩)
            rw [← hs2] at h2
            omega

open scoped Classical in
/-- Hard‑core partition function of `H` (hydrogen pt1, turn 8, Lemma G3;
formalised following the route proposed in pt2 turn 3). -/
noncomputable def hardCoreZ (H : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ S : Finset V, if H.IsIndepSet (S : Set V) then lam ^ S.card else 0

/-- Number of isolated vertices of `H` (vertices with no neighbours,
counted inside the universe `isoIn`). -/
noncomputable def isoCount (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  isoIn H Finset.univ

set_option maxHeartbeats 1600000 in
/-- **Hard‑core matching partition** (hydrogen pt1, turn 8, Lemma G3 core):
if `H` has maximum degree at most `1` (a matching plus isolated vertices),
then `Z_H(λ) = (1+λ)^{iso} (1+2λ)^{|E|}`. -/
theorem hard_core_matching_partition (hdeg : ∀ v : V, H.degree v ≤ 1) (lam : ℝ) :
    hardCoreZ H lam = (1 + lam) ^ isoCount H * (1 + 2 * lam) ^ H.edgeFinset.card := by
  obtain ⟨b, hZ, hcard_eq⟩ := hardCoreZOn_formula_aux hdeg lam (Fintype.card V)
    Finset.univ (le_refl _)
  have hiso : isoIn H Finset.univ = isoCount H := by
    unfold isoCount
    rfl
  have hsumdeg : ∑ v : V, H.degree v = 2 * #H.edgeFinset :=
    SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hdegcount : ∑ v : V, H.degree v =
      (Finset.univ.filter (fun v => H.degree v ≠ 0)).card := by
    have h1 : ∑ v : V, H.degree v =
        ∑ v ∈ Finset.univ.filter (fun v => H.degree v ≠ 0), H.degree v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : H.degree v = 0 <;> simp [hv]
    rw [h1]
    calc ∑ v ∈ Finset.univ.filter (fun v => H.degree v ≠ 0), H.degree v
        = ∑ _v ∈ Finset.univ.filter (fun v => H.degree v ≠ 0), 1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have h1deg := hdeg v
          have h2 : H.degree v ≠ 0 := (Finset.mem_filter.mp hv).2
          omega
      _ = (Finset.univ.filter (fun v => H.degree v ≠ 0)).card := by simp
  have hpart : isoCount H + (Finset.univ.filter (fun v => H.degree v ≠ 0)).card =
      Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v => H.degree v ≠ 0)
    simp only [Finset.card_univ] at h
    have h3 : (Finset.univ.filter (fun v => ¬ (H.degree v ≠ 0))) =
        Finset.univ.filter (fun v => H.degree v = 0) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    rw [h3] at h
    have h1 : isoCount H = (Finset.univ.filter (fun v => H.degree v = 0)).card := by
      unfold isoCount isoIn
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcard
        simp only [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          SimpleGraph.mem_neighborFinset]
        intro x hxadj
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcard
        exact hcard x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxadj⟩)
      · intro hdeg0
        simp only [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          SimpleGraph.mem_neighborFinset] at hdeg0
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_filter] at hx
        exact hdeg0 x hx.2
    rw [h1]
    omega
  have hcu : (#(Finset.univ : Finset V)) = Fintype.card V := Finset.card_univ
  have hb : b = #H.edgeFinset := by
    rw [hiso, hcu] at hcard_eq
    have h3 : (Finset.univ.filter (fun v => H.degree v ≠ 0)).card = 2 * #H.edgeFinset := by
      rw [← hdegcount, hsumdeg]
    have h4 : isoCount H + 2 * b = isoCount H + 2 * #H.edgeFinset := by
      rw [hcard_eq, ← hpart, h3]
    have h5 : 2 * b = 2 * #H.edgeFinset := Nat.add_left_cancel h4
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h5
  have hZeq : hardCoreZ H lam = hardCoreZOn H Finset.univ lam := by
    rw [hardCoreZ, hardCoreZOn, indepFinset, Finset.powerset_univ, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ H.Adj a b
    · have hI2 : H.IsIndepSet (I : Set V) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro x hx y hy hxy
        exact hI x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
      rw [if_pos hI2, if_pos hI]
    · have hI2 : ¬ H.IsIndepSet (I : Set V) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro hpair
        apply hI
        intro a ha b hb hab
        exact hpair (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
      rw [if_neg hI2, if_neg hI]
  rw [hZeq, hZ, hiso, hb]


end Erdos159
