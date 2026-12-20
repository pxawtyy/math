import Mathlib
import Erdos159.Basic

open Finset SimpleGraph

namespace Erdos159

section Irregularity

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Tr(A⁴) combinatorial identity for C₄-free `G`:
`∑ u v, |N(u) ∩ N(v)|² + ∑ w, deg w = 2 * ∑ w, (deg w)²`. -/
theorem c4free_tr4_identity (h : NoC4 G) :
    (∑ u : V, ∑ v : V, ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) +
        (∑ w : V, G.degree w) =
      2 * (∑ w : V, (G.degree w) ^ 2) := by
  classical
  -- off-diagonal codegrees are ≤ 1, hence their squares equal themselves
  have hcn : ∀ u v : V, u ≠ v →
      ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2 =
        (G.neighborFinset u ∩ G.neighborFinset v).card := by
    intro u v huv
    have hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp hb
      have e1 : G.Adj u a := (SimpleGraph.mem_neighborFinset (G := G) u a).mp ha'.1
      have e2 : G.Adj v a := (SimpleGraph.mem_neighborFinset (G := G) v a).mp ha'.2
      have e3 : G.Adj u b := (SimpleGraph.mem_neighborFinset (G := G) u b).mp hb'.1
      have e4 : G.Adj v b := (SimpleGraph.mem_neighborFinset (G := G) v b).mp hb'.2
      exact common_neighbor_unique h huv e1 e2 e3 e4
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
  -- diagonal terms
  have hdiag : ∀ u : V, ((G.neighborFinset u ∩ G.neighborFinset u).card) ^ 2 =
      (G.degree u) ^ 2 := by
    intro u
    rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree]
  -- split each inner sum at the diagonal
  have hsplit : ∀ u : V,
      (∑ v : V, ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) =
        (G.degree u) ^ 2 +
          ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag u]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_erase] at hv
    exact hcn u v (Ne.symm hv.1)
  -- double counting for the off-diagonal sum
  have hdouble : (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (G.neighborFinset u ∩ G.neighborFinset v).card) =
      ∑ w : V, G.degree w * (G.degree w - 1) := by
    have hS1 : (Finset.univ.sigma (fun u => (Finset.univ.erase u).sigma
        (fun v => G.neighborFinset u ∩ G.neighborFinset v))).card =
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (G.neighborFinset u ∩ G.neighborFinset v).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_sigma]
    have hS2 : (Finset.univ.sigma (fun w => (G.neighborFinset w).offDiag)).card =
        ∑ w : V, G.degree w * (G.degree w - 1) := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree,
        Nat.mul_sub_left_distrib, mul_one]
    rw [← hS1, ← hS2]
    apply Finset.card_bij (fun p _ => ⟨p.2.2, p.1, p.2.1⟩)
    · intro p hp
      obtain ⟨u, v, w⟩ := p
      simp only [Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and] at hp
      obtain ⟨hvu, hw⟩ := hp
      rw [Finset.mem_erase] at hvu
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and]
      rw [Finset.mem_offDiag]
      refine ⟨?_, ?_, hvu.1.symm⟩
      · exact (SimpleGraph.mem_neighborFinset (G := G) w u).mpr hw.1.symm
      · exact (SimpleGraph.mem_neighborFinset (G := G) w v).mpr hw.2.symm
    · intro p hp q hq hpq
      obtain ⟨u₁, v₁, w₁⟩ := p
      obtain ⟨u₂, v₂, w₂⟩ := q
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hpq
      obtain ⟨rfl, rfl, rfl⟩ := hpq
      rfl
    · intro q hq
      obtain ⟨w, u, v⟩ := q
      simp only [Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and] at hq
      rw [Finset.mem_offDiag] at hq
      obtain ⟨huN, hvN, hne⟩ := hq
      rw [G.mem_neighborFinset] at huN hvN
      refine ⟨⟨u, v, w⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and]
      constructor
      · rw [Finset.mem_erase]
        exact ⟨hne.symm, Finset.mem_univ _⟩
      · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨huN.symm, hvN.symm⟩
  -- assemble
  have htot : (∑ u : V, ∑ v : V, ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) =
      (∑ w : V, (G.degree w) ^ 2) + ∑ w : V, G.degree w * (G.degree w - 1) := by
    rw [← hdouble]
    symm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact (hsplit u).symm
  rw [htot, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  cases d : G.degree w with
  | zero => simp
  | succ n =>
    simp [Nat.succ_sub_one]
    ring

end Irregularity

end Erdos159
