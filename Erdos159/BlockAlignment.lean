import Mathlib

import Erdos159.Turan
open Finset SimpleGraph

namespace Erdos159

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


/-- Lemma E block‑alignment coupling, natural‑number form (hydrogen pt1/pt2
bridge target; statement shape proposed in pt2 turn 3): if the induced
subgraph on `W` has `2·|E| ≤ M_E`, then there is an independent finset
`I ⊆ W` in `G` with `|W|² ≤ |I|·(M_E + |W|)`.  Proof: Turán
(`turan_indep_card_ge_avg_deg`, above) applied to `G.induce W`, transported
along `Subtype.val`. -/
theorem lema_E_block_alignment_turan_nat {W : Finset V} {M_E : ℕ}
    (hE : 2 * (G.induce (W : Set V)).edgeFinset.card ≤ M_E) :
    ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
      W.card ^ 2 ≤ I.card * (M_E + W.card) := by
  classical
  obtain ⟨I', hI'indep, hI'card⟩ := turan_indep_card_ge_avg_deg (G := G.induce (W : Set V))
  refine ⟨I'.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_coe.mp y.property
  · rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    intro hadj
    exact hI'indep x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
  · have hcard : (I'.image Subtype.val).card = I'.card :=
      Finset.card_image_of_injOn Subtype.val_injective.injOn
    have hm : Fintype.card ↥(W : Set V) = W.card := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      simp
    rw [hcard]
    by_cases hW0 : W.card = 0
    · simp [hW0]
    · have hmpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW0
      have hmne : (W.card : ℝ) ≠ 0 := ne_of_gt hmpos
      rw [hm] at hI'card
      have hden : (0 : ℝ) < 2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) / (W.card : ℝ) + 1 := by
        positivity
      have h1 : (W.card : ℝ) ≤ (I'.card : ℝ) *
          (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) / (W.card : ℝ) + 1) :=
        (div_le_iff₀ hden).mp hI'card
      have hE2 : (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ)) ≤ (M_E : ℝ) := by
        exact_mod_cast hE
      have h2 : (W.card : ℝ) ^ 2 ≤ (I'.card : ℝ) *
          (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) + (W.card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
        have heq : (W.card : ℝ) * ((I'.card : ℝ) *
              (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) / (W.card : ℝ) + 1)) =
            (I'.card : ℝ) * (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) + (W.card : ℝ)) := by
          field_simp
        rw [heq] at hmul
        rw [pow_two]
        exact hmul
      have hreal : (W.card : ℝ) ^ 2 ≤ (I'.card : ℝ) * ((M_E : ℝ) + (W.card : ℝ)) := by
        refine le_trans h2 ?_
        exact mul_le_mul_of_nonneg_left (add_le_add_left hE2 _) (Nat.cast_nonneg _)
      exact_mod_cast hreal

/-- Lemma E block‑alignment coupling, real form (hydrogen pt2 turn 3
target): under `2·|E(G[W])| ≤ M_E`, there is an independent `I ⊆ W` in `G`
with `|W| / (M_E/|W| + 1) ≤ |I|`.  Instantiating `M_E` from the
`lema_E_identity` of Module6 closes the Lemma E alignment step. -/
theorem lema_E_block_alignment_turan {W : Finset V} (hW : 0 < W.card) {M_E : ℕ}
    (hE : 2 * (G.induce (W : Set V)).edgeFinset.card ≤ M_E) :
    ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
      (W.card : ℝ) / ((M_E : ℝ) / (W.card : ℝ) + 1) ≤ (I.card : ℝ) := by
  obtain ⟨I, hIW, hIindep, hnat⟩ := lema_E_block_alignment_turan_nat (G := G) hE
  refine ⟨I, hIW, hIindep, ?_⟩
  have hmpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW
  have hmne : (W.card : ℝ) ≠ 0 := ne_of_gt hmpos
  have hden : (0 : ℝ) < (M_E : ℝ) / (W.card : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hden]
  have hreal : (W.card : ℝ) ^ 2 ≤ (I.card : ℝ) * ((M_E : ℝ) + (W.card : ℝ)) := by
    exact_mod_cast hnat
  have heq : (I.card : ℝ) * ((M_E : ℝ) / (W.card : ℝ) + 1) =
      (I.card : ℝ) * ((M_E : ℝ) + (W.card : ℝ)) / (W.card : ℝ) := by
    field_simp
  rw [heq, le_div_iff₀ hmpos]
  rw [pow_two] at hreal
  exact hreal

end Erdos159
