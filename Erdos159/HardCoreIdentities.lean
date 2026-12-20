import Mathlib

open Finset Matrix

namespace Erdos159

/-- Lemma F random‑`I₀` barrier (hydrogen pt1, turn 7, Theorem 4.1):
for `1 ≤ m ≤ q`, `1 ≤ r ≤ q`,
`m * (q - 1) * r ≤ q * ((m - 1) * r + (q - m))` over ℝ,
since the difference of the two sides is `-(q - m)(r - q) ≥ 0`.
Hence Turán applied to the expected degree over random `(W, I₀)` never
certifies more than `q`. -/
theorem lema_F_random_I0_barrier {m r q : ℕ} (hmq : m ≤ q) (hrq : r ≤ q) :
    (m : ℝ) * ((q : ℝ) - 1) * (r : ℝ) ≤
      (q : ℝ) * (((m : ℝ) - 1) * (r : ℝ) + ((q : ℝ) - (m : ℝ))) := by
  have h1 : (0 : ℝ) ≤ (q : ℝ) - (m : ℝ) := by
    have h : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
    linarith
  have h2 : (r : ℝ) - (q : ℝ) ≤ 0 := by
    have h : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
    linarith
  have hprod : ((q : ℝ) - (m : ℝ)) * ((r : ℝ) - (q : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1 h2
  nlinarith [hprod]

/-- Lemma E identity (hydrogen pt1, turn 6): for a doubly stochastic
`{0,1}`‑pattern matrix `P` (row and column sums `1`), a centred vector `g`
(`∑ g = 0`) and `β : ℝ`,
`⟪β•1 + g, P(β•1 + g)⟫ = β² q + ⟪g, Pg⟫`. -/
theorem lema_E_identity {q : ℕ} (P : Matrix (Fin q) (Fin q) ℝ)
    (hrow : ∀ x, ∑ y, P x y = 1) (hcol : ∀ y, ∑ x, P x y = 1)
    (g : Fin q → ℝ) (hg : ∑ x, g x = 0) (β : ℝ) :
    (β • (fun _ => (1 : ℝ)) + g) ⬝ᵥ (P *ᵥ (β • (fun _ => (1 : ℝ)) + g)) =
      β ^ 2 * (q : ℝ) + g ⬝ᵥ (P *ᵥ g) := by
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
    funext x
    simp [Matrix.mulVec, dotProduct, hrow x]
  have hPg_sum : ∑ x, (P *ᵥ g) x = 0 := by
    have e : ∑ x, (P *ᵥ g) x = ∑ y, g y := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, hcol y, one_mul]
    rw [e, hg]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hP1]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  have hc1 : (fun _ => (1 : ℝ)) ⬝ᵥ (P *ᵥ g) = 0 := by
    simp [dotProduct, hPg_sum]
  have hc2 : g ⬝ᵥ (β • (fun _ => (1 : ℝ))) = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← Finset.sum_mul, hg, zero_mul]
  have h11 : (fun _ : Fin q => (1 : ℝ)) ⬝ᵥ (fun _ : Fin q => (1 : ℝ)) = (q : ℝ) := by
    simp [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [smul_dotProduct, dotProduct_smul, hc1, hc2, h11]
  ring


end Erdos159
