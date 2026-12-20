import Mathlib

open Finset Matrix

namespace Erdos159

/-- Trace of a block matrix is the sum of the traces of the diagonal blocks. -/
theorem trace_fromBlocks_aux {t r : ℕ}
    (A : Matrix (Fin t) (Fin t) ℝ) (B : Matrix (Fin t) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin t) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Degree‑4 block trace decomposition (hydrogen pt1, turn 12, Theorem K.1):
for the block matrix `A = [[0, M], [Mᵀ, H]]`,
`Tr(A⁴) = 2·Tr((M·Mᵀ)²) + 4·Tr(M·H²·Mᵀ) + Tr(H⁴)`. -/
theorem c4_free_deg4_block_trace {t r : ℕ}
    (M : Matrix (Fin t) (Fin r) ℝ) (H : Matrix (Fin r) (Fin r) ℝ) :
    ((Matrix.fromBlocks 0 M Mᵀ H) ^ 4).trace =
      2 * ((M * Mᵀ) ^ 2).trace + 4 * (M * H ^ 2 * Mᵀ).trace + (H ^ 4).trace := by
  set A : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) ℝ := Matrix.fromBlocks 0 M Mᵀ H with hA
  have hsq : A * A = Matrix.fromBlocks (M * Mᵀ) (M * H) (H * Mᵀ) (Mᵀ * M + H * H) := by
    simp [hA, Matrix.fromBlocks_multiply]
  have h4 : A ^ 4 = (A * A) * (A * A) := by
    simp [pow_succ, Matrix.mul_assoc]
  have e0 : ((M * Mᵀ) * (M * Mᵀ)).trace = ((M * Mᵀ) ^ 2).trace := by
    rw [pow_two]
  have e1 : ((Mᵀ * M) * (Mᵀ * M)).trace = ((M * Mᵀ) ^ 2).trace := by
    have e := Matrix.trace_mul_comm Mᵀ (M * Mᵀ * M)
    rw [pow_two]
    simp only [Matrix.mul_assoc] at e ⊢
    exact e
  have e2 : ((H * Mᵀ) * (M * H)).trace = (M * H ^ 2 * Mᵀ).trace := by
    rw [pow_two H, ← Matrix.mul_assoc M H H]
    exact Matrix.trace_mul_cycle H Mᵀ (M * H)
  have e3 : ((Mᵀ * M) * (H * H)).trace = (M * H ^ 2 * Mᵀ).trace := by
    rw [pow_two H]
    exact (Matrix.trace_mul_cycle M (H * H) Mᵀ).symm
  have e4 : ((H * H) * (Mᵀ * M)).trace = (M * H ^ 2 * Mᵀ).trace := by
    rw [pow_two H, ← Matrix.mul_assoc (H * H) Mᵀ M]
    exact Matrix.trace_mul_cycle (H * H) Mᵀ M
  have eTL : ((M * H) * (H * Mᵀ)).trace = (M * H ^ 2 * Mᵀ).trace := by
    rw [pow_two H, ← Matrix.mul_assoc M H H, Matrix.mul_assoc (M * H) H Mᵀ]
  have hH4 : H ^ 4 = (H * H) * (H * H) := by
    rw [← pow_two H, ← pow_add]
  rw [h4, hsq, Matrix.fromBlocks_multiply, trace_fromBlocks_aux]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [e0, e1, e2, e3, e4, eTL, hH4]
  ring

/-- If `A^2 = d • 1 + B` and `A *ᵥ 1 = d • 1`, then `B *ᵥ 1 = (d·(d-1)) • 1`
(hydrogen pt1, turn 12, Theorem K: `B·1 = d(d-1)·1`). -/
theorem B_mulVec_one_of_sq_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (hA2 : A ^ 2 = d • (1 : Matrix (Fin n) (Fin n) ℝ) + B)
    (hA1 : A *ᵥ (1 : Fin n → ℝ) = d • (1 : Fin n → ℝ)) :
    B *ᵥ (1 : Fin n → ℝ) = (d * (d - 1)) • (1 : Fin n → ℝ) := by
  have hB : B = A * A - d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [pow_two] at hA2
    rw [add_comm] at hA2
    exact eq_sub_of_add_eq hA2.symm
  calc B *ᵥ (1 : Fin n → ℝ)
      = (A * A) *ᵥ (1 : Fin n → ℝ) - (d • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (1 : Fin n → ℝ) := by
        rw [hB, Matrix.sub_mulVec]
    _ = (d * d) • (1 : Fin n → ℝ) - d • (1 : Fin n → ℝ) := by
        congr 1
        · rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_smul, hA1, smul_smul]
        · rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (d * (d - 1)) • (1 : Fin n → ℝ) := by
        rw [← sub_smul]
        congr 1
        ring


end Erdos159
