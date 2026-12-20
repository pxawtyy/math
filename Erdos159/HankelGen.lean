import Mathlib

open Finset Matrix

namespace Erdos159

/-- Degree‑8 trace expansion (hydrogen pt1, turn 14, Theorem N.1):
`Tr((d•1 + B)⁴) = n·d⁴ + 6d²·Tr(B²) + 4d·Tr(B³) + Tr(B⁴)` when
`Tr(B) = 0`.  Combined with `Tr(B²) = n·d·(d-1)` this gives
`Tr(A⁸) = 7·n·d⁴ - 6·n·d³ + 4d·Tr(B³) + Tr(B⁴)` for `A² = d•1 + B`. -/
theorem trace_pow4_add_smul_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (hBtr : B.trace = 0) :
    ((d • (1 : Matrix (Fin n) (Fin n) ℝ) + B) ^ 4).trace =
      (n : ℝ) * d ^ 4 + 6 * d ^ 2 * (B * B).trace + 4 * d * (B ^ 3).trace + (B ^ 4).trace := by
  have hexp : (d • (1 : Matrix (Fin n) (Fin n) ℝ) + B) ^ 4 =
      d ^ 4 • (1 : Matrix (Fin n) (Fin n) ℝ) + (4 * d ^ 3) • B + (6 * d ^ 2) • (B * B) +
        (4 * d) • (B ^ 3) + B ^ 4 := by
    simp only [pow_succ, pow_zero, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  rw [hexp]
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hBtr, pow_succ]
  ring

/-- Generalised Hankel pseudo‑moment matrix (hydrogen pt1, turns 13–14,
Theorems M.2/N.2): for any size `k`, the Hankel matrix of the two‑point
measure `p₊ δ_r + p₋ δ_{-r}` is positive semidefinite for `p₊, p₋ ≥ 0`,
as a sum of two squares.  This is the exact algebraic core of the
degree‑8 (and in fact arbitrary even degree) formal saturation barrier. -/
noncomputable def hankelGen (k : ℕ) (pp pm r : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => pp * r ^ (i.val + j.val) + pm * (-r) ^ (i.val + j.val)

theorem hankelGen_posSemidef {k : ℕ} {pp pm r : ℝ} (hpp : 0 ≤ pp) (hpm : 0 ≤ pm)
    (v : Fin k → ℝ) :
    0 ≤ v ⬝ᵥ (hankelGen k pp pm r *ᵥ v) := by
  have hsq : ∀ a : ℝ, (∑ i : Fin k, v i * a ^ i.val) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (v i * a ^ i.val) * (v j * a ^ j.val) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
  have key : v ⬝ᵥ (hankelGen k pp pm r *ᵥ v) =
      pp * (∑ i : Fin k, v i * r ^ i.val) ^ 2 +
        pm * (∑ i : Fin k, v i * (-r) ^ i.val) ^ 2 := by
    calc v ⬝ᵥ (hankelGen k pp pm r *ᵥ v)
        = ∑ i : Fin k, ∑ j : Fin k,
            (pp * ((v i * r ^ i.val) * (v j * r ^ j.val)) +
              pm * ((v i * (-r) ^ i.val) * (v j * (-r) ^ j.val))) := by
          rw [dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [hankelGen, pow_add]
          ring
      _ = pp * (∑ i : Fin k, ∑ j : Fin k, (v i * r ^ i.val) * (v j * r ^ j.val)) +
            pm * (∑ i : Fin k, ∑ j : Fin k, (v i * (-r) ^ i.val) * (v j * (-r) ^ j.val)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = pp * (∑ i : Fin k, v i * r ^ i.val) ^ 2 +
            pm * (∑ i : Fin k, v i * (-r) ^ i.val) ^ 2 := by
          rw [← hsq r, ← hsq (-r)]
  rw [key]
  exact add_nonneg (mul_nonneg hpp (sq_nonneg _)) (mul_nonneg hpm (sq_nonneg _))


end Erdos159
