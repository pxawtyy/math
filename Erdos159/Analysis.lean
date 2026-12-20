import Mathlib

open Finset SimpleGraph

namespace Erdos159

section Analysis

/-- SOS polynomial certificate nonnegativity on the tail `-u ≤ x`. -/
theorem sos_poly_nonneg_on_tail {u x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hx : -u ≤ x) :
    0 ≤ x ^ 4 + (2 - u ^ 2 - 3 * u⁻¹ ^ 2) * x ^ 2 +
      (2 * (1 - u ^ 2) ^ 2 * u⁻¹ ^ 3) * x + (2 * u⁻¹ ^ 2 - 1) := by
  have hu0' : u ≠ 0 := ne_of_gt hu0
  have hfactor : x ^ 4 + (2 - u ^ 2 - 3 * u⁻¹ ^ 2) * x ^ 2 +
        (2 * (1 - u ^ 2) ^ 2 * u⁻¹ ^ 3) * x + (2 * u⁻¹ ^ 2 - 1) =
      (x + u) * (x + 2 * u⁻¹ - u) * (x - u⁻¹) ^ 2 := by
    field_simp
    ring
  rw [hfactor]
  have huu : u * u ≤ 1 := by
    have h := mul_le_mul hu1 hu1 hu0.le (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hle : u ≤ u⁻¹ := by
    calc u = (u * u) * u⁻¹ := by field_simp
    _ ≤ 1 * u⁻¹ := mul_le_mul_of_nonneg_right huu (inv_nonneg.mpr hu0.le)
    _ = u⁻¹ := one_mul _
  have h1 : 0 ≤ x + u := by linarith
  have h2 : 0 ≤ x + 2 * u⁻¹ - u := by linarith [hx, hle, inv_nonneg.mpr hu0.le]
  exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

end Analysis

end Erdos159
