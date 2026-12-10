import Mathlib

namespace Erdos28.ScaleDecoupling

/-- Pointwise Minkowski-Cauchy inequality: for `0 <= r1 <= r2` and `a b : ℕ`,
    `r1^a * r2^b + r1^b * r2^a <= r1^(a+b) + r2^(a+b)`. -/
theorem minkowski_cauchy_pointwise {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2) (a b : ℕ) :
    r1 ^ a * r2 ^ b + r1 ^ b * r2 ^ a ≤ r1 ^ (a + b) + r2 ^ (a + b) := by
  have ha : r1 ^ a ≤ r2 ^ a := pow_le_pow_left₀ hr1 h12 a
  have hb : r1 ^ b ≤ r2 ^ b := pow_le_pow_left₀ hr1 h12 b
  have hprod : 0 ≤ (r2 ^ a - r1 ^ a) * (r2 ^ b - r1 ^ b) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rw [pow_add, pow_add]
  nlinarith

/-- Symmetrized B2-collision term bound: for `0 <= r1 <= r2` and `a + b = n`, `c + d = n`,
    `(r1^a r2^b + r1^b r2^a)(r1^c r2^d + r1^d r2^c) / 4 <= ((r1^n + r2^n) / 2)^2`. -/
theorem minkowski_cauchy_symm_term {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2)
    {a b c d n : ℕ} (hab : a + b = n) (hcd : c + d = n) :
    (r1 ^ a * r2 ^ b + r1 ^ b * r2 ^ a) * (r1 ^ c * r2 ^ d + r1 ^ d * r2 ^ c) / 4 ≤
      ((r1 ^ n + r2 ^ n) / 2) ^ 2 := by
  have hr2 : 0 ≤ r2 := le_trans hr1 h12
  have h1 : r1 ^ a * r2 ^ b + r1 ^ b * r2 ^ a ≤ r1 ^ n + r2 ^ n := by
    rw [← hab]; exact minkowski_cauchy_pointwise hr1 h12 a b
  have h2 : r1 ^ c * r2 ^ d + r1 ^ d * r2 ^ c ≤ r1 ^ n + r2 ^ n := by
    rw [← hcd]; exact minkowski_cauchy_pointwise hr1 h12 c d
  have hnn1 : 0 ≤ r1 ^ a * r2 ^ b + r1 ^ b * r2 ^ a := by positivity
  have hnn2 : 0 ≤ r1 ^ c * r2 ^ d + r1 ^ d * r2 ^ c := by positivity
  have hmul : (r1 ^ a * r2 ^ b + r1 ^ b * r2 ^ a) * (r1 ^ c * r2 ^ d + r1 ^ d * r2 ^ c) ≤
      (r1 ^ n + r2 ^ n) * (r1 ^ n + r2 ^ n) :=
    mul_le_mul h1 h2 hnn2 (by positivity)
  nlinarith

/-- Linearized Minkowski-Cauchy bound with parameter `θ > 0`:
    `(1/4) * (√(x / κ) + √(κ * y))^2 <= ((1 + θ) / (4 * κ)) * x + ((1 + θ⁻¹) / 4) * κ * y`. -/
theorem minkowski_cauchy_theta {x y κ θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hκ : 0 < κ) (hθ : 0 < θ) :
    (Real.sqrt (x / κ) + Real.sqrt (κ * y)) ^ 2 / 4 ≤
      (1 + θ) / (4 * κ) * x + (1 + θ⁻¹) / 4 * κ * y := by
  have hsq1 : Real.sqrt (x / κ) ^ 2 = x / κ := Real.sq_sqrt (div_nonneg hx (le_of_lt hκ))
  have hsq2 : Real.sqrt (κ * y) ^ 2 = κ * y := Real.sq_sqrt (mul_nonneg (le_of_lt hκ) hy)
  have ham : 0 ≤ (Real.sqrt θ * Real.sqrt (x / κ) - Real.sqrt θ⁻¹ * Real.sqrt (κ * y)) ^ 2 :=
    sq_nonneg _
  have hθ_sq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt (le_of_lt hθ)
  have hθi_sq : Real.sqrt θ⁻¹ ^ 2 = θ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hθ))
  have hprod : Real.sqrt θ * Real.sqrt θ⁻¹ = 1 := by
    rw [← Real.sqrt_mul (le_of_lt hθ), mul_inv_cancel₀ (ne_of_gt hθ), Real.sqrt_one]
  have hcross : 2 * (Real.sqrt (x / κ) * Real.sqrt (κ * y)) ≤
      θ * (x / κ) + θ⁻¹ * (κ * y) := by
    have hcalc : (Real.sqrt θ * Real.sqrt (x / κ) - Real.sqrt θ⁻¹ * Real.sqrt (κ * y)) ^ 2 =
        Real.sqrt θ ^ 2 * Real.sqrt (x / κ) ^ 2 + Real.sqrt θ⁻¹ ^ 2 * Real.sqrt (κ * y) ^ 2 -
          2 * (Real.sqrt θ * Real.sqrt θ⁻¹) * (Real.sqrt (x / κ) * Real.sqrt (κ * y)) := by ring
    rw [hcalc, hθ_sq, hθi_sq, hsq1, hsq2, hprod] at ham
    linarith
  have hexp : (Real.sqrt (x / κ) + Real.sqrt (κ * y)) ^ 2 =
      Real.sqrt (x / κ) ^ 2 + Real.sqrt (κ * y) ^ 2 + 2 * (Real.sqrt (x / κ) * Real.sqrt (κ * y)) := by
    ring
  rw [hexp, hsq1, hsq2]
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have h4 : (1 + θ) / (4 * κ) * x + (1 + θ⁻¹) / 4 * κ * y =
      (x / κ + κ * y + θ * (x / κ) + θ⁻¹ * (κ * y)) / 4 := by
    field_simp
    ring
  rw [h4]
  linarith

/-- Unbounded-region tail bound for the h = 3 Scale-Decoupling ramp:
    for `x, y >= 8/5`, `(x - y)^2 <= (63/25) * (x*(x - 2)^2 + y*(y - 2)^2)`. -/
theorem ramp_tail_bound {x y : ℝ} (hx : (8 : ℝ) / 5 ≤ x) (hy : (8 : ℝ) / 5 ≤ y) :
    (x - y) ^ 2 ≤ (63 : ℝ) / 25 * (x * (x - 2) ^ 2 + y * (y - 2) ^ 2) := by
  have hx2 : (8 : ℝ) / 5 * (x - 2) ^ 2 ≤ x * (x - 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hy2 : (8 : ℝ) / 5 * (y - 2) ^ 2 ≤ y * (y - 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hsq : (x - y) ^ 2 ≤ 2 * ((x - 2) ^ 2 + (y - 2) ^ 2) := by
    nlinarith [sq_nonneg ((x - 2) + (y - 2))]
  nlinarith

end Erdos28.ScaleDecoupling
