import Mathlib

/-!
# Quartic Phase Transition, 1-Tiling Weighted Identity, and Sunflower Bounds

This module formalizes the exact algebraic cores of Theorems Q1, T1, and S1
from Papers #11 and #12:
- `tiling_weighted_identity` and `tiling_weighted_upper` (Theorem T1)
- `quartic_factorial_ceiling_27_32` and `quartic_platykurtic_sign` (Theorem Q1)
- `sunflower_petal_budget` and `sunflower_contradiction_counts` (Theorem S1)
-/

namespace Erdos28.QuarticPhase

/-- Exact 1-line weighted algebraic identity for Theorem T1 (`c = 1` asymptotic 1-tilings). -/
theorem tiling_weighted_identity (r0 r1 w1 : ℝ) :
    r0 ^ 2 + w1 * r1 ^ 2 =
      10 * r0 + (8 * w1 + 2) * r1 - (w1 + 1) * r0 * r1 - 16 -
        (r0 + r1 - 2) * (8 - r0 - r1) - (w1 - 1) * r1 * (8 - r0 - r1) := by
  ring

/-- Weighted quadratic upper bound for `2 <= r0 + r1 <= 8`, `r1 >= 0`, `w1 >= 1` (Theorem T1). -/
theorem tiling_weighted_upper {r0 r1 w1 : ℝ}
    (hr1 : 0 ≤ r1) (hlo : 2 ≤ r0 + r1) (hhi : r0 + r1 ≤ 8) (hw1 : 1 ≤ w1) :
    r0 ^ 2 + w1 * r1 ^ 2 ≤ 10 * r0 + (8 * w1 + 2) * r1 - (w1 + 1) * r0 * r1 - 16 := by
  have h1 : 0 ≤ (r0 + r1 - 2) * (8 - r0 - r1) := by nlinarith
  have h2 : 0 ≤ (w1 - 1) * r1 * (8 - r0 - r1) := by
    have h3 : 0 ≤ (w1 - 1) * r1 := mul_nonneg (by linarith) hr1
    exact mul_nonneg h3 (by linarith)
  linarith [tiling_weighted_identity r0 r1 w1]

/-- Universal 4th factorial-moment ceiling `8*(lam - 1)/lam^4 <= 27/32` for `lam > 0`
    (Theorem Q1), proved via the exact factorization
    `27*lam^4 - 256*(lam - 1) = (3*lam - 4)^2 * (3*lam^2 + 8*lam + 16)`. -/
theorem quartic_factorial_ceiling_27_32 {lam : ℝ} (hlam : 0 < lam) :
    8 * (lam - 1) / lam ^ 4 ≤ 27 / 32 := by
  have hpos : 0 < lam ^ 4 := pow_pos hlam 4
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 32)]
  have hfac :
      27 * lam ^ 4 - 32 * (8 * (lam - 1)) =
        (3 * lam - 4) ^ 2 * (3 * lam ^ 2 + 8 * lam + 16) := by ring
  have hsq : 0 ≤ (3 * lam - 4) ^ 2 := sq_nonneg _
  have hquad : 0 ≤ 3 * lam ^ 2 + 8 * lam + 16 := by nlinarith
  nlinarith [mul_nonneg hsq hquad]

/-- Platykurtic sign of `kappa_{4,0}(lam0) = -3*(lam0 - 4)*(lam0 - 1)*(2*lam0^2 - 10*lam0 + 11)`:
    whenever `1 < lam0 < 4` and `2*lam0^2 - 10*lam0 + 11 < 0`, we have `kappa_{4,0}(lam0) < 0`. -/
theorem quartic_platykurtic_sign {lam0 : ℝ}
    (h1 : 1 < lam0) (h4 : lam0 < 4) (hq : 2 * lam0 ^ 2 - 10 * lam0 + 11 < 0) :
    -3 * (lam0 - 4) * (lam0 - 1) * (2 * lam0 ^ 2 - 10 * lam0 + 11) < 0 := by
  have hp : 0 < -3 * (lam0 - 4) * (lam0 - 1) := by nlinarith
  exact mul_neg_of_pos_of_neg hp hq

/-- Sunflower petal size budget in Theorem S1: if `r <= (h + 2) / 4`, then `2*(2*r - 1) <= h`. -/
theorem sunflower_petal_budget {h r : ℕ} (hr : 1 ≤ r) (hbound : 4 * r ≤ h + 2) :
    2 * (2 * r - 1) ≤ h := by
  omega

/-- Exact combinatorial contradiction counts in Theorem S1: `Nat.choose 4 2 = 6 > 4` and `2^3 = 8 > 4`. -/
theorem sunflower_contradiction_counts : 4 < Nat.choose 4 2 ∧ 4 < 2 ^ 3 := by
  decide

end Erdos28.QuarticPhase
