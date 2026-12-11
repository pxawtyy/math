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


section S4DiffAndQ2Plus

/-- Pointwise quadratic certificate for Theorem S4-Diff on `{1, 2, 3, 4} ⊂ ℤ`.
    Equality holds precisely on `(1,1), (1,4), (4,1), (3,4), (4,3), (4,4)`. -/
theorem s4_diff_pointwise_int (x y : ℤ)
    (hx : 1 ≤ x ∧ x ≤ 4) (hy : 1 ≤ y ∧ y ≤ 4) :
    3 * (x ^ 2 + y ^ 2) + x * y - 16 * (x + y) + 25 ≤
      if x = 4 ∧ y = 4 then (9 : ℤ) else 0 := by
  have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hy' : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hx' with rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl <;> norm_num

/-- Real-valued pointwise quadratic certificate for Theorem S4-Diff on `{1, 2, 3, 4} ⊂ ℝ`. -/
theorem s4_diff_pointwise_real (x y : ℝ)
    (hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4)
    (hy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) :
    3 * (x ^ 2 + y ^ 2) + x * y - 16 * (x + y) + 25 ≤
      if x = 4 ∧ y = 4 then (9 : ℝ) else 0 := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;> norm_num

/-- Expectation-level lower bound of Theorem S4-Diff (both quadratic in `lam`
    and global completed-square lower bound independent of `lam`). -/
theorem s4_diff_density_lower_bound (lam M2 P D44 c_h : ℝ)
    (hcert : 5 * M2 + (M2 + P) - 32 * lam + 25 ≤ 9 * D44)
    (hlag : c_h * lam + lam ^ 2 ≤ M2)
    (hshift : c_h * lam + 2 * lam ^ 2 ≤ M2 + P) :
    (7 * lam ^ 2 - (32 - 6 * c_h) * lam + 25) / 9 ≤ D44 ∧
    (175 - (16 - 3 * c_h) ^ 2) / 63 ≤ D44 := by
  have h1 : 7 * lam ^ 2 - (32 - 6 * c_h) * lam + 25 ≤ 9 * D44 := by linarith
  have hsq : 0 ≤ (7 * lam - (16 - 3 * c_h)) ^ 2 := sq_nonneg _
  have h2 : 175 - (16 - 3 * c_h) ^ 2 ≤ 63 * D44 := by nlinarith
  constructor <;> linarith

/-- Uniform positivity for all `h ≥ 6` (`c_h ∈ [19/20, 1]`): `D(S_4 ∩ (S_4 + d)) ≥ 277/8400 > 0`. -/
theorem s4_diff_ge_277_8400 (c_h : ℝ)
    (hc1 : (19 : ℝ) / 20 ≤ c_h) (hc2 : c_h ≤ 1) :
    (277 : ℝ) / 8400 ≤ (175 - (16 - 3 * c_h) ^ 2) / 63 := by
  have h1 : 16 - 3 * c_h ≤ 263 / 20 := by linarith
  have h2 : 0 ≤ (16 - 3 * c_h) + 263 / 20 := by linarith
  have hsq : (16 - 3 * c_h) ^ 2 ≤ (263 / 20 : ℝ) ^ 2 := by nlinarith
  linarith

/-- Exact rational density lower bounds for `h = 6, 7, 8` in Theorem S4-Diff. -/
theorem s4_diff_h6 :
    (175 - (16 - 3 * ((19 : ℝ) / 20)) ^ 2) / 63 = 277 / 8400 := by norm_num

theorem s4_diff_h7 :
    (175 - (16 - 3 * ((34 : ℝ) / 35)) ^ 2) / 63 = 1537 / 25725 := by norm_num

theorem s4_diff_h8 :
    (175 - (16 - 3 * ((69 : ℝ) / 70)) ^ 2) / 63 = 2659 / 34300 := by norm_num

/-- Infeasibility of the face `p_1 = 0` in Sharp Theorem Q2+ for all `c_h ∈ [19/20, 1]`. -/
theorem q2plus_p1_infeasible (lam c_h : ℝ)
    (hc1 : (19 : ℝ) / 20 ≤ c_h) (hc2 : c_h ≤ 1) :
    (lam - 2) * (4 - lam) < c_h * lam := by
  have hsq : 0 ≤ (2 * lam - (6 - c_h)) ^ 2 := sq_nonneg _
  have h1 : 6 - c_h ≤ 101 / 20 := by linarith
  have h2 : 0 ≤ (6 - c_h) + 101 / 20 := by linarith
  have hdisc : (6 - c_h) ^ 2 ≤ (101 / 20 : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Objective `F(lam, s, c) = -kappa_4|_{p_3 = 0}(lam, s) - 2(s - c*lam)^2` on the face `p_3 = 0`. -/
def F_face (lam s c : ℝ) : ℝ :=
  -2 * c ^ 2 * lam ^ 2 + 4 * c * lam * s - 3 * lam ^ 4 + 28 * lam ^ 3 -
    6 * lam ^ 2 * s - 91 * lam ^ 2 + 28 * lam * s + 122 * lam + s ^ 2 - 35 * s - 56

/-- Exact monotonicity in `s` on `[c_h * lam, ∞)` for `lam ∈ [3/2, 5/2]` and `c_h ≥ 19/20`,
    proving that the atomic-excision penalty `2(s - c_h * lam)^2` vanishes at the minimum. -/
theorem q2plus_s_monotone (lam s c_h : ℝ)
    (hc : (19 : ℝ) / 20 ≤ c_h)
    (hl1 : (3 : ℝ) / 2 ≤ lam) (hl2 : lam ≤ 5 / 2)
    (hs : c_h * lam ≤ s) :
    F_face lam (c_h * lam) c_h ≤ F_face lam s c_h := by
  have hid :
      F_face lam s c_h - F_face lam (c_h * lam) c_h =
        (s - c_h * lam) ^ 2 +
          (s - c_h * lam) *
            (6 * (lam - 3 / 2) * (5 / 2 - lam) + (4 + 6 * c_h) * lam - 25 / 2) := by
    unfold F_face; ring
  have hconc : 0 ≤ (lam - 3 / 2) * (5 / 2 - lam) := by nlinarith
  have hlin : 0 ≤ (4 + 6 * c_h) * lam - 25 / 2 := by nlinarith
  have hsq : 0 ≤ (s - c_h * lam) ^ 2 := sq_nonneg _
  nlinarith

/-- Exact closed-form formula `-kappa_4 = 3 s (2 s - 3)` at the extremal two-point boundary
    `p_2 = p_3 = 0`, where `s = (lam - 1)(4 - lam)`. -/
theorem q2plus_endpoint_closed_form (lam c_h : ℝ) :
    F_face lam ((lam - 1) * (4 - lam)) c_h +
      2 * ((lam - 1) * (4 - lam) - c_h * lam) ^ 2 =
    3 * ((lam - 1) * (4 - lam)) * (2 * ((lam - 1) * (4 - lam)) - 3) := by
  unfold F_face; ring

end S4DiffAndQ2Plus
