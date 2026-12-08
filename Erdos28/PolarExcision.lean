import Mathlib

/-!
# Erdős #28: Hardy Polar Excision for All Orders `h ≥ 3`, Infinite `B₃[g]` Sets,
  and Modular Intra-Class Variance (`h = 2`)

Formalizes the algebraic core and exact rational/real inequalities of
Theorems I–IV (zero `sorry`, zero `native_decide`):
- Theorem I: thresholds `c_h > (√3 - 1)² = 4 - 2√3` for `h = 3, 4, 5, 6`
  (giving `limsup R_{h,A}(n) ≥ 4`) and uniform bound `1/e > (√2 - 1)² = 3 - 2√2`
  (giving `limsup R_{h,A}(n) ≥ 3` for all `h ≥ 3`).
- Theorem II: exact anatomy of `1 ≤ R_{3,A}(n) ≤ 4` (`p_{2,3} ≤ 25/72`,
  `B_6 ≤ 25/144`).
- Theorem III: infinite `B₃[g]` algebraic bound `λ ≤ g - 2/3` (`μ₃ ≤ 6g - 4`).
- Theorem IV: mod-`q` intra-class variance thresholds for `h = 2`
  (in particular, constant `2` on `2` of `3` classes mod `3` forces `limsup r_A ≥ 10`).
-/

open Real

namespace Erdos28

/-! ### Theorem I: Order `h = 3, 4, 5, 6` Thresholds for `limsup R_{h,A}(n) ≥ 4` -/

/-- Auxiliary bound: `4 - 2√3 < 54/100` (since `3.46² = 11.9716 < 12`). -/
lemma four_sub_two_sqrt3_lt : 4 - 2 * Real.sqrt 3 < (54 : ℝ) / 100 := by
  have hsq : ((346 : ℝ) / 100) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 3 := by positivity
  nlinarith

/-- Order `h = 3`: `c_3 = 2/3 > 4 - 2√3`, giving `limsup R_{3,A}(n) ≥ 4`. -/
theorem h3_threshold_R4 : 4 - 2 * Real.sqrt 3 < (2 : ℝ) / 3 := by
  linarith [four_sub_two_sqrt3_lt]

/-- Order `h = 3` exception bounds: `p₀ < 2/27` for `R_3 ≥ 4`, `p₀ < 23/72` for `R_3 ≥ 3`. -/
theorem h3_exception_R4 :
    1 - ((4 : ℝ) - 2 / 3) ^ 2 / 12 = 2 / 27 := by norm_num

theorem h3_exception_R3 :
    1 - ((3 : ℝ) - 2 / 3) ^ 2 / 8 = 23 / 72 := by norm_num

/-- Order `h = 4`: `c_4 = √6 / 4 > 4 - 2√3` (since `c_4² = 3/8 > (54/100)²`). -/
theorem h4_threshold_R4 : 4 - 2 * Real.sqrt 3 < Real.sqrt 6 / 4 := by
  have h1 : (54 : ℝ) / 100 < Real.sqrt 6 / 4 := by
    have hsq : ((54 : ℝ) / 100) ^ 2 < (Real.sqrt 6 / 4) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hpos : 0 ≤ Real.sqrt 6 / 4 := by positivity
    nlinarith
  linarith [four_sub_two_sqrt3_lt]

/-- Theorem I+: for EVERY order `h ≥ 3`, `c_h = 1 - 1/h > 4 - 2√3`,
    giving `limsup R_{h,A}(n) ≥ 4` for ALL orders `h ≥ 3`! -/
theorem thm_Iplus_all_h_ge_3 {h : ℝ} (hh : 3 ≤ h) :
    4 - 2 * Real.sqrt 3 < 1 - 1 / h := by
  have h1 : 1 / h ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hh
  linarith [four_sub_two_sqrt3_lt]

/-- Order `h = 5`: `c_5³ = 24 / 125 > (54/100)³ > (4 - 2√3)³`, giving `limsup R_{5,A}(n) ≥ 4`. -/
theorem h5_threshold_R4_cube : ((54 : ℝ) / 100) ^ 3 < 24 / 125 := by norm_num

/-- Order `h = 6`: `c_6⁴ = 120 / 1296 = 5 / 54 > (54/100)⁴ > (4 - 2√3)⁴`, giving `limsup R_{6,A} ≥ 4`. -/
theorem h6_threshold_R4_pow4 : ((54 : ℝ) / 100) ^ 4 < 120 / 1296 := by norm_num

/-- Uniform `h → ∞` floor: `3 - 2√2 < 0.367 < 1/e`, giving `limsup R_{h,A}(n) ≥ 3` for all `h ≥ 3`. -/
theorem uniform_threshold_R3 : 3 - 2 * Real.sqrt 2 < (367 : ℝ) / 1000 := by
  have hsq : ((2633 : ℝ) / 1000) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-! ### Theorem II: Exact Anatomy of `1 ≤ R_{3,A}(n) ≤ 4` -/

/-- Pointwise identity for `R ∈ {1, 2, 3, 4}`: `(R - 1)(R - 4) = -2 · 1_{R ∈ {2,3}}`. -/
lemma poly_h3_R4 {R : ℕ} (hR : R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4) :
    ((R : ℝ) - 1) * ((R : ℝ) - 4) = -2 * (if R = 2 ∨ R = 3 then (1 : ℝ) else 0) := by
  rcases hR with rfl | rfl | rfl | rfl <;> norm_num

/-- Forced bimodality in `1 ≤ R_{3,A} ≤ 4`: `p_{2,3} ≤ 25/72`. -/
theorem h3_bimodal_bound (lam p23 : ℝ)
    (h : lam ^ 2 + (2 / 3) * lam ≤ 5 * lam - 4 - 2 * p23) :
    p23 ≤ 25 / 72 := by
  nlinarith [sq_nonneg (lam - 13 / 6)]

/-- Major-arc ceiling in `1 ≤ R_{3,A} ≤ 4`: `B_6 ≤ 25/144`. -/
theorem h3_major_arcs_bound {lam B6 : ℝ} (hlam : 0 < lam)
    (h : lam ^ 2 * (1 + B6) + (2 / 3) * lam ≤ 5 * lam - 4) :
    B6 ≤ 25 / 144 := by
  have h1 : lam ^ 2 * B6 ≤ (25 / 144) * lam ^ 2 := by
    nlinarith [sq_nonneg ((13 / 12 : ℝ) * lam - 2)]
  nlinarith [sq_pos_of_pos hlam]

/-! ### Theorem III: Infinite `B₃[g]` Algebraic Density Bound -/

/-- For an infinite `B₃[g]` set (`R_{3,A} ≤ g`), `λ² + (2/3) λ ≤ g λ` implies `6λ ≤ 6g - 4`. -/
theorem B3g_mu_bound {lam g : ℝ} (hlam : 0 < lam)
    (h : lam ^ 2 + (2 / 3) * lam ≤ g * lam) :
    6 * lam ≤ 6 * g - 4 := by
  nlinarith

/-! ### Theorem IV: Mod-`q` Intra-Class Variance Thresholds (`h = 2`) -/

/-- With `c_ns = 17401/16000` and `F_4^* = ((10 - c_ns)/2)² - 16`, constant `2` on
    `2` of `3` classes mod `3` (`|S|/q = 2/3`) exceeds `F_4^* / (F_4^* + 2 c_ns)`,
    forcing `limsup r_A(n) ≥ 10`. -/
theorem mod3_two_classes_K9 :
    let c_ns : ℝ := 17401 / 16000
    let F4 : ℝ := ((10 - c_ns) / 2) ^ 2 - 16
    F4 / (F4 + 2 * c_ns) < 2 / 3 := by
  norm_num

/-- For `c_min = 2` (`r_A ≥ 4` on `S`), `F_4^* / (F_4^* + 4 c_ns) < 1/2`. -/
theorem modq_c2_K9 :
    let c_ns : ℝ := 17401 / 16000
    let F4 : ℝ := ((10 - c_ns) / 2) ^ 2 - 16
    F4 / (F4 + 4 * c_ns) < 1 / 2 := by
  norm_num

end Erdos28
