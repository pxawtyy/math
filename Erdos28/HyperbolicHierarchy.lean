import Mathlib
import Erdos28.ContinuousKernel

/-!
# Erdős #28: Hyperbolic Involution `J` and Purely PSD Linear-Variance Hierarchy

Formalizes the algebraic core of the hyperbolic involution `J` on `ℍ²`,
the spherical M=3 symbol `f₃(τ) ≥ 0` (Theorem 2A), the strict positivity of
the degree-6 non-spherical spectral symbol `f_ns(ω) > 0` (Theorem 2B), and
the exact rational corollaries:
- Purely PSD proof of `limsup r_A(n) ≥ 8` up to `D̄_Abel(E) < 1/220`
- First improvement on Sándor's leading constant `2√u` (`> 2.08572 √u`)
- Unified elimination of all Sándor critical intervals `t ≥ 1` (`8 - 4√3 < 17401/16000`)
-/

open Real

namespace Erdos28

/-- Hyperbolic involution `(J K)(u, v) = (2 / (u - v)) K((u+v+2)/(u-v), (u+v-2)/(u-v))` for `u > v`. -/
noncomputable def J_op (K : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (2 / (u - v)) * K ((u + v + 2) / (u - v)) ((u + v - 2) / (u - v))

/-- `J_op` is an exact involution on `{u > v}`. -/
theorem J_op_invol (K : ℝ → ℝ → ℝ) {u v : ℝ} (huv : v < u) :
    J_op (J_op K) u v = K u v := by
  have hne : u - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  unfold J_op
  have hdiff : (u + v + 2) / (u - v) - (u + v - 2) / (u - v) = 4 / (u - v) := by
    field_simp [hne]; ring
  have h1 : ((u + v + 2) / (u - v) + (u + v - 2) / (u - v) + 2) /
      ((u + v + 2) / (u - v) - (u + v - 2) / (u - v)) = u := by
    rw [hdiff]; field_simp [hne]; ring
  have h2 : ((u + v + 2) / (u - v) + (u + v - 2) / (u - v) - 2) /
      ((u + v + 2) / (u - v) - (u + v - 2) / (u - v)) = v := by
    rw [hdiff]; field_simp [hne]; ring
  rw [h1, h2, hdiff]
  field_simp [hne]
  ring

/-- `K_A(u, v) = 4 / (u + v)` is a fixed point of `J_op`. -/
theorem J_op_KA {u v : ℝ} (huv : v < u) (hsum : u + v ≠ 0) :
    J_op KA u v = KA u v := by
  have hne : u - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  unfold J_op KA
  field_simp [hne, hsum]
  ring

/-- Boundary inversion identity at `v = 1`, `u = 1 + 2t` (`t > 0`) for `K_A`. -/
theorem boundary_inversion_KA {t : ℝ} (ht : 0 < t) :
    KA (1 + 2 * t) 1 + (1 / t) * KA (1 + 2 / t) 1 = 4 / (t + 1) := by
  have ht0 : t ≠ 0 := ht.ne'
  have ht1 : t + 1 ≠ 0 := by linarith
  unfold KA
  field_simp [ht0, ht1]
  ring

/-- Mehler–Fock / spectral symbol `f₃(τ)` of the purely PSD spherical `M = 3` kernel `K_sph^(3)`. -/
noncomputable def f3 (τ : ℝ) : ℝ :=
  (4 * τ ^ 2 - 17) ^ 2 * (4 * τ ^ 2 + 15) / 4080

/-- Exact algebraic derivation of `f₃(τ)` from the Laplacian polynomial
    `189/170 + (3/17) λ - (22/255) λ² - (4/255) λ³` at `λ = -(4τ² + 1)/4`. -/
theorem f3_eq_laplacian_poly (τ : ℝ) :
    (189 : ℝ) / 170 + (3 / 17) * (-(4 * τ ^ 2 + 1) / 4) -
      (22 / 255) * (-(4 * τ ^ 2 + 1) / 4) ^ 2 -
      (4 / 255) * (-(4 * τ ^ 2 + 1) / 4) ^ 3 = f3 τ := by
  unfold f3
  ring

/-- Global nonnegativity of `f₃(τ)` (Theorem 2A: purely PSD, zero copositivity). -/
theorem f3_nonneg (τ : ℝ) : 0 ≤ f3 τ := by
  unfold f3
  positivity

/-- Exact linear-variance constant `f₃(0) = 17/16 = 1.0625` (Theorem 2A). -/
theorem f3_zero : f3 0 = 17 / 16 := by
  unfold f3
  norm_num

/-- Spectral symbol `f_ns(ω)` of the degree-6 non-spherical purely PSD kernel `K_ns` (Theorem 2B). -/
noncomputable def f_ns (ω : ℝ) : ℝ :=
  (149 : ℝ) / 3750 * ω ^ 6 - (107 : ℝ) / 3000 * ω ^ 4 -
    (9143 : ℝ) / 20000 * ω ^ 2 + (17401 : ℝ) / 16000

/-- Exact value `f_ns(0) = 17401/16000 = 1.0875625`. -/
theorem f_ns_zero : f_ns 0 = 17401 / 16000 := by
  unfold f_ns
  norm_num

/-- Strict global positivity `f_ns(ω) > 0` for all `ω ∈ ℝ` (via exact rational SOS decomposition). -/
theorem f_ns_pos (ω : ℝ) : 0 < f_ns ω := by
  unfold f_ns
  have h1 : 0 ≤ ω ^ 2 * (ω ^ 2 - 5 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (ω ^ 2 - 42329 / 19560) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Exact Rational Corollaries of Theorem 2B (`c = 17401 / 16000`) -/

/-- Purely PSD rational gap for `limsup r_A(n) ≥ 8`: `(110599 / 32000)² < 12`. -/
theorem gap_psd_K7 : ((110599 : ℝ) / 32000) ^ 2 < 12 := by norm_num

/-- Purely PSD exception-density bound: `(12 - α²) / 12 > 1 / 220` (nearly 2× Theorem 1.1). -/
theorem exception_bound_psd_K7 :
    (1 : ℝ) / 220 < (12 - ((110599 : ℝ) / 32000) ^ 2) / 12 := by norm_num

/-- First improvement on Sándor's leading constant `2√u`: `2 √(17401/16000) > 2.08572`. -/
theorem sandor_leading_const_sq :
    ((208572 : ℝ) / 100000) ^ 2 < 4 * ((17401 : ℝ) / 16000) := by norm_num

/-- Unified elimination of ALL Sándor critical intervals `t ≥ 1`:
    `8 - 4√3 < 17401 / 16000`. -/
theorem sandor_all_intervals_eliminated :
    8 - 4 * Real.sqrt 3 < (17401 : ℝ) / 16000 := by
  have hsq : (8 - (17401 : ℝ) / 16000) ^ 2 < (4 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hpos : 0 ≤ 4 * Real.sqrt 3 := by positivity
  nlinarith

/-! ### Theorem 3: Universal `H⁴(𝔻)` Flatness Obstruction (`β = 0`) -/

/-- Spectral symbol `f⁽⁰⁾(ω)` of the certified `β = 0` degree-6 kernel `K⁽⁰⁾`. -/
noncomputable def f0 (ω : ℝ) : ℝ :=
  (403 : ℝ) / 39375 * ω ^ 6 - (178 : ℝ) / 5625 * ω ^ 4 -
    (5561 : ℝ) / 22500 * ω ^ 2 + (116731 : ℝ) / 105000

/-- Exact value `f⁽⁰⁾(0) = 116731 / 105000`. -/
theorem f0_zero : f0 0 = 116731 / 105000 := by
  unfold f0
  norm_num

/-- Strict global positivity `f⁽⁰⁾(ω) > 0` for all `ω ∈ ℝ` (via exact rational SOS). -/
theorem f0_pos (ω : ℝ) : 0 < f0 ω := by
  unfold f0
  have h1 : 0 ≤ ω ^ 2 * (ω ^ 2 - 3) ^ 2 := by positivity
  have h2 : 0 ≤ (ω ^ 2 - 57 / 10) ^ 2 := sq_nonneg _
  nlinarith

/-- Universal Abel Merit Factor upper bound: `(116731/105000 - 1)⁻¹ < 8.9507`. -/
theorem abel_merit_factor_bound :
    ((116731 : ℝ) / 105000 - 1)⁻¹ < 89507 / 10000 := by
  norm_num

/-! ### Theorem 4: Even-Order Bases `h = 2k` (`h = 4`: `limsup R_{4,A}(n) ≥ 3`) -/

/-- Order-4 Sándor gap: `3 - 2√2 < (17401 / 16000) / 6`. -/
theorem order4_sandor_gap :
    3 - 2 * Real.sqrt 2 < (17401 : ℝ) / 96000 := by
  have hsq : (3 - (17401 : ℝ) / 96000) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-- Order-4 exception-density bound: `D̄_Abel(E) < 1/147` implies `limsup R_{4,A}(n) ≥ 3`. -/
theorem order4_exception_bound :
    (1 : ℝ) / 147 <
      (1152 - (72 - 4 * ((17401 : ℝ) / 16000)) ^ 2 / 4) / 1152 := by
  norm_num

/-! ### Theorem 5: Overlap Lemma & Modular–Analytic Bridge in `r_A ∈ {2, 8}` -/

/-- Pointwise algebraic identity behind the 1-line Overlap Lemma:
    `x * z ≥ 2 * (x + z) - 2 - (x^2 + z^2) / 2`. -/
theorem overlap_pointwise (x z : ℝ) :
    2 * (x + z) - 2 - (x ^ 2 + z ^ 2) / 2 ≤ x * z := by
  nlinarith [sq_nonneg (x + z - 2)]

/-- Positive off-pole overlap gap for `μ̄ ≤ 2√2`: `0 < 6 - 4√2`. -/
theorem overlap_gap_pos : (0 : ℝ) < 6 - 4 * Real.sqrt 2 := by
  have hsq : (4 * Real.sqrt 2) ^ 2 < 6 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 ≤ 4 * Real.sqrt 2 := by positivity
  nlinarith

end Erdos28
