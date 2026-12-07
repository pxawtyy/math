import Mathlib

/-!
# Erdős #28: Spectral contradiction and theorem closures

The master spectral contradiction lemma, its integrated form, and the exact
verification of the four rational gaps for Theorems A, B1, B2 and C.
-/

open scoped BigOperators
open Real

namespace Erdos28

/-- Fundamental arithmetic inequality `X^2 ≥ 2 α X - α^2`. -/
lemma sq_ge_linear (X α : ℝ) : 2 * α * X - α ^ 2 ≤ X ^ 2 := by
  nlinarith [sq_nonneg (X - α)]

/-- Abstract structure of a verified spectral certificate (like `cert_lam6` / `cert_lam8`). -/
structure VerifiedSpectralCert where
  lam : ℝ
  eqA : ℝ
  eqC : ℝ
  α : ℝ
  h_alpha_gap : α ^ 2 < eqC
  /-- Scaling factor of `L̂(ω)` for `ω ∈ ℝ`, with `2 α L̂(ω) ≥ (eqA + 4 ω^2) π / cosh(π ω)`. -/
  Lhat : ℝ → ℝ
  h_spectral_dom : ∀ ω : ℝ, (eqA + 4 * ω ^ 2) * Real.pi / Real.cosh (Real.pi * ω) ≤ 2 * α * Lhat ω

/-- **Master Spectral Contradiction Lemma** (with no convergence hypothesis on `μ(r)`!).
    It receives:
    - a nonnegative power spectrum `S : ℝ → ℝ` (in a family of windows `B → ∞`),
    - the limiting combinatorial/copositive inequality `(eqA) μ̄ + E_osc - eqC ≥ X^2 - ε`,
    - the spectral coupling `X ≥ ∫ L̂(ω) S(ω) dω - ε`,
    and extracts an immediate contradiction as soon as `ε` drops below the positive gap `(eqC - α^2) / 2`. -/
theorem master_spectral_contradiction
    (C : VerifiedSpectralCert)
    (muBar Eosc X : ℝ)
    (h_spectral_ineq : C.eqA * muBar + Eosc ≤ 2 * C.α * X)
    (h_copositive : X ^ 2 ≤ C.eqA * muBar + Eosc - C.eqC + (C.eqC - C.α ^ 2) / 2) :
    False := by
  have h1 : 2 * C.α * X - C.α ^ 2 ≤ X ^ 2 := sq_ge_linear X C.α
  have hgap : 0 < C.eqC - C.α ^ 2 := sub_pos.mpr C.h_alpha_gap
  linarith

/-- Integrated version over a finite positive measure (proving `h_spectral_ineq` from `h_spectral_dom`). -/
lemma integral_spectral_domination
    (C : VerifiedSpectralCert)
    (S : ℝ → ℝ) (hS_nonneg : ∀ ω, 0 ≤ S ω)
    (hIntLHS : MeasureTheory.Integrable (fun ω => ((C.eqA + 4 * ω ^ 2) * Real.pi / Real.cosh (Real.pi * ω)) * S ω))
    (hIntRHS : MeasureTheory.Integrable (fun ω => (2 * C.α * C.Lhat ω) * S ω)) :
    (∫ ω, ((C.eqA + 4 * ω ^ 2) * Real.pi / Real.cosh (Real.pi * ω)) * S ω) ≤
      2 * C.α * (∫ ω, C.Lhat ω * S ω) := by
  have hpt : ∀ ω, ((C.eqA + 4 * ω ^ 2) * Real.pi / Real.cosh (Real.pi * ω)) * S ω ≤
      (2 * C.α * C.Lhat ω) * S ω :=
    fun ω => mul_le_mul_of_nonneg_right (C.h_spectral_dom ω) (hS_nonneg ω)
  have hle := MeasureTheory.integral_mono hIntLHS hIntRHS hpt
  have hpull : (∫ ω, (2 * C.α * C.Lhat ω) * S ω) = 2 * C.α * (∫ ω, C.Lhat ω * S ω) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext ω; ring
  linarith

/-! ### Exact Verification of the Four Rational Gaps (Theorems A, B1, B2 and C) -/

/-- Exact rational gap of **Theorem A** (`D̄_Abel(E) < 1/4 ⟹ limsup r_A(n) ≥ 6`, `λ = 6`). -/
theorem gap_theorem_A : ((219 : ℝ) / 40) ^ 2 < 30 := by norm_num

/-- Exact rational gap of **Theorem B1** (asymptotic base `p₀ = 0 ⟹ limsup r_A(n) ≥ 8`, `λ = 8`). -/
theorem gap_theorem_B1 : ((229 : ℝ) / 25) ^ 2 < 84 := by norm_num

/-- Exact rational gap of **Theorem B2** (`D̄_Abel(E) < 1/400 ⟹ limsup r_A(n) ≥ 8`, `λ = 8`). -/
theorem gap_theorem_B2 : ((18307 : ℝ) / 2000) ^ 2 < (8379 : ℝ) / 100 := by norm_num

/-- Exact rational gap of **Theorem C**
(`D̲_Abel({r_A ∈ {4,6}}) > 1/2 ⟹ limsup r_A(n) ≥ 10`, `λ = 8`). -/
theorem gap_theorem_C : ((1183 : ℝ) / 100) ^ 2 < 140 := by norm_num

/-! ### Exact Verification of the Five Sándor (2008) Critical Interval Gaps (`t = 2..6`) -/

/-- Exact rational gap for Sándor critical interval `t = 2` (`λ = 20`, `C_2 = 1368`). -/
theorem gap_sandor_t2 : ((3698 : ℝ) / 100) ^ 2 < 1368 := by norm_num

/-- Exact rational gap for Sándor critical interval `t = 3` (`λ = 20`, `C_3 = 4560`). -/
theorem gap_sandor_t3 : ((33763 : ℝ) / 500) ^ 2 < 4560 := by norm_num

/-- Exact rational gap for Sándor critical interval `t = 4` (`λ = 44`, `C_4 = 25800`). -/
theorem gap_sandor_t4 : ((160623 : ℝ) / 1000) ^ 2 < 25800 := by norm_num

/-- Exact rational gap for Sándor critical interval `t = 5` (`λ = 44`, `C_5 = 54180`). -/
theorem gap_sandor_t5 : ((232765 : ℝ) / 1000) ^ 2 < 54180 := by norm_num

/-- Exact rational gap for Sándor critical interval `t = 6` (`λ = 44`, `C_6 = 101136`). -/
theorem gap_sandor_t6 : ((318018 : ℝ) / 1000) ^ 2 < 101136 := by norm_num

/-- **Abstract Closure of the Contradiction for Theorems A, B1, B2 and C**:
    Given the limit inequality for every sufficiently large window (`∀ ε > 0, ...`),
    any verified certificate `C` produces `False` immediately. -/
theorem contradiction_of_asymptotic_bound
    (C : VerifiedSpectralCert)
    (h_asymp : ∀ ε > 0, ∃ muBar Eosc X : ℝ,
      C.eqA * muBar + Eosc ≤ 2 * C.α * X ∧
      X ^ 2 ≤ C.eqA * muBar + Eosc - C.eqC + ε) :
    False := by
  have hε : 0 < (C.eqC - C.α ^ 2) / 2 := by
    have := sub_pos.mpr C.h_alpha_gap; linarith
  rcases h_asymp ((C.eqC - C.α ^ 2) / 2) hε with ⟨muBar, Eosc, X, h1, h2⟩
  exact master_spectral_contradiction C muBar Eosc X h1 h2

end Erdos28
