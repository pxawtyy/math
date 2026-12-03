import Mathlib

/-!
# Erdős #28: Finite-window reduction

Single sign change of the window integrand, the exact antiderivative of
`s² e^{-s}`, and the lower-tail exponential bound.
-/

open Real

namespace Erdos28

/-- Integrand of the quadratic form on the finite window:
    `h_{λ, u, v}(s) = 4 * ((λ + 1) - 4 s^2 (1 + u v)) * exp(-s(u + v))`. -/
noncomputable def windowIntegrand (lam u v s : ℝ) : ℝ :=
  4 * ((lam + 1) - 4 * s ^ 2 * (1 + u * v)) * Real.exp (-s * (u + v))

/-- **Single sign change (favourable upper tail)**:
    for `u, v ≥ 1` and `s ≥ √((λ + 1) / 8)`, `windowIntegrand lam u v s ≤ 0`.
    In particular `s ≥ 1` suffices for `λ = 6`, and `s ≥ 2` for `λ = 8`. -/
lemma windowIntegrand_nonpos {lam u v s : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : lam + 1 ≤ 8 * s ^ 2) :
    windowIntegrand lam u v s ≤ 0 := by
  unfold windowIntegrand
  have huv : 2 ≤ 1 + u * v := by nlinarith
  have hbr : (lam + 1) - 4 * s ^ 2 * (1 + u * v) ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

lemma windowIntegrand_nonpos_lam6 {u v s : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : 1 ≤ s) :
    windowIntegrand 6 u v s ≤ 0 :=
  windowIntegrand_nonpos hu hv (by nlinarith)

lemma windowIntegrand_nonpos_lam8 {u v s : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : 2 ≤ s) :
    windowIntegrand 8 u v s ≤ 0 :=
  windowIntegrand_nonpos hu hv (by nlinarith)

/-- Exact antiderivative of `s^2 e^{-s}` used to prove `|ℒ₂ - 2 ℒ₁| = O(1 / log B)`. -/
lemma hasDerivAt_s2_exp_neg (s : ℝ) :
    HasDerivAt (fun x => -(x ^ 2 + 2 * x + 2) * Real.exp (-x)) (s ^ 2 * Real.exp (-s)) s := by
  have h1 : HasDerivAt (fun x => -(x ^ 2 + 2 * x + 2)) (-(2 * s + 2)) s := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hb : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    have hc : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 s := hasDerivAt_const s 2
    convert (ha.add hb |>.add hc).neg using 1
    ring
  have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_id s).neg.exp
  convert h1.mul h2 using 1
  ring

/-- Exact closed formula for `∫_a^b s^2 e^{-s} ds - 2 (e^{-a} - e^{-b})`. -/
lemma integral_s2_exp_neg_sub_two (a b : ℝ) :
    (∫ s in a..b, s ^ 2 * Real.exp (-s)) - 2 * (Real.exp (-a) - Real.exp (-b)) =
      (a ^ 2 + 2 * a) * Real.exp (-a) - (b ^ 2 + 2 * b) * Real.exp (-b) := by
  have hcont : Continuous (fun s => s ^ 2 * Real.exp (-s)) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_s2_exp_neg x)
        (hcont.intervalIntegrable a b)]
  ring

/-- Bound on the lower tail `windowIntegrand lam u v s ≤ 4 (λ + 1) e^{-s(u+v)}`. -/
lemma windowIntegrand_le_exp {lam u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowIntegrand lam u v s ≤ 4 * (lam + 1) * Real.exp (-s * (u + v)) := by
  unfold windowIntegrand
  have hsub : 0 ≤ 4 * s ^ 2 * (1 + u * v) := by positivity
  have hexp : 0 ≤ Real.exp (-s * (u + v)) := (Real.exp_pos _).le
  nlinarith

end Erdos28
