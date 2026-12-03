import Mathlib

/-!
# Erdős #28: Continuous kernels and tail lemmas

Defines the kernels `K_A`, `K_B`, `M_λ` and their rescaled version `M̃_λ`, proves
the two tail lemmas for every `λ ≥ 3` (purely algebraically), the algebraic PSD
Gram representation, and the 2D-to-1D bilinear interpolation error reduction.
-/

open scoped BigOperators
open Finset Real

namespace Erdos28

/-- Exact kernels `K_A`, `K_B` and `M_λ` on `[1, ∞)^2`. -/
noncomputable def KA (u v : ℝ) : ℝ := 4 / (u + v)

noncomputable def KB (u v : ℝ) : ℝ :=
  4 * (8 + 8 * u * v - (u + v) ^ 2) / (u + v) ^ 3

noncomputable def Mlam (lam u v : ℝ) : ℝ := lam * KA u v - KB u v

/-- Variable `r(z, w) = 2 √(cosh z cosh w) / (cosh z + cosh w) ∈ (0, 1]`. -/
noncomputable def rKer (z w : ℝ) : ℝ :=
  2 * Real.sqrt (Real.cosh z * Real.cosh w) / (Real.cosh z + Real.cosh w)

/-- Rescaled kernel `M̃_λ(z, w) = √(cosh z cosh w) M_λ(cosh z, cosh w)`. -/
noncomputable def Mtilde (lam z w : ℝ) : ℝ :=
  2 * (lam + 1) * rKer z w -
    4 * (1 + 1 / (Real.cosh z * Real.cosh w)) * (rKer z w) ^ 3

/-- Exact identity `√(cosh z cosh w) * M_λ(cosh z, cosh w) = M̃_λ(z, w)`. -/
lemma Mtilde_eq_sqrt_mul_Mlam (lam z w : ℝ) :
    Mtilde lam z w =
      Real.sqrt (Real.cosh z * Real.cosh w) * Mlam lam (Real.cosh z) (Real.cosh w) := by
  set u := Real.cosh z
  set v := Real.cosh w
  have hu : 0 < u := Real.cosh_pos z
  have hv : 0 < v := Real.cosh_pos w
  have huv : 0 < u + v := by linarith
  have hprod : 0 < u * v := mul_pos hu hv
  have hsq : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt hprod.le
  unfold Mtilde Mlam KA KB rKer
  have hcube : (2 * Real.sqrt (u * v) / (u + v)) ^ 3 =
      8 * Real.sqrt (u * v) * (u * v) / (u + v) ^ 3 := by
    have : (Real.sqrt (u * v)) ^ 3 = Real.sqrt (u * v) * (u * v) := by
      calc (Real.sqrt (u * v)) ^ 3
          = Real.sqrt (u * v) * Real.sqrt (u * v) ^ 2 := by ring
        _ = Real.sqrt (u * v) * (u * v) := by rw [hsq]
    rw [div_pow, mul_pow, this]
    ring
  rw [hcube]
  field_simp [hu.ne', hv.ne', huv.ne']
  ring

/-- `0 < rKer z w ≤ 1` for all `z, w ∈ ℝ`. -/
lemma rKer_pos (z w : ℝ) : 0 < rKer z w := by
  unfold rKer
  have hu : 0 < Real.cosh z := Real.cosh_pos z
  have hv : 0 < Real.cosh w := Real.cosh_pos w
  positivity

lemma rKer_le_one (z w : ℝ) : rKer z w ≤ 1 := by
  unfold rKer
  have hu : 0 < Real.cosh z := Real.cosh_pos z
  have hv : 0 < Real.cosh w := Real.cosh_pos w
  rw [div_le_one (by linarith)]
  have hsq : (2 * Real.sqrt (Real.cosh z * Real.cosh w)) ^ 2 ≤ (Real.cosh z + Real.cosh w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hu hv).le]
    nlinarith [sq_nonneg (Real.cosh z - Real.cosh w)]
  nlinarith [Real.sqrt_nonneg (Real.cosh z * Real.cosh w)]

/-- Monotonicity of `rKer`: for `0 ≤ z ≤ w₁ ≤ w₂`, `rKer z w₂ ≤ rKer z w₁`. -/
lemma rKer_anti_right {z w₁ w₂ : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w₁) (hw : w₁ ≤ w₂) :
    rKer z w₂ ≤ rKer z w₁ := by
  set u := Real.cosh z
  set v₁ := Real.cosh w₁
  set v₂ := Real.cosh w₂
  have hu : 0 < u := Real.cosh_pos z
  have hv₁ : 0 < v₁ := Real.cosh_pos w₁
  have hv₂ : 0 < v₂ := Real.cosh_pos w₂
  have huv₁ : u ≤ v₁ := Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hz, abs_of_nonneg (by linarith)]; exact hzw)
  have hv₁₂ : v₁ ≤ v₂ := Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hw)
  have hsq : (rKer z w₂) ^ 2 ≤ (rKer z w₁) ^ 2 := by
    unfold rKer
    rw [div_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hu hv₂).le, Real.sq_sqrt (mul_pos hu hv₁).le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 4 * u * v₁ * (u + v₂) ^ 2 - 4 * u * v₂ * (u + v₁) ^ 2 =
        4 * u * (v₂ - v₁) * (v₁ * v₂ - u ^ 2) := by ring
    have hvprod : u ^ 2 ≤ v₁ * v₂ := by nlinarith
    have hnonneg : 0 ≤ 4 * u * (v₂ - v₁) * (v₁ * v₂ - u ^ 2) := by
      have : 0 ≤ v₂ - v₁ := by linarith
      have : 0 ≤ v₁ * v₂ - u ^ 2 := by linarith
      positivity
    linarith
  nlinarith [rKer_pos z w₁, rKer_pos z w₂]

/-- Auxiliary algebraic identity for the monotonicity of `rKer z w * exp (w / 2)`. -/
lemma tail_denom_identity (u e : ℝ) (he : e ≠ 0) (he2 : e ^ 2 + 1 ≠ 0) :
    (e ^ 2 + 2 * u * e + 1) ^ 2 / (e ^ 2 * (e ^ 2 + 1)) =
      1 + 1 / e ^ 2 + 4 * u / e + 4 * u ^ 2 / (e ^ 2 + 1) := by
  field_simp [he, he2]
  ring

/-- `w ↦ rKer z w * exp (w / 2)` is increasing for `0 ≤ w₁ ≤ w₂` (no derivatives!). -/
lemma rKer_mul_exp_mono_right {z w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    rKer z w₁ * Real.exp (w₁ / 2) ≤ rKer z w₂ * Real.exp (w₂ / 2) := by
  set u := Real.cosh z
  have hu : 1 ≤ u := Real.one_le_cosh z
  have hu_pos : 0 < u := by linarith
  have hrepr : ∀ w : ℝ,
      (rKer z w * Real.exp (w / 2)) ^ 2 =
        8 * u / ((Real.exp w ^ 2 + 2 * u * Real.exp w + 1) ^ 2 /
                 (Real.exp w ^ 2 * (Real.exp w ^ 2 + 1))) := by
    intro w
    set e := Real.exp w
    have he : 0 < e := Real.exp_pos w
    have he2 : 0 < e ^ 2 + 1 := by positivity
    have hcw : Real.cosh w = (e ^ 2 + 1) / (2 * e) := by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp [he.ne']; ring
    have hexp2 : Real.exp (w / 2) ^ 2 = e := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    unfold rKer
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (mul_pos hu_pos (Real.cosh_pos w)).le, hexp2, hcw]
    have hden : u + (e ^ 2 + 1) / (2 * e) = (e ^ 2 + 2 * u * e + 1) / (2 * e) := by
      field_simp [he.ne']; ring
    rw [hden]
    have hpos_num : 0 < e ^ 2 + 2 * u * e + 1 := by positivity
    field_simp [he.ne', he2.ne', hpos_num.ne']
    ring
  set e₁ := Real.exp w₁
  set e₂ := Real.exp w₂
  have he₁ : 1 ≤ e₁ := Real.one_le_exp hw₁
  have he₁_pos : 0 < e₁ := by linarith
  have he₁₂ : e₁ ≤ e₂ := Real.exp_le_exp.mpr hw
  have he₂_pos : 0 < e₂ := by linarith
  have hdec :
      (e₂ ^ 2 + 2 * u * e₂ + 1) ^ 2 / (e₂ ^ 2 * (e₂ ^ 2 + 1)) ≤
      (e₁ ^ 2 + 2 * u * e₁ + 1) ^ 2 / (e₁ ^ 2 * (e₁ ^ 2 + 1)) := by
    rw [tail_denom_identity u e₁ he₁_pos.ne' (by positivity),
        tail_denom_identity u e₂ he₂_pos.ne' (by positivity)]
    have h1 : 1 / e₂ ^ 2 ≤ 1 / e₁ ^ 2 := by
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 4 * u / e₂ ≤ 4 * u / e₁ := by
      exact div_le_div_of_nonneg_left (by positivity) he₁_pos he₁₂
    have h3 : 4 * u ^ 2 / (e₂ ^ 2 + 1) ≤ 4 * u ^ 2 / (e₁ ^ 2 + 1) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  have hsq : (rKer z w₁ * Real.exp (w₁ / 2)) ^ 2 ≤ (rKer z w₂ * Real.exp (w₂ / 2)) ^ 2 := by
    rw [hrepr w₁, hrepr w₂]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdec
  nlinarith [mul_pos (rKer_pos z w₁) (Real.exp_pos (w₁ / 2)),
             mul_pos (rKer_pos z w₂) (Real.exp_pos (w₂ / 2))]

/-- **Tail Lemma (Part a)** (valid for all `λ ≥ 3`):
    for `0 ≤ z ≤ z_N ≤ w`, `M̃_λ(z, z_N) ≤ M̃_λ(z, w) * exp ((w - z_N) / 2)`. -/
theorem tail_lemma_a {lam z z_N w : ℝ} (hlam : 3 ≤ lam) (hz : 0 ≤ z)
    (hzzN : z ≤ z_N) (hzw : z_N ≤ w) :
    Mtilde lam z z_N ≤ Mtilde lam z w * Real.exp ((w - z_N) / 2) := by
  have hstep : Mtilde lam z z_N * Real.exp (z_N / 2) ≤ Mtilde lam z w * Real.exp (w / 2) := by
    have hfac : ∀ t : ℝ, Mtilde lam z t * Real.exp (t / 2) =
        (rKer z t * Real.exp (t / 2)) *
        (2 * (lam + 1) - 4 * (1 + 1 / (Real.cosh z * Real.cosh t)) * (rKer z t) ^ 2) := by
      intro t; unfold Mtilde; ring
    rw [hfac z_N, hfac w]
    have hA : rKer z z_N * Real.exp (z_N / 2) ≤ rKer z w * Real.exp (w / 2) :=
      rKer_mul_exp_mono_right (by linarith) hzw
    have hA_nonneg : 0 ≤ rKer z z_N * Real.exp (z_N / 2) :=
      mul_nonneg (rKer_pos z z_N).le (Real.exp_pos _).le
    have hr_le : rKer z w ≤ rKer z z_N := rKer_anti_right hz hzzN hzw
    have hr_pos_w : 0 ≤ rKer z w := (rKer_pos z w).le
    have hcz : 1 ≤ Real.cosh z := Real.one_le_cosh z
    have hczN : 1 ≤ Real.cosh z_N := Real.one_le_cosh z_N
    have hcw_ge : Real.cosh z_N ≤ Real.cosh w :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hzw)
    have hinv_le : 1 / (Real.cosh z * Real.cosh w) ≤ 1 / (Real.cosh z * Real.cosh z_N) :=
      one_div_le_one_div_of_le (mul_pos (Real.cosh_pos z) (Real.cosh_pos z_N))
        (mul_le_mul_of_nonneg_left hcw_ge (Real.cosh_pos z).le)
    have hinv_le1 : 1 / (Real.cosh z * Real.cosh z_N) ≤ 1 := by
      rw [div_le_one (mul_pos (Real.cosh_pos z) (Real.cosh_pos z_N))]
      nlinarith
    have hB_nonneg : 0 ≤ 2 * (lam + 1) - 4 * (1 + 1 / (Real.cosh z * Real.cosh z_N)) * (rKer z z_N) ^ 2 := by
      have hr1 : (rKer z z_N) ^ 2 ≤ 1 := by nlinarith [rKer_le_one z z_N, rKer_pos z z_N]
      nlinarith
    have hB : 2 * (lam + 1) - 4 * (1 + 1 / (Real.cosh z * Real.cosh z_N)) * (rKer z z_N) ^ 2 ≤
              2 * (lam + 1) - 4 * (1 + 1 / (Real.cosh z * Real.cosh w)) * (rKer z w) ^ 2 := by
      have h1 : (rKer z w) ^ 2 ≤ (rKer z z_N) ^ 2 := by nlinarith
      have h2 : 0 ≤ 1 + 1 / (Real.cosh z * Real.cosh w) := by positivity
      have h3 : (1 + 1 / (Real.cosh z * Real.cosh w)) * (rKer z w) ^ 2 ≤
                (1 + 1 / (Real.cosh z * Real.cosh z_N)) * (rKer z z_N) ^ 2 :=
        mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
      linarith
    exact mul_le_mul hA hB hB_nonneg (le_trans hA_nonneg hA)
  have hexp : Real.exp ((w - z_N) / 2) = Real.exp (w / 2) / Real.exp (z_N / 2) := by
    rw [sub_div, Real.exp_sub]
  rw [hexp, mul_div_assoc', le_div_iff₀ (Real.exp_pos (z_N / 2))]
  exact hstep

/-- **Tail Lemma (Part b)** (valid for all `λ ≥ 3`):
    for `0 ≤ z_N ≤ z` and `z_N ≤ w`, `M̃_λ(z_N, z_N) ≤ M̃_λ(z, w) * exp ((z + w - 2 z_N) / 2)`. -/
theorem tail_lemma_b {lam z_N z w : ℝ} (hlam : 3 ≤ lam) (hzN : 0 ≤ z_N)
    (hz : z_N ≤ z) (hw : z_N ≤ w) :
    Mtilde lam z_N z_N ≤ Mtilde lam z w * Real.exp ((z + w - 2 * z_N) / 2) := by
  have hsym : ∀ a b : ℝ, Mtilde lam a b = Mtilde lam b a := by
    intro a b; unfold Mtilde rKer; ring_nf
  suffices h : ∀ a b : ℝ, z_N ≤ a → a ≤ b →
      Mtilde lam z_N z_N ≤ Mtilde lam a b * Real.exp ((a + b - 2 * z_N) / 2) by
    rcases le_total z w with hzw | hwz
    · exact h z w hz hzw
    · rw [hsym z w, add_comm z w]; exact h w z hw hwz
  intro a b ha hab
  have ha0 : 0 ≤ a := by linarith
  have h1 : Mtilde lam a a ≤ Mtilde lam a b * Real.exp ((b - a) / 2) :=
    tail_lemma_a hlam ha0 le_rfl hab
  have hdiag : Mtilde lam z_N z_N ≤ Mtilde lam a a := by
    have hdiag_eq : ∀ t : ℝ, Mtilde lam t t = 2 * (lam + 1) - 4 * (1 + 1 / (Real.cosh t) ^ 2) := by
      intro t; unfold Mtilde rKer
      have hct : 0 < Real.cosh t := Real.cosh_pos t
      have hrt : 2 * Real.sqrt (Real.cosh t * Real.cosh t) / (Real.cosh t + Real.cosh t) = 1 := by
        rw [Real.sqrt_mul_self hct.le]; field_simp [hct.ne']; ring
      rw [hrt]; ring
    rw [hdiag_eq z_N, hdiag_eq a]
    have hca : Real.cosh z_N ≤ Real.cosh a :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hzN, abs_of_nonneg ha0]; exact ha)
    have hinv : 1 / (Real.cosh a) ^ 2 ≤ 1 / (Real.cosh z_N) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos (Real.cosh_pos z_N) 2) (by nlinarith [Real.cosh_pos z_N])
    linarith
  have hpos_diag : 0 ≤ Mtilde lam z_N z_N := by
    unfold Mtilde rKer
    have hc := Real.one_le_cosh z_N
    have hct : 0 < Real.cosh z_N := Real.cosh_pos z_N
    have hrt : 2 * Real.sqrt (Real.cosh z_N * Real.cosh z_N) / (Real.cosh z_N + Real.cosh z_N) = 1 := by
      rw [Real.sqrt_mul_self hct.le]; field_simp [hct.ne']; ring
    rw [hrt]
    have : 1 / (Real.cosh z_N * Real.cosh z_N) ≤ 1 := by
      rw [div_le_one (mul_pos hct hct)]; nlinarith
    nlinarith
  have hexp_ge1 : 1 ≤ Real.exp (a - z_N) := Real.one_le_exp (by linarith)
  calc Mtilde lam z_N z_N
      ≤ Mtilde lam z_N z_N * Real.exp (a - z_N) := le_mul_of_one_le_right hpos_diag hexp_ge1
    _ ≤ Mtilde lam a a * Real.exp (a - z_N) :=
        mul_le_mul_of_nonneg_right hdiag (Real.exp_pos _).le
    _ ≤ (Mtilde lam a b * Real.exp ((b - a) / 2)) * Real.exp (a - z_N) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Mtilde lam a b * Real.exp ((a + b - 2 * z_N) / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Exact Algebraic PSD**: if `P_{ij} = ∑_m Q_{im} Q_{jm}`, then `∑_{i,j} P_{ij} x_i x_j ≥ 0`. -/
theorem psd_of_gram {n R : ℕ} (Q : Fin n → Fin R → ℝ) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ m : Fin R, Q i m * Q j m) * x i * x j := by
  have h :
      ∑ i : Fin n, ∑ j : Fin n, (∑ m : Fin R, Q i m * Q j m) * x i * x j =
      ∑ m : Fin R, (∑ i : Fin n, Q i m * x i) ^ 2 := by
    have hstep :
        ∑ i : Fin n, ∑ j : Fin n, (∑ m : Fin R, Q i m * Q j m) * x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin R, (Q i m * x i) * (Q j m * x j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hstep]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin R, (Q i m * x i) * (Q j m * x j)
        = ∑ i : Fin n, ∑ m : Fin R, ∑ j : Fin n, (Q i m * x i) * (Q j m * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ m : Fin R, ∑ i : Fin n, ∑ j : Fin n, (Q i m * x i) * (Q j m * x j) := by
            rw [Finset.sum_comm]
      _ = ∑ m : Fin R, (∑ i : Fin n, Q i m * x i) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [sq, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun m _ => sq_nonneg _

/-- Reduction of the 2D bilinear interpolation error to the 1D linear error on a rectangle `[a,b] × [c,d]`. -/
theorem bilinear_interp_error
    {F : ℝ → ℝ → ℝ} {a b c d Mzz Mww : ℝ}
    (hab : a < b) (hcd : c < d)
    (h1z : ∀ w ∈ Set.Icc c d, ∀ z ∈ Set.Icc a b,
      |F z w - (((b - z) / (b - a)) * F a w + ((z - a) / (b - a)) * F b w)| ≤
        (b - a) ^ 2 / 8 * Mzz)
    (h1w : ∀ z ∈ Set.Icc a b, ∀ w ∈ Set.Icc c d,
      |F z w - (((d - w) / (d - c)) * F z c + ((w - c) / (d - c)) * F z d)| ≤
        (d - c) ^ 2 / 8 * Mww)
    {z w : ℝ} (hz : z ∈ Set.Icc a b) (hw : w ∈ Set.Icc c d) :
    |F z w -
      (((b - z) / (b - a)) * (((d - w) / (d - c)) * F a c + ((w - c) / (d - c)) * F a d) +
       ((z - a) / (b - a)) * (((d - w) / (d - c)) * F b c + ((w - c) / (d - c)) * F b d))| ≤
      (b - a) ^ 2 / 8 * Mzz + (d - c) ^ 2 / 8 * Mww := by
  set α := (b - z) / (b - a)
  set β := (z - a) / (b - a)
  set γ := (d - w) / (d - c)
  set δ := (w - c) / (d - c)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz.2) (sub_pos.mpr hab).le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hz.1) (sub_pos.mpr hab).le
  have hαβ : α + β = 1 := by
    dsimp [α, β]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hsplit :
      F z w - (α * (γ * F a c + δ * F a d) + β * (γ * F b c + δ * F b d)) =
      (F z w - (α * F a w + β * F b w)) +
      α * (F a w - (γ * F a c + δ * F a d)) +
      β * (F b w - (γ * F b c + δ * F b d)) := by ring
  rw [hsplit]
  have e0 := h1z w hw z hz
  have ea := h1w a ⟨le_rfl, hab.le⟩ w hw
  have eb := h1w b ⟨hab.le, le_rfl⟩ w hw
  calc |(F z w - (α * F a w + β * F b w)) +
        α * (F a w - (γ * F a c + δ * F a d)) +
        β * (F b w - (γ * F b c + δ * F b d))|
      ≤ |F z w - (α * F a w + β * F b w)| +
        |α * (F a w - (γ * F a c + δ * F a d))| +
        |β * (F b w - (γ * F b c + δ * F b d))| := by
          linarith [abs_add_le
            ((F z w - (α * F a w + β * F b w)) + α * (F a w - (γ * F a c + δ * F a d)))
            (β * (F b w - (γ * F b c + δ * F b d))),
            abs_add_le (F z w - (α * F a w + β * F b w))
            (α * (F a w - (γ * F a c + δ * F a d)))]
    _ = |F z w - (α * F a w + β * F b w)| +
        α * |F a w - (γ * F a c + δ * F a d)| +
        β * |F b w - (γ * F b c + δ * F b d)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    _ ≤ (b - a) ^ 2 / 8 * Mzz + α * ((d - c) ^ 2 / 8 * Mww) + β * ((d - c) ^ 2 / 8 * Mww) := by
          gcongr
    _ = (b - a) ^ 2 / 8 * Mzz + (d - c) ^ 2 / 8 * Mww := by
          have hX : α * ((d - c) ^ 2 / 8 * Mww) + β * ((d - c) ^ 2 / 8 * Mww) =
              ((d - c) ^ 2 / 8 * Mww) := by
            rw [← add_mul, hαβ, one_mul]
          linarith [hX]

end Erdos28
