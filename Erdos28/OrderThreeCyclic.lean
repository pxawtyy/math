import Mathlib

/-!
# Order-3 Cyclic Threshold `R_{3,m} >= 4` and Universal Quasi-Sidon Law

Formalizes the algebraic core of Theorem D of Paper #8 (`Erdos28/papers/paper8/paper8.tex`):
- `R_{3,m} >= 4` for all `m >= 142587` via exact SOS polynomial certificates;
- Universal Quasi-Sidon bounds `p_{2,3} <= 25/72` and `Delta_2 <= (sqrt 6 - 2) / 4`.
-/

namespace Erdos28.OrderThreeCyclic

/-- Pointwise excess `36 R_3^2 - r_3^2 >= 27 u21 + 35 u111` for unordered vs ordered triples. -/
theorem ruzsa3_pointwise_excess (u3 u21 u111 : ℕ) :
    27 * u21 + 35 * u111 + (6 * u3 + 3 * u21 + u111) ^ 2 ≤
      36 * (u3 + u21 + u111) ^ 2 := by
  have h1 : u21 ≤ u21 ^ 2 := by
    rcases Nat.eq_zero_or_pos u21 with rfl | hpos
    · simp
    · simp only [sq]; nlinarith
  have h2 : u111 ≤ u111 ^ 2 := by
    rcases Nat.eq_zero_or_pos u111 with rfl | hpos
    · simp
    · simp only [sq]; nlinarith
  have hid :
      36 * (u3 + u21 + u111) ^ 2 =
        27 * u21 ^ 2 + 35 * u111 ^ 2 + (6 * u3 + 3 * u21 + u111) ^ 2 +
          (36 * u3 * u21 + 60 * u3 * u111 + 66 * u21 * u111) := by ring
  nlinarith

/-- Upper second-moment bound when `1 <= R x <= 3` everywhere on `s`. -/
theorem ruzsa3_upper_moment {α : Type*} (s : Finset α) (R : α → ℝ)
    (h1 : ∀ x ∈ s, (1 : ℝ) ≤ R x) (h3 : ∀ x ∈ s, R x ≤ 3) :
    (∑ x ∈ s, (R x) ^ 2) ≤ 4 * (∑ x ∈ s, R x) - 3 * (s.card : ℝ) := by
  have hle : ∀ x ∈ s, (R x) ^ 2 ≤ 4 * R x - 3 := by
    intro x hx
    have hx1 := h1 x hx
    have hx3 := h3 x hx
    nlinarith
  calc
    ∑ x ∈ s, (R x) ^ 2 ≤ ∑ x ∈ s, (4 * R x - 3) := Finset.sum_le_sum hle
    _ = 4 * (∑ x ∈ s, R x) - 3 * (s.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

/-- Elementary Cauchy-Schwarz `(sum Z^2)^2 <= (sum Z)(sum Z^3)` without square roots. -/
theorem ruzsa3_cauchy_schwarz {ι : Type*} (s : Finset ι) (Z : ι → ℝ)
    (hZ : ∀ i ∈ s, 0 ≤ Z i) :
    (∑ i ∈ s, (Z i) ^ 2) ^ 2 ≤ (∑ i ∈ s, Z i) * (∑ i ∈ s, (Z i) ^ 3) := by
  have hnonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, Z i * Z j * (Z i - Z j) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg (mul_nonneg (hZ i hi) (hZ j hj)) (sq_nonneg _)
  have hid :
      ∑ i ∈ s, ∑ j ∈ s, Z i * Z j * (Z i - Z j) ^ 2 =
        2 * ((∑ i ∈ s, Z i) * (∑ i ∈ s, (Z i) ^ 3) - (∑ i ∈ s, (Z i) ^ 2) ^ 2) := by
    have hpt : ∀ i j : ι,
        Z i * Z j * (Z i - Z j) ^ 2 =
          (Z i) ^ 3 * Z j + Z i * (Z j) ^ 3 - 2 * ((Z i) ^ 2 * (Z j) ^ 2) := by
      intro i j; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Exact quadratic certificate `Q(m, k) > 0` for all `m >= 142587` and `k >= 1`. -/
theorem ruzsa3_poly_pos (m k : ℕ) (hm : 142587 ≤ m) (hk : 1 ≤ k) :
    (0 : ℝ) <
      108 * (m : ℝ) ^ 2 -
        (k : ℝ) * (20 * (k : ℝ) ^ 2 + 49 * (k : ℝ) + 147) * (m : ℝ) +
        (k : ℝ) ^ 2 *
          ((k : ℝ) ^ 4 - 4 * (k : ℝ) ^ 3 + 26 * (k : ℝ) ^ 2 + 45 * (k : ℝ) + 40) := by
  set M : ℝ := (m : ℝ)
  set K : ℝ := (k : ℝ)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hM0 : (142587 : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hm
  by_cases h115 : 115 ≤ k
  · set u : ℝ := K - 115
    have hu : 0 ≤ u := by
      have : (115 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast h115
      linarith
    have hKeq : K = 115 + u := by ring
    have hid :
        432 * (108 * M ^ 2 - K * (20 * K ^ 2 + 49 * K + 147) * M +
            K ^ 2 * (K ^ 4 - 4 * K ^ 3 + 26 * K ^ 2 + 45 * K + 40)) =
          (216 * M - K * (20 * K ^ 2 + 49 * K + 147)) ^ 2 +
            K ^ 2 * (32 * u ^ 4 + 11032 * u ^ 3 + 1269791 * u ^ 2 + 49034364 * u + 27434556) := by
      rw [hKeq]; ring
    have hpos :
        0 < (216 * M - K * (20 * K ^ 2 + 49 * K + 147)) ^ 2 +
              K ^ 2 * (32 * u ^ 4 + 11032 * u ^ 3 + 1269791 * u ^ 2 + 49034364 * u + 27434556) := by
      have hsq : 0 ≤ (216 * M - K * (20 * K ^ 2 + 49 * K + 147)) ^ 2 := sq_nonneg _
      have hpoly : 0 < 32 * u ^ 4 + 11032 * u ^ 3 + 1269791 * u ^ 2 + 49034364 * u + 27434556 := by
        positivity
      have hK2 : 0 < K ^ 2 := by positivity
      linarith [mul_pos hK2 hpoly]
    linarith
  · have h114 : k ≤ 114 := by omega
    have hK114 : K ≤ 114 := by dsimp only [K]; exact_mod_cast h114
    have hK0 : 0 ≤ K := by linarith
    set v : ℝ := 114 - K
    set w : ℝ := M - 142587
    have hv : 0 ≤ v := by linarith
    have hw : 0 ≤ w := by linarith
    have hKeq : K = 114 - v := by ring
    have hMeq : M = 142587 + w := by ring
    have hid :
        108 * M ^ 2 - K * (20 * K ^ 2 + 49 * K + 147) * M +
            K ^ 2 * (K ^ 4 - 4 * K ^ 3 + 26 * K ^ 2 + 45 * K + 40) =
          v ^ 2 * (v ^ 2 - 340 * v + 38543) ^ 2 +
            v ^ 2 * (1313040 + 61961 * K) + 494782593 * v + 472374 +
            w * (108 * w + (30798792 - K * (20 * K ^ 2 + 49 * K + 147))) := by
      rw [hMeq, hKeq]; ring
    have hK2 : K ^ 2 ≤ 114 ^ 2 := by nlinarith
    have hK3 : K ^ 3 ≤ 114 ^ 3 := by
      have hcube : K ^ 3 = K * K ^ 2 := by ring
      nlinarith
    have hcoeff : 0 ≤ 30798792 - K * (20 * K ^ 2 + 49 * K + 147) := by
      have hsum : K * (20 * K ^ 2 + 49 * K + 147) = 20 * K ^ 3 + 49 * K ^ 2 + 147 * K := by ring
      linarith
    have hw_term : 0 ≤ w * (108 * w + (30798792 - K * (20 * K ^ 2 + 49 * K + 147))) := by
      nlinarith
    have hv_term : 0 ≤ v ^ 2 * (v ^ 2 - 340 * v + 38543) ^ 2 := by positivity
    have hvk_term : 0 ≤ v ^ 2 * (1313040 + 61961 * K) := by positivity
    linarith

/-- Master algebraic contradiction for `R_{3,m} >= 4` (`m >= 142587`). -/
theorem ruzsa3_master_contradiction (m k : ℕ) (hm : 142587 ≤ m) (hk : 1 ≤ k) (hkm : k < m)
    (M2 : ℝ)
    (h_ub : M2 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / (3 * (m : ℝ)) - 3)
    (h_lb :
      (k : ℝ) ^ 6 * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) +
          ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (k : ℝ)) - (k : ℝ) ^ 4) ^ 2 +
          (27 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) * (m : ℝ) * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ≤
        36 * (m : ℝ) ^ 2 * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) * M2) :
    False := by
  set M : ℝ := (m : ℝ)
  set K : ℝ := (k : ℝ)
  have hm0 : (0 : ℝ) < M := by positivity
  have hk0 : (0 : ℝ) < K := by dsimp only [K]; exact_mod_cast (show 0 < k by omega)
  have hmk0 : 0 < M - K := by
    have : K < M := by dsimp only [K, M]; exact_mod_cast hkm
    linarith
  have h_ub_cleared :
      36 * M ^ 2 * (K * (M - K)) * M2 ≤
        (24 * K * (K + 1) * (K + 2) * M - 108 * M ^ 2) * (K * (M - K)) := by
    have hmul : 3 * M * M2 ≤ 2 * K * (K + 1) * (K + 2) - 9 * M := by
      have h1 := mul_le_mul_of_nonneg_left h_ub (show (0 : ℝ) ≤ 3 * M by positivity)
      have hne : (3 * M) ≠ 0 := by positivity
      calc
        3 * M * M2 ≤ 3 * M * (2 * K * (K + 1) * (K + 2) / (3 * M) - 3) := h1
        _ = 2 * K * (K + 1) * (K + 2) - 9 * M := by field_simp; ring
    have hfac : 0 ≤ 12 * M * (K * (M - K)) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hmul hfac
    linarith
  have hQ_le :
      K * M * (108 * M ^ 2 - K * (20 * K ^ 2 + 49 * K + 147) * M +
        K ^ 2 * (K ^ 4 - 4 * K ^ 3 + 26 * K ^ 2 + 45 * K + 40)) ≤ 0 := by
    have hid :
        K * M * (108 * M ^ 2 - K * (20 * K ^ 2 + 49 * K + 147) * M +
          K ^ 2 * (K ^ 4 - 4 * K ^ 3 + 26 * K ^ 2 + 45 * K + 40)) =
          (K ^ 6 * (K * (M - K)) + (M * (2 * K ^ 2 - K) - K ^ 4) ^ 2 +
            (27 * K ^ 2 + 8 * K) * M * (K * (M - K))) -
            (24 * K * (K + 1) * (K + 2) * M - 108 * M ^ 2) * (K * (M - K)) := by ring
    linarith
  have hQ_pos := ruzsa3_poly_pos m k hm hk
  have hKM_pos : 0 < K * M := mul_pos hk0 hm0
  linarith [mul_pos hKM_pos hQ_pos]

/-- Quasi-Sidon `p_{2,3} <= 25/72` bound for `1 <= R_3 <= 4`. -/
theorem quasi_sidon_p23_bound (lam M2 D2 p23 : ℝ)
    (hlam : 0 ≤ lam) (hD2 : 0 ≤ D2)
    (hub : M2 ≤ 5 * lam - 4 - 2 * p23)
    (hlb : lam ^ 2 + (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 * lam ≤ M2) :
    p23 ≤ 25 / 72 := by
  have hid :
      (5 * lam - 4 - 2 * p23) - (lam ^ 2 + (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 * lam) =
        25 / 36 - (lam - 13 / 6) ^ 2 - 2 * p23 - (8 / 3 : ℝ) * D2 * (1 + D2) * lam := by
    ring
  have hsq : 0 ≤ (lam - 13 / 6) ^ 2 := sq_nonneg _
  have hD : 0 ≤ (8 / 3 : ℝ) * D2 * (1 + D2) * lam := by positivity
  linarith

/-- Quasi-Sidon `(4*D2 + 2)^2 <= 6` (equivalently `D2 <= (sqrt 6 - 2)/4`) for `1 <= R_3 <= 4`. -/
theorem quasi_sidon_delta2_sq_bound (lam M2 D2 p23 : ℝ)
    (hlam : 0 < lam) (hp23 : 0 ≤ p23)
    (hub : M2 ≤ 5 * lam - 4 - 2 * p23)
    (hlb : lam ^ 2 + (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 * lam ≤ M2) :
    (4 * D2 + 2) ^ 2 ≤ 6 := by
  have hid :
      (5 * lam - 4 - 2 * p23) - (lam ^ 2 + (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 * lam) =
        -(lam - 2) ^ 2 + (1 - (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2) * lam - 2 * p23 := by
    ring
  have hsq : 0 ≤ (lam - 2) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (1 - (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2) * lam := by linarith
  have hcoeff : 0 ≤ 1 - (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : (1 - (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2) * lam < 0 := mul_neg_of_neg_of_pos hlt hlam
    linarith
  linarith [show (4 * D2 + 2) ^ 2 = 4 * (1 + 2 * D2) ^ 2 by ring]

/-- Explicit square-root form `Delta_2 <= (sqrt 6 - 2) / 4`. -/
theorem quasi_sidon_delta2_bound (lam M2 D2 p23 : ℝ)
    (hlam : 0 < lam) (hD2 : 0 ≤ D2) (hp23 : 0 ≤ p23)
    (hub : M2 ≤ 5 * lam - 4 - 2 * p23)
    (hlb : lam ^ 2 + (2 / 3 : ℝ) * (1 + 2 * D2) ^ 2 * lam ≤ M2) :
    D2 ≤ (Real.sqrt 6 - 2) / 4 := by
  have hsq := quasi_sidon_delta2_sq_bound lam M2 D2 p23 hlam hp23 hub hlb
  have h42 : 4 * D2 + 2 ≤ Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * D2 + 2)]
    exact Real.sqrt_le_sqrt hsq
  linarith

end Erdos28.OrderThreeCyclic
