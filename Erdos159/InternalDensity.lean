import Mathlib

open Finset

namespace Erdos159

/-- Core of Theorem J.2.1 (hydrogen pt1, turn 11): the `G⁽²⁾` internal
density lower bound, in the form stated in the transcript.  For
`c : V → ℕ` with `∑ w, c w = t * d` (e.g. `c w = |N(w) ∩ S|` for a set
`S` of size `t` in a `d`-regular graph),
`N * ∑ w, c w * (c w - 1) ≥ (t*d) * (t*d - N)` over ℝ, by
Cauchy–Schwarz (`∑ c ≤ √(N * ∑ c²)`).  In particular no `S` with
`t > N / d` (in the averaged sense) has sub-normal density in `G⁽²⁾`. -/
theorem g2_internal_density_lower_bound {V : Type*} [Fintype V] (c : V → ℕ) {t d : ℕ}
    (hsum : ∑ w : V, c w = t * d) :
    ((t : ℝ) * (d : ℝ)) * ((t : ℝ) * (d : ℝ) - (Fintype.card V : ℝ)) ≤
      (Fintype.card V : ℝ) * ∑ w : V, (c w : ℝ) * ((c w : ℝ) - 1) := by
  have hsumR : ∑ w : V, (c w : ℝ) = (t : ℝ) * (d : ℝ) := by exact_mod_cast hsum
  have hCS : (∑ w : V, (c w : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ w : V, (c w : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun w => (c w : ℝ))
  rw [hsumR] at hCS
  have h2 : ∑ w : V, (c w : ℝ) * ((c w : ℝ) - 1) =
      (∑ w : V, (c w : ℝ) ^ 2) - ∑ w : V, (c w : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [h2, hsumR]
  nlinarith [hCS]

/-- Exponent arithmetic of Lemma J.1 (hydrogen pt1, turn 11): with
`μ = min δ η > 0`, one has `1 / (1/2 + μ) = 2 - 4μ / (1 + 2μ)` (so the
Ramsey exponent is `n^{2 - c}` with `c = 4μ / (1 + 2μ)`), and
`N ≥ (n/2)^{1/(1/2+μ)}` implies `2 * N^{1/2+μ} ≥ n` (real powers). -/
theorem exponent_arithmetic_bipartite_ramsey {δ η n Nn : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hn : 0 ≤ n)
    (hN : (n / 2) ^ ((1 : ℝ) / (1 / 2 + min δ η)) ≤ Nn) :
    (1 : ℝ) / (1 / 2 + min δ η) = 2 - 4 * (min δ η) / (1 + 2 * (min δ η)) ∧
      n ≤ 2 * Nn ^ (1 / 2 + min δ η) := by
  set μ := min δ η with hμdef
  have hμ : 0 < μ := lt_min hδ hη
  have he : (0 : ℝ) < 1 / 2 + μ := by linarith
  have he0 : (1 / 2 + μ) ≠ 0 := ne_of_gt he
  refine ⟨?_, ?_⟩
  · have h2 : (1 + 2 * μ) ≠ 0 := by positivity
    field_simp
    ring
  · have hbase : (0 : ℝ) ≤ (n / 2) ^ ((1 : ℝ) / (1 / 2 + μ)) := by
      apply Real.rpow_nonneg
      linarith
    have hmono := Real.rpow_le_rpow hbase hN he.le
    have hpow : ((n / 2) ^ ((1 : ℝ) / (1 / 2 + μ))) ^ (1 / 2 + μ) = n / 2 := by
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ n / 2), one_div, inv_mul_cancel₀ he0,
        Real.rpow_one]
    rw [hpow] at hmono
    linarith


end Erdos159
