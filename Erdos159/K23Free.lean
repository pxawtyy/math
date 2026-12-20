import Mathlib

open Finset

namespace Erdos159

/-- Lemma D, analytic core (hydrogen pt1, turn 3): if `H` is a C₄-free subgraph
of a `K_{2,3}`-free host whose codegree‑2 counts are bounded in aggregate by
`∑ v, d_H(v) * (d_H(v) - 1) ≤ 2 * (c₁ + c₂)`, then, writing `D = ∑ v, d_H(v)`,
we have `D^2 ≤ N * (2 * (c₁ + c₂) + D)` (Cauchy–Schwarz/Jensen form of
`d̄(d̄ - 1) ≤ 2(c₁ + c₂)/N`). The hypothesis `hsum` is the counting step:
every length‑2 path of `H` joins a pair at codegree `1` or `2` in the host,
and each such pair supports at most one length‑2 path of `H`. -/
theorem k23_free_c4_subgraph_degree_bound {V : Type*} [Fintype V]
    (dH : V → ℕ) (c₁ c₂ : ℕ)
    (hsum : ∑ v, dH v * (dH v - 1) ≤ 2 * (c₁ + c₂)) :
    (∑ v, dH v) ^ 2 ≤ Fintype.card V * (2 * (c₁ + c₂) + ∑ v, dH v) := by
  classical
  have hid : ∑ v, (dH v) ^ 2 =
      (∑ v, dH v * (dH v - 1)) + ∑ v, dH v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    cases hb : dH v with
    | zero => simp
    | succ k =>
      change (k + 1) ^ 2 = (k + 1) * k + (k + 1)
      ring
  have hsq : ∑ v, (dH v) ^ 2 ≤ 2 * (c₁ + c₂) + ∑ v, dH v := by
    rw [hid]
    exact Nat.add_le_add_right hsum _
  have hcauchy : (∑ v, dH v) ^ 2 ≤ Fintype.card V * ∑ v, (dH v) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := dH))
  exact le_trans hcauchy (Nat.mul_le_mul_left _ hsq)


end Erdos159
