import Mathlib

open Finset Matrix

namespace Erdos159

/-- If `B` is symmetric `{0,1}` with all row sums equal to `s`, then
`Tr(B * B) = n * s` (hydrogen pt1, turn 13, Theorem M.1:
`Tr(B²) = N·d·(d-1)` for `A² = d•1 + B` in a `d`-regular `C₄`-free graph,
where the row sum of `B` is `d·(d-1)`). -/
theorem trace_mul_self_eq_of_zero_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (hsym : Bᵀ = B) (h01 : ∀ u v, B u v = 0 ∨ B u v = 1)
    (hrow : ∀ u, ∑ v, B u v = s) :
    (B * B).trace = (n : ℝ) * s := by
  have hsymm : ∀ u v : Fin n, B v u = B u v := by
    intro u v
    have h := congrFun (congrFun hsym v) u
    rw [Matrix.transpose_apply] at h
    exact h.symm
  calc (B * B).trace = ∑ u : Fin n, ∑ v : Fin n, B u v * B v u := by
        rw [Matrix.trace]
        exact Finset.sum_congr rfl (fun u _ => by rw [Matrix.diag_apply, Matrix.mul_apply])
    _ = ∑ u : Fin n, ∑ v : Fin n, B u v := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [hsymm u v]
        rcases h01 u v with h | h <;> simp [h]
    _ = ∑ _u : Fin n, s := Finset.sum_congr rfl (fun u _ => hrow u)
    _ = (n : ℝ) * s := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Cube trace expansion (hydrogen pt1, turn 13, Theorem M.1):
`Tr((d•1 + B)³) = n·d³ + 3d·Tr(B²) + Tr(B³)` when `Tr(B) = 0`
(the `3d²·Tr(B)` term vanishes). -/
theorem trace_cube_add_smul_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (hBtr : B.trace = 0) :
    ((d • (1 : Matrix (Fin n) (Fin n) ℝ) + B) ^ 3).trace =
      (n : ℝ) * d ^ 3 + 3 * d * (B * B).trace + (B ^ 3).trace := by
  have hexp : (d • (1 : Matrix (Fin n) (Fin n) ℝ) + B) ^ 3 =
      d ^ 3 • (1 : Matrix (Fin n) (Fin n) ℝ) + (3 * d ^ 2) • B +
        (3 * d) • (B * B) + B ^ 3 := by
    simp only [pow_succ, pow_zero, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  rw [hexp]
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hBtr, pow_succ]
  ring

/-- The degree‑6 Hankel pseudo‑moment matrix (hydrogen pt1, turn 13,
Theorem M.2) for the two‑point measure `p₊ δ_r + p₋ δ_{-r}`:
`H₃(i,j) = p₊·r^{i+j} + p₋·(-r)^{i+j}` is positive semidefinite for
`p₊, p₋ ≥ 0`, since the quadratic form is a sum of two squares. -/
noncomputable def hankel3 (pp pm r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pp * r ^ (i.val + j.val) + pm * (-r) ^ (i.val + j.val)

theorem hankel3_posSemidef {pp pm r : ℝ} (hpp : 0 ≤ pp) (hpm : 0 ≤ pm) (v : Fin 4 → ℝ) :
    0 ≤ v ⬝ᵥ (hankel3 pp pm r *ᵥ v) := by
  have hsq : ∀ a : ℝ, (∑ i : Fin 4, v i * a ^ i.val) ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, (v i * a ^ i.val) * (v j * a ^ j.val) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
  have key : v ⬝ᵥ (hankel3 pp pm r *ᵥ v) =
      pp * (∑ i : Fin 4, v i * r ^ i.val) ^ 2 +
        pm * (∑ i : Fin 4, v i * (-r) ^ i.val) ^ 2 := by
    calc v ⬝ᵥ (hankel3 pp pm r *ᵥ v)
        = ∑ i : Fin 4, ∑ j : Fin 4,
            (pp * ((v i * r ^ i.val) * (v j * r ^ j.val)) +
              pm * ((v i * (-r) ^ i.val) * (v j * (-r) ^ j.val))) := by
          rw [dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [hankel3, pow_add]
          ring
      _ = pp * (∑ i : Fin 4, ∑ j : Fin 4, (v i * r ^ i.val) * (v j * r ^ j.val)) +
            pm * (∑ i : Fin 4, ∑ j : Fin 4, (v i * (-r) ^ i.val) * (v j * (-r) ^ j.val)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = pp * (∑ i : Fin 4, v i * r ^ i.val) ^ 2 +
            pm * (∑ i : Fin 4, v i * (-r) ^ i.val) ^ 2 := by
          rw [← hsq r, ← hsq (-r)]
  rw [key]
  exact add_nonneg (mul_nonneg hpp (sq_nonneg _)) (mul_nonneg hpm (sq_nonneg _))


end Erdos159
