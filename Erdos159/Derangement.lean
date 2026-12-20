import Mathlib
import Erdos159.Projective

open Finset SimpleGraph

namespace Erdos159

section Derangement

variable {𝔽 : Type*} [Field 𝔽]

open Matrix

/-- Cross product distributes over addition on the left. -/
theorem cross_add_left (a b c : Fin 3 → 𝔽) :
    (a + b) ⨯₃ c = a ⨯₃ c + b ⨯₃ c := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.add_apply] <;> ring

/-- Cross product distributes over subtraction on the left. -/
theorem cross_sub_left (a b c : Fin 3 → 𝔽) :
    (a - b) ⨯₃ c = a ⨯₃ c - b ⨯₃ c := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.sub_apply] <;> ring

/-- Cross product scaling on the left. -/
theorem cross_smul_left (s : 𝔽) (a c : Fin 3 → 𝔽) :
    (s • a) ⨯₃ c = s • (a ⨯₃ c) := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Dot product distributes over subtraction on the left. -/
theorem dot_sub_left (a b c : Fin 3 → 𝔽) :
    (a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.sub_apply, smul_eq_mul]
  ring

/-- Forma A (representatives): the four-fold cross composition
`Φ(x) = (((x ⨯₃ w2) ⨯₃ w3) ⨯₃ w4) ⨯₃ w1` has no fixed point at `x`. -/
theorem derangement_rep {x v w1 w2 w3 w4 : Fin 3 → 𝔽}
    (hx : x ≠ 0) (hv : v ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0) (hw4 : w4 ≠ 0)
    (hxw1 : x ⬝ᵥ w1 = 0) (hxv : x ⬝ᵥ v ≠ 0) (hxv_ne : x ⨯₃ v ≠ 0)
    (hw1v : w1 ⬝ᵥ v = 0) (hw2v : w2 ⬝ᵥ v = 0) (hw3v : w3 ⬝ᵥ v = 0) (hw4v : w4 ⬝ᵥ v = 0)
    (hw12 : w2 ⬝ᵥ w1 ≠ 0) (hw23 : w2 ⬝ᵥ w3 ≠ 0) (hw34 : w3 ⬝ᵥ w4 ≠ 0) (hw41 : w4 ⬝ᵥ w1 ≠ 0)
    (hw1w3_ne : w1 ⨯₃ w3 ≠ 0) (hw2w4_ne : w2 ⨯₃ w4 ≠ 0) :
    ((((x ⨯₃ w2) ⨯₃ w3) ⨯₃ w4) ⨯₃ w1) ⨯₃ x ≠ 0 := by
  have hu_ne : (w2 ⨯₃ w4) ⨯₃ w1 ≠ 0 := by
    intro hu0
    rw [cross_cross_bac_cab] at hu0
    have hcross : ((w2 ⬝ᵥ w1) • w4 - (w4 ⬝ᵥ w1) • w2) ⨯₃ w2 = 0 := by
      rw [hu0]
      simp [map_smul, cross_self]
    rw [cross_sub_left, cross_smul_left, cross_smul_left] at hcross
    simp only [cross_self, smul_zero, sub_zero] at hcross
    have hw4w2 : w4 ⨯₃ w2 = 0 := by
      rcases smul_eq_zero.mp hcross with h | h
      · exact absurd h hw12
      · exact h
    apply hw2w4_ne
    have hsum := cross_anticomm' w2 w4
    simpa [hw4w2] using hsum
  have hxw3_ne : x ⬝ᵥ w3 ≠ 0 := by
    intro hh
    have hvx0 : v ⨯₃ x = 0 := cross_w1w2_v_eq_zero hv hw1v hw3v hxw1 hh hw1w3_ne
    apply hxv_ne
    have hsum := cross_anticomm' v x
    simpa [hvx0] using hsum
  have hT : (((x ⨯₃ w2) ⨯₃ w3) ⨯₃ w4) ⨯₃ w1 =
      (x ⬝ᵥ w3) • ((w2 ⨯₃ w4) ⨯₃ w1) + ((w2 ⬝ᵥ w3) * (w4 ⬝ᵥ w1)) • x := by
    have step1 : (x ⨯₃ w2) ⨯₃ w3 = (x ⬝ᵥ w3) • w2 - (w2 ⬝ᵥ w3) • x :=
      cross_cross_bac_cab x w2 w3
    have step2 : ((x ⨯₃ w2) ⨯₃ w3) ⨯₃ w4 =
        (x ⬝ᵥ w3) • (w2 ⨯₃ w4) - (w2 ⬝ᵥ w3) • (x ⨯₃ w4) := by
      rw [step1]
      simp only [cross_sub_left, cross_smul_left]
    have step3 : (x ⨯₃ w4) ⨯₃ w1 = -((w4 ⬝ᵥ w1) • x) := by
      rw [cross_cross_bac_cab, hxw1]
      simp
    rw [step2]
    simp only [cross_sub_left, cross_smul_left, step3]
    rw [smul_neg, smul_smul, sub_neg_eq_add]
  intro hfix
  rw [hT, cross_add_left, cross_smul_left, cross_smul_left] at hfix
  simp only [cross_self, smul_zero, add_zero] at hfix
  have hux : ((w2 ⨯₃ w4) ⨯₃ w1) ⨯₃ x = 0 := by
    rcases smul_eq_zero.mp hfix with h | h
    · exact absurd h hxw3_ne
    · exact h
  obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hx).mp hux
  have hcu : c * (x ⬝ᵥ v) = 0 := by
    have h2 : ((w2 ⨯₃ w4) ⨯₃ w1) ⬝ᵥ v = c * (x ⬝ᵥ v) := by
      rw [hc, dot_smul_left]
    have h3 : ((w2 ⨯₃ w4) ⨯₃ w1) ⬝ᵥ v = 0 := by
      rw [cross_cross_bac_cab, dot_sub_left, dot_smul_left, dot_smul_left, hw4v, hw2v]
      simp
    rw [h3] at h2
    exact h2.symm
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcu with h | h
    · exact h
    · exact absurd h hxv
  apply hu_ne
  rw [hc, hc0]
  simp

end Derangement

end Erdos159
