import Mathlib

open Finset SimpleGraph

namespace Erdos159

section CrossAlgebra

variable {𝕜 : Type*} [Field 𝕜]

open Matrix in
/-- L1a: a vector is orthogonal to its cross products. -/
theorem dot_cross_self_left (a b : Fin 3 → 𝕜) : a ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp_rw [cross_apply, vec3_dotProduct]
  simp [Fin.sum_univ_three]
  ring

open Matrix in
/-- L1b: the second factor is orthogonal to the cross product. -/
theorem dot_cross_self_right (a b : Fin 3 → 𝕜) : b ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp_rw [cross_apply, vec3_dotProduct]
  simp [Fin.sum_univ_three]
  ring

open Matrix in
/-- L2: cyclicity of the scalar triple product. -/
theorem dot_cross_cycle (a b c : Fin 3 → 𝕜) : (a ⨯₃ b) ⬝ᵥ c = a ⬝ᵥ (b ⨯₃ c) := by
  simp_rw [cross_apply, vec3_dotProduct]
  simp [Fin.sum_univ_three]
  ring

open Matrix in
/-- L3 (BAC–CAB): `(a ⨯₃ b) ⨯₃ c = (a ⬝ᵥ c) • b − (b ⬝ᵥ c) • a`. -/
theorem cross_cross_bac_cab (a b c : Fin 3 → 𝕜) :
    (a ⨯₃ b) ⨯₃ c = (a ⬝ᵥ c) • b - (b ⬝ᵥ c) • a :=
  cross_cross_eq_smul_sub_smul a b c

open Matrix in
/-- L4: vanishing cross product means linear dependence (parallel vectors). -/
theorem cross_eq_zero_iff_parallel {a b : Fin 3 → 𝕜} (hb : b ≠ 0) :
    a ⨯₃ b = 0 ↔ ∃ c : 𝕜, a = c • b := by
  constructor
  · intro h
    have hli : ¬ LinearIndependent 𝕜 ![b, a] := by
      intro hli'
      have hli2 : LinearIndependent 𝕜 ![a, b] :=
        LinearIndependent.pair_symm_iff.mp hli'
      have hne := crossProduct_ne_zero_iff_linearIndependent.mpr hli2
      exact hne h
    have hnot := (LinearIndependent.pair_iff' hb).not.mp hli
    push_neg at hnot
    obtain ⟨c, hc⟩ := hnot
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    simp [map_smul, cross_self]

end CrossAlgebra

end Erdos159
