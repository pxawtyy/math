import Mathlib

open Finset SimpleGraph

namespace Erdos159

/-- Lemma H1 monotonicity core (hydrogen pt1, turn 9): for `0 < lam`,
`0 ≤ B ≤ θ` and `0 < Z₁ ≤ Z₂`, the function
`Z ↦ (θ * lam + B * Z) / (lam + Z)` is antitone; hence the value at `Z₂`
is at most the value at `Z₁`.  The difference of numerators is exactly
`lam * (θ - B) * (Z₂ - Z₁) ≥ 0`. -/
theorem lema_H1_mono_in_Z {lam θ B Z₁ Z₂ : ℝ} (hlam : 0 < lam)
    (_hB0 : 0 ≤ B) (hBθ : B ≤ θ) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) :
    (θ * lam + B * Z₂) / (lam + Z₂) ≤ (θ * lam + B * Z₁) / (lam + Z₁) := by
  have hpos2 : (0 : ℝ) < lam + Z₂ := by linarith
  have hpos1 : (0 : ℝ) < lam + Z₁ := by linarith
  rw [div_le_iff₀ hpos2, div_mul_eq_mul_div, le_div_iff₀ hpos1]
  have hprod : (0 : ℝ) ≤ lam * (θ - B) * (Z₂ - Z₁) := by
    apply mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hBθ))
    linarith
  nlinarith [hprod]

/-- Lemma H2 elementary inequality (hydrogen pt1, turn 9): for `0 < x`,
`x ≤ (1 + x) * log (1 + x)`, equivalently
`lam / ((1 + lam) * log (1 + lam)) ≤ 1` for `lam > 0`. -/
theorem lema_H2_log_ineq {x : ℝ} (hx : 0 < x) :
    x ≤ (1 + x) * Real.log (1 + x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have h := Real.log_le_sub_one_of_pos (x := (1 + x)⁻¹) (by positivity)
  rw [Real.log_inv] at h
  have h2 : x / (1 + x) ≤ Real.log (1 + x) := by
    have h3 : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
    rw [h3] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hpos.le
  rwa [mul_comm (1 + x) (x / (1 + x)), div_mul_cancel₀ x hne] at hmul

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma G1 two-step packing (hydrogen pt1, turn 8): in a `C₄`-free graph
(encoded here by the common-neighbour uniqueness hypothesis `huniq`),
for every finset `I` of cardinality `t` and every `x ∉ I`, writing
`c x = |N(x) ∩ I|`, one has
`∑ x ∉ I, c x * (c x - 1) ≤ t * (t - 1)`.
Proof: both sides count ordered pairs `([x], u, v)` with `u ≠ v` in `I`
and `x` adjacent to both; uniqueness makes the map `(x, u, v) ↦ (u, v)`
injective into the off-diagonal of `I × I`. -/
theorem c4_free_p4_overlap
    (huniq : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (I : Finset V) :
    (∑ x ∈ Finset.univ \ I, (G.neighborFinset x ∩ I).card * ((G.neighborFinset x ∩ I).card - 1)) ≤
      I.card * (I.card - 1) := by
  classical
  have hcardS :
      ((Finset.univ \ I).sigma (fun x => (G.neighborFinset x ∩ I).offDiag)).card =
        ∑ x ∈ Finset.univ \ I, (G.neighborFinset x ∩ I).card * ((G.neighborFinset x ∩ I).card - 1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hle : ((Finset.univ \ I).sigma (fun x => (G.neighborFinset x ∩ I).offDiag)).card ≤
      (I.offDiag).card := by
    apply Finset.card_le_card_of_injOn (f := fun p : Σ _x : V, V × V => p.2)
    · intro p hp
      have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      rw [Finset.mem_offDiag] at hp2
      rw [Finset.mem_coe, Finset.mem_offDiag]
      exact ⟨(Finset.mem_inter.mp hp2.1).2, (Finset.mem_inter.mp hp2.2.1).2, hp2.2.2⟩
    · intro p hp q hq hpq
      have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
      rw [Finset.mem_offDiag] at hp2 hq2
      have hpq2 : p.2 = q.2 := hpq
      obtain ⟨w₁, x, y⟩ := p
      obtain ⟨w₂, x', y'⟩ := q
      simp only [Prod.mk.injEq] at hpq2
      obtain ⟨rfl, rfl⟩ := hpq2
      have hne : x ≠ y := hp2.2.2
      have hw : w₁ = w₂ := by
        apply huniq hne
        · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hp2.1).1).symm
        · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hp2.2.1).1).symm
        · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hq2.1).1).symm
        · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hq2.2.1).1).symm
      subst hw
      rfl
  rw [hcardS] at hle
  have hcard : (I.offDiag : Finset (V × V)).card = I.card * (I.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rwa [hcard] at hle


end Erdos159
