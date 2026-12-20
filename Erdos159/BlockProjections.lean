import Mathlib

open Finset Matrix

namespace Erdos159

/-- Block‑ averaging projection `P_perp` on `Fin q × Fin q`:
`(P_perp) u v = 1/q` if `u,v` lie in the same block, else `0`. -/
noncomputable def blockProj (q : ℕ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  fun u v => if u.1 = v.1 then (q : ℝ)⁻¹ else 0

/-- Projection `P_0 = 1 - P_perp` onto the zero‑block‑sum subspace `V₀`. -/
noncomputable def V0Proj (q : ℕ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  1 - blockProj q

theorem blockProj_mul_self {q : ℕ} (hq : 0 < q) :
    blockProj q * blockProj q = blockProj q := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  ext u v
  rw [Matrix.mul_apply]
  by_cases h : u.1 = v.1
  · have hsum : ∑ w : Fin q × Fin q, blockProj q u w * blockProj q w v =
        ∑ z : Fin q, (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u.1]
      · apply Finset.sum_congr rfl
        intro z _
        have e2 : u.1 = v.1 := h
        simp [blockProj, e2]
      · intro ℓ _ hℓ
        apply Finset.sum_eq_zero
        intro z _
        have : blockProj q u (ℓ, z) = 0 := by
          simp [blockProj, Ne.symm hℓ]
        rw [this, zero_mul]
      · simp
    rw [hsum]
    simp [blockProj, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hsum : ∑ w : Fin q × Fin q, blockProj q u w * blockProj q w v = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      by_cases hw : u.1 = w.1
      · have hw2 : w.1 ≠ v.1 := fun e => h (hw.trans e)
        simp [blockProj, hw, hw2]
      · simp [blockProj, hw]
    rw [hsum]
    simp [blockProj, h]

theorem V0Proj_mul_self {q : ℕ} (hq : 0 < q) :
    V0Proj q * V0Proj q = V0Proj q := by
  rw [V0Proj, sub_mul, mul_sub, mul_sub, Matrix.mul_one, Matrix.one_mul,
    blockProj_mul_self hq, Matrix.mul_one]
  abel

/-- If `R` has zero diagonal blocks and constant block row sums
(`= 2` off‑diagonal), then `R` commutes with `blockProj q`. -/
theorem mul_blockProj_comm {q : ℕ}
    (R : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ)
    (hdiag0 : ∀ i x y, R (i, x) (i, y) = 0)
    (hblockrow : ∀ i j (x : Fin q), i ≠ j → ∑ y, R (i, x) (j, y) = 2)
    (hsym : Rᵀ = R) :
    R * blockProj q = blockProj q * R := by
  classical
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- LHS: sum over the block of v ; RHS: sum over the block of u
  have key : ∀ (a b : Fin q × Fin q), (∑ w : Fin q × Fin q, R a w * blockProj q w b) =
      (q : ℝ)⁻¹ * (∑ y, R a (b.1, y)) := by
    intro a b
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b.1]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp [blockProj, mul_comm]
    · intro ℓ _ hℓ
      apply Finset.sum_eq_zero
      intro z _
      have : blockProj q (ℓ, z) b = 0 := by
        simp [blockProj, hℓ]
      rw [this, mul_zero]
    · simp
  have key2 : ∀ (a b : Fin q × Fin q), (∑ w : Fin q × Fin q, blockProj q a w * R w b) =
      (q : ℝ)⁻¹ * (∑ y, R (a.1, y) b) := by
    intro a b
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a.1]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp [blockProj]
    · intro ℓ _ hℓ
      apply Finset.sum_eq_zero
      intro z _
      have : blockProj q a (ℓ, z) = 0 := by
        simp [blockProj, Ne.symm hℓ]
      rw [this, zero_mul]
    · simp
  rw [key, key2]
  have hcol : ∀ (i j : Fin q) (y : Fin q), i ≠ j → ∑ x, R (i, x) (j, y) = 2 := by
    intro i j y hij
    have e : ∀ x : Fin q, R (i, x) (j, y) = R (j, y) (i, x) := by
      intro x
      have h := congrFun (congrFun hsym (j, y)) (i, x)
      simpa [Matrix.transpose_apply] using h
    rw [Finset.sum_congr rfl (fun x _ => e x)]
    exact hblockrow j i y (Ne.symm hij)
  by_cases huv : u.1 = v.1
  · have e1 : (∑ y, R u (v.1, y)) = 0 := by
      have : ∀ y : Fin q, R u (v.1, y) = 0 := by
        intro y
        obtain ⟨iu, xu⟩ := u
        obtain ⟨iv, yv⟩ := v
        subst huv
        exact hdiag0 iu xu y
      simp [this]
    have e2 : (∑ y, R (u.1, y) v) = 0 := by
      have : ∀ y : Fin q, R (u.1, y) v = 0 := by
        intro y
        obtain ⟨iu, xu⟩ := u
        obtain ⟨iv, yv⟩ := v
        subst huv
        exact hdiag0 iu y yv
      simp [this]
    rw [e1, e2]
  · have e1 : (∑ y, R u (v.1, y)) = 2 := hblockrow u.1 v.1 u.2 huv
    have e2 : (∑ y, R (u.1, y) v) = 2 := hcol u.1 v.1 v.2 huv
    rw [e1, e2]

/-- Trace identity, first part (Theorem 3): `Tr(P₀ R P₀) = 0` under the
block hypotheses of `mul_blockProj_comm` plus zero diagonal of `R`. -/
theorem trace_V0Proj_mul_zero {q : ℕ} (hq : 0 < q)
    (R : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ)
    (hdiag0 : ∀ i x y, R (i, x) (i, y) = 0)
    (hblockrow : ∀ i j (x : Fin q), i ≠ j → ∑ y, R (i, x) (j, y) = 2)
    (hsym : Rᵀ = R) :
    (V0Proj q * R * V0Proj q).trace = 0 := by
  classical
  have hcomm : R * V0Proj q = V0Proj q * R := by
    have hc := mul_blockProj_comm R hdiag0 hblockrow hsym
    rw [V0Proj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
  have heq : V0Proj q * R * V0Proj q = R * V0Proj q := by
    calc V0Proj q * R * V0Proj q = R * V0Proj q * V0Proj q := by rw [← hcomm]
      _ = R * V0Proj q := by rw [Matrix.mul_assoc, V0Proj_mul_self hq]
  rw [heq, V0Proj, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have htrR : R.trace = 0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro u _
    obtain ⟨i, x⟩ := u
    exact hdiag0 i x x
  have htrRP : (R * blockProj q).trace = 0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    obtain ⟨i, x⟩ := u
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro ℓ _
    by_cases hℓ : ℓ = i
    · apply Finset.sum_eq_zero
      intro z _
      rw [← hℓ, hdiag0 ℓ x z, zero_mul]
    · apply Finset.sum_eq_zero
      intro z _
      have : blockProj q (ℓ, z) (i, x) = 0 := by
        simp [blockProj, hℓ]
      rw [this, mul_zero]
  rw [htrR, htrRP, sub_zero]

/-- Trace identity, second part (Theorem 3): `Tr((P₀ R P₀)²) = 2q(q-1)(q-2)`,
under the block hypotheses of `mul_blockProj_comm` plus `{0,1}` entries. -/
theorem trace_V0Proj_mul_sq {q : ℕ} (hq : 0 < q)
    (R : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ)
    (hdiag0 : ∀ i x y, R (i, x) (i, y) = 0)
    (hblockrow : ∀ i j (x : Fin q), i ≠ j → ∑ y, R (i, x) (j, y) = 2)
    (hsym : Rᵀ = R)
    (h01 : ∀ u v, R u v = 0 ∨ R u v = 1) :
    ((V0Proj q * R * V0Proj q) ^ 2).trace = 2 * (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  have hcomm : R * V0Proj q = V0Proj q * R := by
    have hc := mul_blockProj_comm R hdiag0 hblockrow hsym
    rw [V0Proj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
  have heq : V0Proj q * R * V0Proj q = R * V0Proj q := by
    calc V0Proj q * R * V0Proj q = R * V0Proj q * V0Proj q := by rw [← hcomm]
      _ = R * V0Proj q := by rw [Matrix.mul_assoc, V0Proj_mul_self hq]
  have heq2 : (V0Proj q * R * V0Proj q) ^ 2 = R ^ 2 * V0Proj q := by
    have hcomm' : V0Proj q * R = R * V0Proj q := hcomm.symm
    calc (V0Proj q * R * V0Proj q) ^ 2
        = (R * V0Proj q) * (R * V0Proj q) := by rw [pow_two, heq]
      _ = R * (V0Proj q * R) * V0Proj q := by simp only [Matrix.mul_assoc]
      _ = R * (R * V0Proj q) * V0Proj q := by rw [hcomm']
      _ = (R * R) * (V0Proj q * V0Proj q) := by simp only [Matrix.mul_assoc]
      _ = R ^ 2 * V0Proj q := by rw [V0Proj_mul_self hq, pow_two]
  -- block column sums (from symmetry + block row sums)
  have hcol : ∀ (i j : Fin q) (y : Fin q), i ≠ j → ∑ x, R (i, x) (j, y) = 2 := by
    intro i j y hij
    have e : ∀ x : Fin q, R (i, x) (j, y) = R (j, y) (i, x) := by
      intro x
      have h := congrFun (congrFun hsym (j, y)) (i, x)
      simpa [Matrix.transpose_apply] using h
    rw [Finset.sum_congr rfl (fun x _ => e x)]
    exact hblockrow j i y (Ne.symm hij)
  -- total row sum of every row
  have hrowsum : ∀ u : Fin q × Fin q, ∑ v, R u v = 2 * ((q : ℝ) - 1) := by
    intro u
    obtain ⟨i, x⟩ := u
    rw [Fintype.sum_prod_type]
    have hterm : ∀ j : Fin q, (∑ y, R (i, x) (j, y)) = if j = i then 0 else 2 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [hdiag0]
      · simp only [hj, ite_false]
        exact hblockrow i j x (Ne.symm hj)
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    have hsplit : (∑ j : Fin q, (if j = i then (0 : ℝ) else 2)) =
        ∑ j ∈ Finset.univ.erase i, (2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_erase] at hj
        simp [hj.1]
      · intro j _ hj
        rw [Finset.mem_erase] at hj
        simp at hj
        simp [hj]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_sub hq]
    push_cast
    ring
  -- Tr(R²) via entries in {0,1}
  have htrR2 : (R ^ 2).trace = 2 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) := by
    rw [pow_two, Matrix.trace]
    have step1 : ∀ u : Fin q × Fin q, (R * R).diag u = ∑ v, R u v := by
      intro u
      rw [Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro v _
      have esymm : R v u = R u v := by
        have h := congrFun (congrFun hsym v) u
        simpa [Matrix.transpose_apply] using h.symm
      rw [esymm]
      rcases h01 u v with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun u _ => step1 u)]
    simp_rw [hrowsum]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    ring
  -- Tr(R² P_perp) = 4q(q-1), computed row by row
  have htrR2P : (R ^ 2 * blockProj q).trace = 4 * (q : ℝ) * ((q : ℝ) - 1) := by
    have hrowblock : ∀ (j : Fin q) (y : Fin q) (i : Fin q),
        (∑ z : Fin q, R (j, y) (i, z)) = if j = i then 0 else 2 := by
      intro j y i
      by_cases hj : j = i
      · subst hj
        simp [hdiag0]
      · simp only [hj, ite_false]
        exact hblockrow j i y hj
    have step : ∀ u : Fin q × Fin q, (R ^ 2 * blockProj q).diag u =
        (q : ℝ)⁻¹ * (4 * ((q : ℝ) - 1)) := by
      intro u
      obtain ⟨i, x⟩ := u
      rw [Matrix.diag_apply, pow_two, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · have e : ∀ z : Fin q, (R * R) (i, x) (i, z) * blockProj q (i, z) (i, x) =
            (q : ℝ)⁻¹ * (∑ w : Fin q × Fin q, R (i, x) w * R w (i, z)) := by
          intro z
          rw [Matrix.mul_apply]
          simp [blockProj, Finset.mul_sum, mul_comm]
        rw [Finset.sum_congr rfl (fun z _ => e z), ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        have e2 : ∀ j y, (∑ z : Fin q, R (i, x) (j, y) * R (j, y) (i, z)) =
            R (i, x) (j, y) * (if j = i then 0 else 2) := by
          intro j y
          rw [← Finset.mul_sum, hrowblock j y i]
        rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => e2 j y))]
        have e3 : ∀ j : Fin q, (∑ y : Fin q, R (i, x) (j, y) * (if j = i then (0 : ℝ) else 2)) =
            if j = i then 0 else 4 := by
          intro j
          by_cases hj : j = i
          · subst hj
            simp
          · simp only [hj, ite_false]
            rw [← Finset.sum_mul, hblockrow i j x (Ne.symm hj)]
            norm_num
        rw [Finset.sum_congr rfl (fun j _ => e3 j)]
        have hsplit : (∑ j : Fin q, (if j = i then (0 : ℝ) else 4)) =
            ∑ j ∈ Finset.univ.erase i, (4 : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_erase] at hj
            simp [hj.1]
          · intro j _ hj
            rw [Finset.mem_erase] at hj
            simp at hj
            simp [hj]
        rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
        rw [Nat.cast_sub hq]
        push_cast
        ring
      · intro ℓ _ hℓ
        apply Finset.sum_eq_zero
        intro z _
        have h0 : blockProj q (ℓ, z) (i, x) = 0 := by
          simp [blockProj, hℓ]
        rw [h0, mul_zero]
      · simp
    rw [Matrix.trace, Finset.sum_congr rfl (fun u _ => step u)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  rw [heq2, V0Proj, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htrR2, htrR2P]
  ring


end Erdos159
