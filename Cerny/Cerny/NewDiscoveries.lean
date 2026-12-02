import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Cerny.Defs
import Cerny.Reduction
import Cerny.BalancedPermutations
import Cerny.AmortizedBalanced
import Cerny.UniversalBalanced
import Cerny.BalancedFamilies
import Cerny.PreimageOrbitGrowth

/-!
# New Discoveries (2–5): Optimal `F_{2p}`, Prime-Power Gap-Filling, Orbit-Average & `lengthSpan`

This module formalizes four general theorems:
1. **Discovery 2 (`allCoeffsPos_polyF2p`, `phi2p_high_dim_balanced_cerny`)**:
   For every odd prime `p`, `F_{2p}(X) = Φ_{2p}(X) * (3 Φ_p(X) - 1 - X^{p-1})` has degree `2p - 2`
   and strictly positive coefficients (`∈ {1, 2}`), closing `K₀' ⊆ V_{2p}` with `dim ≥ 2p - 2`
   for ALL `n ≥ 1`.
2. **Discovery 3 (`allCoeffsPos_mul_cyclotomic_prime_pow`)**:
   **Gap-Filling Lemma**: if `F` has `AllCoeffsPos` of degree `g` and `q` is prime with
   `q^(k - 1) ≤ g + 1` (`k ≥ 1`), then `F * Φ_{q^k}` has `AllCoeffsPos` of degree `g + φ(q^k)`.
3. **Discovery 4 (`orbit_avg_atom_ineq`)**:
   **Orbit-Average Principle on Atoms**: if `a` fixes `A₀` and cyclically permutes `r` atoms
   `P₀, ..., P_{r-1}`, then summing the `r` inequalities for `w, wa, ..., wa^{r-1}` gives
   `(r * b₀ - k) * z ≤ 0`, replacing `PureSign` in 15 lines.
4. **Discovery 5 (`mem_perp_lengthSpan_of_nonneg`)**:
   General `lengthSpan` membership for any nonneg annihilator `c : Fin (D + 1) → ℚ` with `c 0 > 0`.
-/

namespace Cerny.NewDiscoveries

open Polynomial BalancedPermutations Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies Cerny.PreimageOrbitGrowth

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℚ n) f s

/-! ### Discovery 2: Optimal `AllCoeffsPos` Polynomial `F_{2p}(X)` of Degree `2p - 2` -/

section OptimalF2p

/-- Explicit `AllCoeffsPos` polynomial of degree `2p - 2` divisible by `Φ_{2p}(X)`:
`F_{2p}(X) = ∑_{j=0}^{2p-2} X^j + ∑_{k=0, k ≠ (p-1)/2}^{p-1} X^{2k}`. -/
noncomputable def polyF2p (p : ℕ) : Polynomial ℚ :=
  (∑ j ∈ Finset.range (2 * p - 1), (X : Polynomial ℚ) ^ j) +
  (∑ k ∈ (Finset.range p).erase ((p - 1) / 2), (X : Polynomial ℚ) ^ (2 * k))

/-- Algebraic factorization: `polyF2p p = Φ_{2p}(X) * (3 Φ_p(X) - 1 - X^{p-1})` for odd prime `p`. -/
lemma polyF2p_eq_cyclotomic_mul {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    polyF2p p = Polynomial.cyclotomic (2 * p) ℚ *
      (3 * Polynomial.cyclotomic p ℚ - 1 - (X : Polynomial ℚ) ^ (p - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd_p : Odd p := hp.odd_of_ne_two hodd
  obtain ⟨m, rfl⟩ := hodd_p
  have hm1 : 1 ≤ m := by omega
  haveI : Fact (Nat.Prime (2 * m + 1)) := ⟨hp⟩
  have hphi_p : Polynomial.cyclotomic (2 * m + 1) ℚ =
      ∑ j ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ j :=
    Polynomial.cyclotomic_prime ℚ (2 * m + 1)
  have hprod : Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ * Polynomial.cyclotomic (2 * m + 1) ℚ =
      ∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k) := by
    have hmul : (X ^ 2 - 1 : Polynomial ℚ) *
        (Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ * Polynomial.cyclotomic (2 * m + 1) ℚ) =
        (X ^ 2 - 1 : Polynomial ℚ) * (∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k)) := by
      have hgeom : (X ^ 2 - 1 : Polynomial ℚ) *
          (∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k)) =
          X ^ (2 * (2 * m + 1)) - 1 := by
        have h := geom_sum_mul (X ^ 2 : Polynomial ℚ) (2 * m + 1)
        rw [mul_comm] at h
        have hrew : (∑ i ∈ Finset.range (2 * m + 1), ((X : Polynomial ℚ) ^ 2) ^ i) =
            ∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k) := by
          apply Finset.sum_congr rfl; intro k _; rw [← pow_mul]
        rw [hrew, ← pow_mul] at h
        exact h
      rw [hgeom]
      have hdivs : Nat.divisors (2 * (2 * m + 1)) = {1, 2, 2 * m + 1, 2 * (2 * m + 1)} := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, _⟩
          obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
          rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
          rcases (Nat.dvd_prime hp).mp hd₂ with rfl | rfl <;>
          simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨one_dvd _, by omega⟩
          · exact ⟨dvd_mul_right 2 _, by omega⟩
          · exact ⟨dvd_mul_left _ 2, by omega⟩
          · exact ⟨dvd_refl _, by omega⟩
      have hcyc := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * (2 * m + 1) by omega) ℚ
      rw [hdivs] at hcyc
      have hne12 : (1 : ℕ) ∉ ({2, 2 * m + 1, 2 * (2 * m + 1)} : Finset ℕ) := by simp; omega
      have hne2p : (2 : ℕ) ∉ ({2 * m + 1, 2 * (2 * m + 1)} : Finset ℕ) := by simp; omega
      have hnep : (2 * m + 1 : ℕ) ∉ ({2 * (2 * m + 1)} : Finset ℕ) := by simp
      rw [Finset.prod_insert hne12, Finset.prod_insert hne2p, Finset.prod_insert hnep,
        Finset.prod_singleton, Polynomial.cyclotomic_one, Polynomial.cyclotomic_two] at hcyc
      have hsq : (X ^ 2 - 1 : Polynomial ℚ) = (X - 1) * (X + 1) := by ring
      rw [← hcyc, hsq]; ring
    have hne : (X ^ 2 - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      have h := congrArg (fun P => P.coeff 2) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at h
    exact mul_left_cancel₀ hne hmul
  -- Also prove `Φ_{2p}(X) = ∑_{j=0}^{p-1} (-1)^j X^j` by multiplying by `X + 1`
  have hphi_2p : Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ =
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j • (X : Polynomial ℚ) ^ j := by
    have hmul : (X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ =
        (X + 1 : Polynomial ℚ) *
          (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j • (X : Polynomial ℚ) ^ j) := by
      have hlhs : (X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ =
          X ^ (2 * m + 1) + 1 := by
        have h1 : (X - 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * m + 1) ℚ =
            X ^ (2 * m + 1) - 1 := by
          rw [hphi_p, mul_comm]; exact geom_sum_mul X (2 * m + 1)
        have h2 : (X ^ (2 * m + 1) - 1 : Polynomial ℚ) *
            ((X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ) =
            (X ^ (2 * m + 1) - 1 : Polynomial ℚ) * (X ^ (2 * m + 1) + 1) := by
          have h3 : (X ^ 2 - 1 : Polynomial ℚ) *
              (∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k)) =
              X ^ (2 * (2 * m + 1)) - 1 := by
            have h := geom_sum_mul (X ^ 2 : Polynomial ℚ) (2 * m + 1)
            rw [mul_comm] at h
            have hrew : (∑ i ∈ Finset.range (2 * m + 1), ((X : Polynomial ℚ) ^ 2) ^ i) =
                ∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k) := by
              apply Finset.sum_congr rfl; intro k _; rw [← pow_mul]
            rw [hrew, ← pow_mul] at h; exact h
          calc (X ^ (2 * m + 1) - 1 : Polynomial ℚ) *
                ((X + 1 : Polynomial ℚ) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ)
              = ((X - 1) * Polynomial.cyclotomic (2 * m + 1) ℚ) *
                ((X + 1) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ) := by rw [h1]
            _ = (X ^ 2 - 1) *
                (Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ * Polynomial.cyclotomic (2 * m + 1) ℚ) := by ring
            _ = (X ^ 2 - 1) * ∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k) := by rw [hprod]
            _ = X ^ (2 * (2 * m + 1)) - 1 := h3
            _ = (X ^ (2 * m + 1) - 1) * (X ^ (2 * m + 1) + 1) := by
                rw [show 2 * (2 * m + 1) = (2 * m + 1) + (2 * m + 1) by omega, pow_add]; ring
        have hne_p : (X ^ (2 * m + 1) - 1 : Polynomial ℚ) ≠ 0 := by
          intro h0
          have h := congrArg (fun P => P.coeff (2 * m + 1)) h0
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show 2 * m + 1 ≠ 0 by omega] at h
        exact mul_left_cancel₀ hne_p h2
      have hrhs : (X + 1 : Polynomial ℚ) *
          (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j • (X : Polynomial ℚ) ^ j) =
          X ^ (2 * m + 1) + 1 := by
        have h := geom_sum_mul (-X : Polynomial ℚ) (2 * m + 1)
        have hrew : (∑ i ∈ Finset.range (2 * m + 1), (-X : Polynomial ℚ) ^ i) =
            ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j • (X : Polynomial ℚ) ^ j := by
          apply Finset.sum_congr rfl; intro j _
          rw [neg_eq_neg_one_mul, mul_pow, Polynomial.smul_eq_C_mul]
          simp [Polynomial.C_pow]
        have hpow : (-X : Polynomial ℚ) ^ (2 * m + 1) = -(X ^ (2 * m + 1)) := by
          rw [Odd.neg_pow ⟨m, rfl⟩]
        rw [hrew, hpow] at h
        linear_combination -h
      rw [hlhs, hrhs]
    have hne : (X + 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      have h := congrArg (fun P => P.coeff 1) h0
      norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at h
    exact mul_left_cancel₀ hne hmul
  -- Compare coefficients at every degree `n`
  ext n
  have hrhs : Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ *
      (3 * Polynomial.cyclotomic (2 * m + 1) ℚ - 1 - X ^ (2 * m + 1 - 1)) =
      3 * (∑ k ∈ Finset.range (2 * m + 1), (X : Polynomial ℚ) ^ (2 * k)) -
      Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ -
      X ^ (2 * m) * Polynomial.cyclotomic (2 * (2 * m + 1)) ℚ := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega, ← hprod]; ring
  rw [hrhs, hphi_2p, polyF2p]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
    Polynomial.coeff_ofNat_mul, coeff_finset_sum, Polynomial.coeff_X_pow,
    Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow_mul']
  have hsum_even : ∀ S : Finset ℕ,
      (∑ k ∈ S, if n = 2 * k then (1 : ℚ) else 0) = if n % 2 = 0 ∧ n / 2 ∈ S then 1 else 0 := by
    intro S
    by_cases hn : n % 2 = 0 ∧ n / 2 ∈ S
    · rw [if_pos hn, Finset.sum_eq_single (n / 2)]
      · rw [if_pos (by omega)]
      · intro k _ hkne; rw [if_neg (by omega)]
      · intro hnot; exact absurd hn.2 hnot
    · rw [if_neg hn]; apply Finset.sum_eq_zero; intro k hk
      rw [if_neg]; intro heq; exact hn ⟨by omega, by rwa [show n / 2 = k by omega]⟩
  have hsum_id : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, if n = j then (1 : ℚ) else 0) = if n < N then 1 else 0 := by
    intro N
    by_cases hn : n < N
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro j _ hj; rw [if_neg (Ne.symm hj)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]; apply Finset.sum_eq_zero; intro j hj
      rw [if_neg]; have := Finset.mem_range.mp hj; omega
  have hsum_alt : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * if n = j then 1 else 0) =
      if n < N then (-1 : ℚ) ^ n else 0 := by
    intro N
    by_cases hn : n < N
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]; apply Finset.sum_eq_zero; intro j hj
      have := Finset.mem_range.mp hj; simp [show n ≠ j by omega]
  rw [hsum_id, hsum_even, hsum_even, hsum_alt]
  have hsum_shift :
      (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j * if n - 2 * m = j then 1 else 0) =
      if n - 2 * m < 2 * m + 1 then (-1 : ℚ) ^ (n - 2 * m) else 0 := by
    by_cases hn : n - 2 * m < 2 * m + 1
    · rw [if_pos hn, Finset.sum_eq_single (n - 2 * m)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]; apply Finset.sum_eq_zero; intro j hj
      have := Finset.mem_range.mp hj; simp [show n - 2 * m ≠ j by omega]
  rw [hsum_shift]
  have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hhalf]
  by_cases hpar : n % 2 = 0
  · have hneg1 : (-1 : ℚ) ^ n = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      simp [pow_mul]
    have hneg2 : 2 * m ≤ n → (-1 : ℚ) ^ (n - 2 * m) = 1 := by
      intro hge
      obtain ⟨k, hk⟩ : ∃ k, n - 2 * m = 2 * k := ⟨(n - 2 * m) / 2, by omega⟩
      rw [hk]; simp [pow_mul]
    by_cases hlt2m : n < 2 * m
    · rw [if_pos (by omega), if_pos ⟨hpar, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩,
        if_pos ⟨hpar, Finset.mem_range.mpr (by omega)⟩, if_pos (by omega), if_neg (by omega), hneg1]
      ring
    · by_cases heq2m : n = 2 * m
      · subst heq2m
        rw [if_pos (by omega), if_neg (by simp [Finset.mem_erase]),
          if_pos ⟨by omega, Finset.mem_range.mpr (by omega)⟩, if_pos (by omega),
          if_pos (le_refl _), if_pos (by omega), hneg1, hneg2 (le_refl _)]
        ring
      · by_cases hlt4m : n < 2 * (2 * m + 1) - 1
        · rw [if_pos hlt4m, if_pos ⟨hpar, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩,
            if_pos ⟨hpar, Finset.mem_range.mpr (by omega)⟩, if_neg (by omega),
            if_pos (by omega), if_pos (by omega), hneg2 (by omega)]
          ring
        · rw [if_neg hlt4m, if_neg (by intro ⟨_, h⟩; have := Finset.mem_range.mp (Finset.mem_of_mem_erase h); omega),
            if_neg (by intro ⟨_, h⟩; have := Finset.mem_range.mp h; omega), if_neg (by omega),
            if_pos (by omega), if_neg (by omega)]
          ring
  · have hneg1 : (-1 : ℚ) ^ n = -1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      simp [pow_succ, pow_mul]
    have hneg2 : 2 * m ≤ n → (-1 : ℚ) ^ (n - 2 * m) = -1 := by
      intro hge
      obtain ⟨k, hk⟩ : ∃ k, n - 2 * m = 2 * k + 1 := ⟨(n - 2 * m) / 2, by omega⟩
      rw [hk]; simp [pow_succ, pow_mul]
    by_cases hlt2m : n < 2 * m
    · rw [if_pos (by omega), if_neg (by tauto), if_neg (by tauto),
        if_pos (by omega), if_neg (by omega), hneg1]
      ring
    · by_cases hlt4m : n < 2 * (2 * m + 1) - 1
      · rw [if_pos hlt4m, if_neg (by tauto), if_neg (by tauto),
          if_neg (by omega), if_pos (by omega), if_pos (by omega), hneg2 (by omega)]
        ring
      · rw [if_neg hlt4m, if_neg (by tauto), if_neg (by tauto),
          if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        ring

lemma natDegree_polyF2p {p : ℕ} (hp3 : 3 ≤ p) : (polyF2p p).natDegree = 2 * p - 2 := by
  have hcoeff_top : (polyF2p p).coeff (2 * p - 2) ≠ 0 := by
    rw [polyF2p, Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
    have h1 : (∑ j ∈ Finset.range (2 * p - 1), ((X : Polynomial ℚ) ^ j).coeff (2 * p - 2)) = 1 := by
      rw [Finset.sum_eq_single (2 * p - 2)]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_X_pow, Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have h2 : 0 ≤ ∑ k ∈ (Finset.range p).erase ((p - 1) / 2),
        ((X : Polynomial ℚ) ^ (2 * k)).coeff (2 * p - 2) := by
      apply Finset.sum_nonneg; intro k _
      rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
    linarith
  have hle : (polyF2p p).natDegree ≤ 2 * p - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [polyF2p, Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
    have h1 : (∑ j ∈ Finset.range (2 * p - 1), ((X : Polynomial ℚ) ^ j).coeff N) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have := Finset.mem_range.mp hj
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    have h2 : (∑ k ∈ (Finset.range p).erase ((p - 1) / 2),
        ((X : Polynomial ℚ) ^ (2 * k)).coeff N) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    linarith
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_top)

lemma allCoeffsPos_polyF2p {p : ℕ} (hp3 : 3 ≤ p) : AllCoeffsPos (polyF2p p) := by
  have hdeg := natDegree_polyF2p hp3
  have hne : polyF2p p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine ⟨hne, fun k hk => ?_⟩
  rw [hdeg] at hk
  rw [polyF2p, Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
  have h1 : (∑ j ∈ Finset.range (2 * p - 1), ((X : Polynomial ℚ) ^ j).coeff k) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Polynomial.coeff_X_pow, Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h2 : 0 ≤ ∑ j ∈ (Finset.range p).erase ((p - 1) / 2),
      ((X : Polynomial ℚ) ^ (2 * j)).coeff k := by
    apply Finset.sum_nonneg; intro j _
    rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  linarith

/-- **Discovery 2 Theorem**: For ANY odd prime `p`, if `K₀'` is annihilated by `Φ_{2p}(R[a])`
and `dim K₀' ≥ 2p - 2` (multiplicity `≥ 2`), then Černý's bound holds for ALL `n ≥ 1`! -/
theorem phi2p_high_dim_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2)
    (hann : ∀ x ∈ K₀' A a, Polynomial.aeval (R A [a]) (Polynomial.cyclotomic (2 * p) ℚ) x = 0)
    (hdim : 2 * p - 2 ≤ Module.finrank ℚ (K₀' A a)) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  apply cerny_of_allCoeffsPos_annihilator A hsync a hbij (polyF2p p)
    (allCoeffsPos_polyF2p hp3) (by rw [natDegree_polyF2p hp3]; omega)
  · intro x hx
    rw [polyF2p_eq_cyclotomic_mul hp hodd, mul_comm, map_mul]
    change (Polynomial.aeval (R A [a]) (3 * Polynomial.cyclotomic p ℚ - 1 - X ^ (p - 1)))
      ((Polynomial.aeval (R A [a]) (Polynomial.cyclotomic (2 * p) ℚ)) x) = 0
    rw [hann x hx, map_zero]
  · rw [natDegree_polyF2p hp3]; exact hdim

end OptimalF2p

/-! ### Discovery 3: Gap-Filling Lemma for Prime-Power Cyclotomic Supports -/

section GapFilling

/-- **Gap-Filling Lemma**: If `F` has `AllCoeffsPos` of degree `g`, `q` is prime, `k ≥ 1`, and
the step `s = q^(k - 1) ≤ g + 1`, then `F * Φ_{q^k}` has `AllCoeffsPos`! -/
theorem allCoeffsPos_mul_cyclotomic_prime_pow {F : Polynomial ℚ} (hF : AllCoeffsPos F)
    {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (hgap : q ^ (k - 1) ≤ F.natDegree + 1) :
    AllCoeffsPos (F * Polynomial.cyclotomic (q ^ k) ℚ) := by
  have hcyc_ne : Polynomial.cyclotomic (q ^ k) ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero _ _
  have hne : F * Polynomial.cyclotomic (q ^ k) ℚ ≠ 0 := mul_ne_zero hF.1 hcyc_ne
  have hgeom : Polynomial.cyclotomic (q ^ k) ℚ =
      ∑ t ∈ Finset.range q, (X : Polynomial ℚ) ^ (t * q ^ (k - 1)) := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := k - 1) hq
    rw [show k - 1 + 1 = k by omega] at h
    rw [h]; apply Finset.sum_congr rfl; intro t _; rw [← pow_mul, mul_comm]
  have hdeg_cyc : (Polynomial.cyclotomic (q ^ k) ℚ).natDegree = (q - 1) * q ^ (k - 1) := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hq (by omega)]
    ring
  refine ⟨hne, fun m hm => ?_⟩
  rw [Polynomial.natDegree_mul hF.1 hcyc_ne, hdeg_cyc] at hm
  rw [hgeom, Finset.mul_sum, coeff_finset_sum]
  set s := q ^ (k - 1)
  have hs_pos : 0 < s := pow_pos hq.pos _
  let t₀ := min (q - 1) (m / s)
  have ht₀_mem : t₀ ∈ Finset.range q := by
    rw [Finset.mem_range]; have := hq.two_le; omega
  have ht₀_le : t₀ * s ≤ m := by
    have h1 : t₀ ≤ m / s := min_le_right _ _
    calc t₀ * s ≤ (m / s) * s := Nat.mul_le_mul_right s h1
      _ ≤ m := Nat.div_mul_le_self m s
  have hm_le : m - t₀ * s ≤ F.natDegree := by
    by_cases hcase : m / s ≤ q - 1
    · have ht₀_eq : t₀ = m / s := min_eq_right hcase
      rw [ht₀_eq]
      have hmod : m - (m / s) * s = m % s := by
        have := Nat.div_add_mod m s; rw [mul_comm] at this; omega
      have hlt : m % s < s := Nat.mod_lt m hs_pos
      omega
    · have ht₀_eq : t₀ = q - 1 := min_eq_left (by omega)
      rw [ht₀_eq]; omega
  have hterm_pos : 0 < (F * (X : Polynomial ℚ) ^ (t₀ * s)).coeff m := by
    rw [Polynomial.coeff_mul_X_pow', if_pos ht₀_le]
    exact hF.2 (m - t₀ * s) hm_le
  have hnonneg : ∀ t ∈ Finset.range q, 0 ≤ (F * (X : Polynomial ℚ) ^ (t * s)).coeff m := by
    intro t _
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · by_cases hle' : m - t * s ≤ F.natDegree
      · exact le_of_lt (hF.2 (m - t * s) hle')
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · exact le_refl 0
  have hsp := Finset.add_sum_erase (Finset.range q)
    (fun t => (F * (X : Polynomial ℚ) ^ (t * s)).coeff m) ht₀_mem
  have hrest : 0 ≤ ∑ t ∈ (Finset.range q).erase t₀, (F * (X : Polynomial ℚ) ^ (t * s)).coeff m :=
    Finset.sum_nonneg fun t ht => hnonneg t (Finset.mem_of_mem_erase ht)
  linarith

end GapFilling

/-! ### Discovery 4: Orbit-Average Principle on Atoms `(r * b₀ - k) * z ≤ 0` -/

section OrbitAverage

/-- **Discovery 4 (Orbit-Average Principle on Atoms)**:
If a subset `S` has weight `b₀ * z + ∑_{i ∈ I} x_i` on a fixed atom `A₀` and a subset `I ⊆ Fin r`
of `k = |I|` cyclically permuted atoms `P₀, ..., P_{r-1}` (with `z + ∑_i x_i = 0`), and every
cyclic shift `j : Fin r` satisfies `b₀ * z + ∑_{i ∈ I} x_{(i + j) mod r} ≤ 0`, then
`(r * b₀ - k) * z ≤ 0`! -/
theorem orbit_avg_atom_ineq {r : ℕ} (hr : 1 ≤ r) (b₀ : ℚ) (z : ℚ) (x : Fin r → ℚ)
    (I : Finset (Fin r))
    (hsum0 : z + ∑ i : Fin r, x i = 0)
    (hshift : ∀ j : Fin r,
      b₀ * z + ∑ i ∈ I, x ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩ ≤ 0) :
    ((r : ℚ) * b₀ - (I.card : ℚ)) * z ≤ 0 := by
  have htot : ∑ j : Fin r, (b₀ * z + ∑ i ∈ I, x ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩) ≤ 0 :=
    Finset.sum_nonpos fun j _ => hshift j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_comm] at htot
  have hinner : ∀ i : Fin r,
      (∑ j : Fin r, x ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩) = ∑ t : Fin r, x t := by
    intro i
    let e : Fin r ≃ Fin r :=
      { toFun := fun j => ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩
        invFun := fun t => ⟨(t.1 + r - i.1) % r, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => by
          ext; dsimp
          have hi := i.2; have hj := j.2
          by_cases h : i.1 + j.1 < r
          · rw [Nat.mod_eq_of_lt h, show i.1 + j.1 + r - i.1 = j.1 + r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have hmod : (i.1 + j.1) % r = i.1 + j.1 - r := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show i.1 + j.1 - r + r - i.1 = j.1 by omega, Nat.mod_eq_of_lt hj]
        right_inv := fun t => by
          ext; dsimp
          have hi := i.2; have ht := t.2
          by_cases h : t.1 + r - i.1 < r
          · rw [Nat.mod_eq_of_lt h, show i.1 + (t.1 + r - i.1) = t.1 + r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · have hmod : (t.1 + r - i.1) % r = t.1 + r - i.1 - r := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show i.1 + (t.1 + r - i.1 - r) = t.1 by omega, Nat.mod_eq_of_lt ht] }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hsum_I : (∑ i ∈ I, ∑ j : Fin r, x ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩) =
      (I.card : ℚ) * (-z) := by
    have : ∀ i ∈ I, (∑ j : Fin r, x ⟨(i.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩) = -z := by
      intro i _; rw [hinner i]; linarith
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_I] at htot
  linarith

end OrbitAverage

/-! ### Discovery 5: General `mem_perp_lengthSpan_of_nonneg` -/

section LengthSpanGeneral

/-- **Discovery 5**: For ANY nonneg annihilator `c : Fin (D + 1) → ℚ` with `c 0 > 0` on `K₀'`,
if `S` does not extend in length `≤ L + D`, then `indQ S ∈ perpSubspace (lengthSpan A L)`. -/
theorem mem_perp_lengthSpan_of_nonneg {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (a : α) (hbij : Function.Bijective (fun q => A.step q a))
    (D L : ℕ) (c : Fin (D + 1) → ℚ)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hc0 : 0 < c 0)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    {S : Finset Q}
    (hnoext : ¬∃ w : List α, w.length ≤ L + D ∧ S.card < (A.preimage S w).card) :
    indQ S ∈ perpSubspace (lengthSpan A L) := by
  classical
  have hword : ∀ m : ℕ, m ≤ L → ∀ w : List α, w.length = m → (A.preimage S w).card = S.card := by
    intro m
    induction m with
    | zero =>
      intro _ w hw
      rw [List.eq_nil_of_length_eq_zero hw, Aut.preimage_nil]
    | succ m ih =>
      intro hm w hw
      cases w with
      | nil => simp at hw
      | cons σ u =>
        have hu_len : u.length = m := by simp at hw; omega
        by_cases hσ : σ = a
        · subst σ
          have hρ := ρ_cons_a_of_bij A hbij u
          have h1 := sum_ρ_subset A (a :: u) S
          have h2 := sum_ρ_subset A u S
          rw [hρ, h2, ih (by omega) u hu_len, sub_self] at h1
          exact Nat.cast_injective (sub_eq_zero.mp h1.symm)
        · have hu_eq : (A.preimage S u).card = S.card := ih (by omega) u hu_len
          have hle : ∀ j : Fin (D + 1),
              (A.preimage S (σ :: List.replicate j.1 a ++ u)).card ≤ S.card := by
            intro j
            by_contra hgt
            have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
            exact hnoext ⟨σ :: List.replicate j.1 a ++ u, by simp; omega, by omega⟩
          have hmem : ρ A [σ] ∈ K₀' A a := ρ_single_mem_K₀' A hbij σ
          have h0 := congrArg (R A u) (hann (ρ A [σ]) hmem)
          rw [map_sum, map_zero] at h0
          have hR_eval : ∀ j : Fin (D + 1),
              ∑ q ∈ S, R A u (R A (List.replicate j.1 a) (ρ A [σ])) q =
              ((A.preimage S (σ :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ) := by
            intro j
            rw [ρ_append_replicate_a A hbij]
            have hstep : ∀ v : List α, ∑ q ∈ S, R A u (ρ A v) q =
                ((A.preimage S (v ++ u)).card : ℚ) - ((A.preimage S u).card : ℚ) := by
              intro v
              have h1 : ∑ q ∈ S, R A u (ρ A v) q = ∑ p ∈ A.preimage S u, ρ A v p := by
                simp only [R, Cerny.Linear.rowAct_apply]
                rw [Finset.sum_comm]
                have hinner : ∀ p : Q,
                    (∑ q ∈ S, if A.eval p u = q then ρ A v p else 0) =
                    if p ∈ A.preimage S u then ρ A v p else 0 := by
                  intro p
                  by_cases hp : A.eval p u ∈ S
                  · rw [if_pos (by simpa [Aut.preimage] using hp), Finset.sum_eq_single (A.eval p u)]
                    · simp
                    · intro q _ hq; rw [if_neg (Ne.symm hq)]
                    · intro hnot; exact absurd hp hnot
                  · rw [if_neg (by simpa [Aut.preimage] using hp)]
                    apply Finset.sum_eq_zero; intro q hq
                    rw [if_neg]; intro heq; exact hp (heq ▸ hq)
                simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
              rw [h1, sum_ρ_subset, Aut.preimage_append]
            rw [hstep ([σ] ++ List.replicate j.1 a), hu_eq, List.singleton_append]
          have hsum0 : ∑ j : Fin (D + 1), c j *
              (((A.preimage S (σ :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ)) = 0 := by
            have hsum_q : ∑ q ∈ S, (∑ j : Fin (D + 1), c j • R A u (R A (List.replicate j.1 a) (ρ A [σ]))) q = 0 := by
              have h0' : ∑ j : Fin (D + 1), c j • R A u (R A (List.replicate j.1 a) (ρ A [σ])) = 0 := by
                simpa [map_smul] using h0
              rw [h0']; simp
            rw [← hsum_q]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum, hR_eval j]
          have hnonpos : ∀ j : Fin (D + 1),
              c j * (((A.preimage S (σ :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ)) ≤ 0 := by
            intro j
            have hle_q : ((A.preimage S (σ :: List.replicate j.1 a ++ u)).card : ℚ) ≤ (S.card : ℚ) := by
              exact_mod_cast hle j
            exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j) (by linarith)
          have hzero0 := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hnonpos j)).mp hsum0 0 (Finset.mem_univ 0)
          have hmul := (mul_eq_zero.mp hzero0).resolve_left (ne_of_gt hc0)
          have heq_q : ((A.preimage S (σ :: u)).card : ℚ) = (S.card : ℚ) := by
            simp only [Fin.val_zero, List.replicate_zero, List.singleton_append] at hmul; linarith
          exact_mod_cast heq_q
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    change ∑ q : Q, ρ A u q * indQ S q = 0
    have hsum : ∑ q : Q, ρ A u q * indQ S q = ∑ q ∈ S, ρ A u q := by
      simp [indQ, Finset.sum_ite]
    rw [hsum, sum_ρ_subset, hword u.length hu u rfl, sub_self]
  | zero => simp
  | add y z _ _ ihy ihz =>
    change ∑ q : Q, (y + z) q * indQ S q = 0
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ihy, ihz, add_zero]
  | smul c y _ ihy =>
    change ∑ q : Q, (c • y) q * indQ S q = 0
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [ihy, mul_zero]

end LengthSpanGeneral

/-! ### Discovery 6: Linear Orbit Growth Theorem -/

section LinearOrbitGrowth

/-- **Discovery 6 (Linear Orbit Growth)**:
In ANY synchronizing automaton `A` on `n` states, if `1 ≤ |S| < n` and `|S w⁻¹| = |S|` for all
words `w` of length `≤ r`, then
`dim_ℚ span_ℚ ({1} ∪ {indQ (A.preimage S w) | w.length ≤ r}) ≥ r + 2`. -/
theorem linear_orbit_growth {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) {S : Finset Q}
    (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (r : ℕ) (hconst : ∀ w : List α, w.length ≤ r → (A.preimage S w).card = S.card) :
    r + 2 ≤ Module.finrank ℚ
      (Submodule.span ℚ ({(fun _ : Q => (1 : ℚ))} ∪
        {v : Q → ℚ | ∃ w : List α, w.length ≤ r ∧ v = indQ (A.preimage S w)})) := by
  classical
  let n := Fintype.card Q
  let ones : Q → ℚ := fun _ => 1
  let H := LinearMap.ker (KrylovEulerian.sumLin Q)
  let cS : ℚ := (S.card : ℚ) / (n : ℚ)
  let v₀ : Q → ℚ := indQ S - cS • ones
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hpull_ind : ∀ w : List α, KrylovEulerian.pullbackLin A w (indQ S) = indQ (A.preimage S w) := by
    intro w; ext q
    simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_apply, indQ, Aut.preimage]
  have hpull_ones : ∀ w : List α, KrylovEulerian.pullbackLin A w ones = ones := by
    intro w; ext q
    simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_apply, ones]
  have hpull_v₀ : ∀ w : List α,
      KrylovEulerian.pullbackLin A w v₀ = indQ (A.preimage S w) - cS • ones := by
    intro w
    simp only [v₀, map_sub, map_smul, hpull_ind, hpull_ones]
  have hsum_ind : ∀ X : Finset Q, KrylovEulerian.sumLin Q (indQ X) = (X.card : ℚ) := by
    intro X
    simp [KrylovEulerian.sumLin, indQ]
  have hsum_ones : KrylovEulerian.sumLin Q ones = (n : ℚ) := by
    simp [KrylovEulerian.sumLin, ones, n]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hq₁_eq := congrFun h0 q₁
    simp only [v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, indQ, if_pos hq₁, ones, mul_one,
      Pi.zero_apply, cS] at hq₁_eq
    have hlt_q : (S.card : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hSlt
    have hdiv : (S.card : ℚ) / (n : ℚ) < 1 := (div_lt_one hn_pos).mpr hlt_q
    linarith
  let U : ℕ → Submodule ℚ (Q → ℚ) := fun j =>
    Submodule.span ℚ {v | ∃ w : List α, w.length ≤ j ∧ v = KrylovEulerian.pullbackLin A w v₀}
  have hU_le_H : ∀ j ≤ r, U j ≤ H := by
    intro j hj
    rw [Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hpull_v₀, map_sub, map_smul, hsum_ind, hsum_ones,
      hconst w (le_trans hw hj)]
    simp only [cS, smul_eq_mul]
    field_simp
    ring
  have hU_dim : ∀ j ≤ r, j + 1 ≤ Module.finrank ℚ (U j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hv₀_mem : v₀ ∈ U 0 := Submodule.subset_span ⟨[], le_refl 0, by
        simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_nil]⟩
      have h1 : Submodule.span ℚ {v₀} ≤ U 0 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)
      have h2 := Submodule.finrank_mono h1
      rw [finrank_span_singleton hv₀_ne] at h2
      exact h2
    | succ j ih =>
      intro hj
      have hmono : U j ≤ U (j + 1) := Submodule.span_mono fun v ⟨w, hw, hv⟩ => ⟨w, by omega, hv⟩
      have hlt : U j < U (j + 1) := by
        apply lt_of_le_of_ne hmono
        intro heq
        -- `U j` is invariant under every single-letter pullback `pullbackLin A [σ]`
        have hinv_step : ∀ σ : α, ∀ v ∈ U j, KrylovEulerian.pullbackLin A [σ] v ∈ U j := by
          intro σ v hv
          induction hv using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨w, hw, rfl⟩ := hy
            rw [heq]
            refine Submodule.subset_span ⟨σ :: w, by simp; omega, ?_⟩
            ext q
            simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_apply, Aut.eval]
          | zero => simp
          | add x y _ _ ihx ihy => rw [map_add]; exact (U j).add_mem ihx ihy
          | smul c x _ ihx => rw [map_smul]; exact (U j).smul_mem c ihx
        have hinv_word : ∀ w : List α, ∀ v ∈ U j, KrylovEulerian.pullbackLin A w v ∈ U j := by
          intro w
          induction w with
          | nil =>
            intro v hv
            simpa [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_nil] using hv
          | cons σ u ihu =>
            intro v hv
            have hcomp : KrylovEulerian.pullbackLin A (σ :: u) v =
                KrylovEulerian.pullbackLin A [σ] (KrylovEulerian.pullbackLin A u v) := by
              ext q
              simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_apply, Aut.eval]
            rw [hcomp]
            exact hinv_step σ _ (ihu v hv)
        -- Apply a synchronizing word `w₀` to `v₀ ∈ U j`
        obtain ⟨w₀, hw₀⟩ := hsync
        obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hw₀
        have hsync_w₀ : ∀ q : Q, A.eval q w₀ = q₀ := by
          intro q
          have hmem : A.eval q w₀ ∈ A.image Finset.univ w₀ :=
            Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
          rw [hq₀_eq, Finset.mem_singleton] at hmem; exact hmem
        have hv₀_mem : v₀ ∈ U j := Submodule.subset_span ⟨[], Nat.zero_le j, by
          simp [KrylovEulerian.pullbackLin, Cerny.Linear.pullbackLin_nil]⟩
        have hw₀_mem : KrylovEulerian.pullbackLin A w₀ v₀ ∈ H :=
          hU_le_H j (by omega) (hinv_word w₀ v₀ hv₀_mem)
        rw [LinearMap.mem_ker, hpull_v₀, map_sub, map_smul, hsum_ind, hsum_ones] at hw₀_mem
        have hcard_w₀ : (A.preimage S w₀).card = S.card := by
          have h1 : ((A.preimage S w₀).card : ℚ) = (S.card : ℚ) := by
            simp only [cS, smul_eq_mul] at hw₀_mem
            have hmul : (S.card : ℚ) / (n : ℚ) * (n : ℚ) = (S.card : ℚ) := div_mul_cancel₀ _ hn_ne
            linarith
          exact_mod_cast h1
        by_cases hq₀ : q₀ ∈ S
        · have huniv : A.preimage S w₀ = Finset.univ := by
            ext q; simp [Aut.preimage, hsync_w₀ q, hq₀]
          rw [huniv, Finset.card_univ] at hcard_w₀; omega
        · have hemp : A.preimage S w₀ = ∅ := by
            ext q; simp [Aut.preimage, hsync_w₀ q, hq₀]
          rw [hemp, Finset.card_empty] at hcard_w₀; omega
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  -- Now compare `span {ones} ⊔ U r` with the target span
  let W := Submodule.span ℚ ({ones} ∪ {v : Q → ℚ | ∃ w : List α, w.length ≤ r ∧ v = indQ (A.preimage S w)})
  have hle_W : Submodule.span ℚ {ones} ⊔ U r ≤ W := by
    refine sup_le ?_ ?_
    · exact Submodule.span_mono Set.subset_union_left
    · rw [Submodule.span_le]
      rintro v ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, hpull_v₀]
      have h1 : indQ (A.preimage S w) ∈ W :=
        Submodule.subset_span (Set.mem_union_right _ ⟨w, hw, rfl⟩)
      have h2 : ones ∈ W := Submodule.subset_span (Set.mem_union_left _ rfl)
      exact W.sub_mem h1 (W.smul_mem cS h2)
  have hdisj : Submodule.span ℚ {ones} ⊓ U r = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have hker : KrylovEulerian.sumLin Q (t • ones) = 0 := hU_le_H r (le_refl r) hx2
    rw [map_smul, hsum_ones, smul_eq_mul] at hker
    have ht0 : t = 0 := (mul_eq_zero.mp hker).resolve_right hn_ne
    simp [ht0]
  have hones_ne : ones ≠ 0 := by
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    intro h0; have := congrFun h0 q₀; simp [ones] at this
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℚ {ones}) (U r)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hones_ne] at hdim_sup
  have hmono := Submodule.finrank_mono hle_W
  have hUr := hU_dim r (le_refl r)
  dsimp only [W, ones] at hmono hdim_sup
  omega

end LinearOrbitGrowth

/-! ### Discovery 7: Extreme-Bad Rigidity -/

section ExtremeBadRigidity

/-- **Discovery 7, Corollary 1 (Tower Determination)**:
If `1 ≤ |S| < n`, `|S w⁻¹| = |S|` for all `|w| ≤ j`, and `W` is a subspace of dimension `≤ j + 2`
containing `1` and `{indQ (A.preimage S w) | w.length ≤ j}`, then `W` is *equal* to that span. -/
theorem extreme_bad_tower_eq {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) {S : Finset Q}
    (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (j : ℕ) (hconst : ∀ w : List α, w.length ≤ j → (A.preimage S w).card = S.card)
    (W : Submodule ℚ (Q → ℚ)) (hdimW : Module.finrank ℚ W ≤ j + 2)
    (hones : (fun _ : Q => (1 : ℚ)) ∈ W)
    (hreach : ∀ w : List α, w.length ≤ j → indQ (A.preimage S w) ∈ W) :
    W = Submodule.span ℚ ({(fun _ : Q => (1 : ℚ))} ∪
      {v : Q → ℚ | ∃ w : List α, w.length ≤ j ∧ v = indQ (A.preimage S w)}) := by
  let U := Submodule.span ℚ ({(fun _ : Q => (1 : ℚ))} ∪
    {v : Q → ℚ | ∃ w : List α, w.length ≤ j ∧ v = indQ (A.preimage S w)})
  have hle : U ≤ W := by
    rw [Submodule.span_le]
    rintro v (rfl | ⟨w, hw, rfl⟩)
    · exact hones
    · exact hreach w hw
  have hge := linear_orbit_growth A hsync hS1 hSlt j hconst
  have hle_dim := Submodule.finrank_mono hle
  dsimp only [U] at hle_dim
  exact (Submodule.eq_of_le_of_finrank_eq hle (by dsimp only [U]; omega)).symm

/-- **Discovery 7, Corollary 2 (Action of Letters on `Bad_e` when `3 ∤ n`)**:
If `3 ∤ n`, `S` and `S'` are distinct subsets of the same cardinality `1 ≤ |S| < n`, and `T` has
`|T| = |S|`, `T ≠ Q \ S`, `T ≠ Q \ S'`, with `indQ T ∈ span_ℚ {1, indQ S, indQ S'}`, then
`T = S ∨ T = S'`. -/
theorem extreme_bad_letter_action_of_not_dvd_three {Q : Type*} [Fintype Q] [DecidableEq Q]
    (h3 : ¬ (3 ∣ Fintype.card Q))
    {S S' T : Finset Q}
    (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (hS'_card : S'.card = S.card) (hS'_ne : S' ≠ S)
    (hT_card : T.card = S.card)
    (hT_nc1 : T ≠ Finset.univ \ S) (hT_nc2 : T ≠ Finset.univ \ S')
    (hmem : indQ T ∈ Submodule.span ℚ ({(fun _ : Q => (1 : ℚ)), indQ S, indQ S'} : Set (Q → ℚ))) :
    T = S ∨ T = S' := by
  classical
  -- Express `indQ T = α • 1 + β • indQ S + γ • indQ S'`
  rw [Submodule.mem_span_insert] at hmem
  obtain ⟨α, v₁, hv₁, hT_eq₁⟩ := hmem
  rw [Submodule.mem_span_insert] at hv₁
  obtain ⟨β, v₂, hv₂, hv₁_eq⟩ := hv₁
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  have hval : ∀ q : Q, indQ T q = α + β * indQ S q + γ * indQ S' q := by
    intro q
    have h := congrFun hT_eq₁ q
    rw [hv₁_eq] at h
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using h
  -- Both `S \ S'` and `S' \ S` are nonempty because `|S| = |S'|` and `S ≠ S'`
  have hR10_ne : (S \ S').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hS'_ne (Finset.eq_of_subset_of_card_le hemp (by omega)).symm
  have hR01_ne : (S' \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hS'_ne (Finset.eq_of_subset_of_card_le hemp (by omega))
  obtain ⟨q10, hq10⟩ := hR10_ne
  obtain ⟨q01, hq01⟩ := hR01_ne
  have hq10_S : q10 ∈ S := (Finset.mem_sdiff.mp hq10).1
  have hq10_nS' : q10 ∉ S' := (Finset.mem_sdiff.mp hq10).2
  have hq01_S' : q01 ∈ S' := (Finset.mem_sdiff.mp hq01).1
  have hq01_nS : q01 ∉ S := (Finset.mem_sdiff.mp hq01).2
  have hc10 : α + β = 0 ∨ α + β = 1 := by
    have h := hval q10
    simp only [indQ, if_pos hq10_S, if_neg hq10_nS', mul_one, mul_zero, add_zero] at h
    split_ifs at h <;> [exact Or.inr h.symm; exact Or.inl h.symm]
  have hc01 : α + γ = 0 ∨ α + γ = 1 := by
    have h := hval q01
    simp only [indQ, if_neg hq01_nS, if_pos hq01_S', mul_one, mul_zero, add_zero] at h
    split_ifs at h <;> [exact Or.inr h.symm; exact Or.inl h.symm]
  have hind_iff : ∀ q : Q, q ∈ T ↔ α + β * indQ S q + γ * indQ S' q = 1 := by
    intro q; rw [← hval q]; simp only [indQ]; split_ifs <;> simp_all
  have hind_01 : ∀ q : Q, α + β * indQ S q + γ * indQ S' q = 0 ∨
      α + β * indQ S q + γ * indQ S' q = 1 := by
    intro q; rw [← hval q]; simp only [indQ]; split_ifs <;> simp
  rcases hc10 with h10 | h10 <;> rcases hc01 with h01 | h01
  · -- Case `c10 = 0, c01 = 0`: `α + β = 0`, `α + γ = 0`, so `α + β + γ = -α`
    by_cases h11 : (S ∩ S').Nonempty
    · obtain ⟨q11, hq11⟩ := h11
      have hq11_S : q11 ∈ S := (Finset.mem_inter.mp hq11).1
      have hq11_S' : q11 ∈ S' := (Finset.mem_inter.mp hq11).2
      have hc11 := hind_01 q11
      simp only [indQ, if_pos hq11_S, if_pos hq11_S', mul_one] at hc11
      rcases hc11 with h11_0 | h11_1
      · -- `α = 0, β = 0, γ = 0` ⇒ `T = ∅`, contradiction
        have hT_emp : T = ∅ := by
          ext q; simp only [Finset.notMem_empty, iff_false, hind_iff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
            simp [indQ, hS, hS'] <;> linarith
        rw [hT_emp, Finset.card_empty] at hT_card; omega
      · -- `α = -1, β = 1, γ = 1` ⇒ `T = S ∩ S'`, so `|S ∩ S'| = |S|`, forcing `S = S'`
        have hT_eq : T = S ∩ S' := by
          ext q; rw [hind_iff, Finset.mem_inter]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
            simp [indQ, hS, hS'] <;> linarith
        have hsub : S ∩ S' ⊆ S := Finset.inter_subset_left
        have heq_S : S ∩ S' = S := Finset.eq_of_subset_of_card_le hsub (by rw [← hT_eq, hT_card])
        have hS_sub_S' : S ⊆ S' := Finset.inter_eq_left.mp heq_S
        exact absurd (Finset.eq_of_subset_of_card_le hS_sub_S' (by omega)).symm hS'_ne
    · -- `S ∩ S' = ∅`
      rw [Finset.not_nonempty_iff_eq_empty] at h11
      by_cases h00 : (Finset.univ \ (S ∪ S')).Nonempty
      · obtain ⟨q00, hq00⟩ := h00
        have hq00_n : q00 ∉ S ∪ S' := (Finset.mem_sdiff.mp hq00).2
        have hq00_nS : q00 ∉ S := fun h => hq00_n (Finset.mem_union_left _ h)
        have hq00_nS' : q00 ∉ S' := fun h => hq00_n (Finset.mem_union_right _ h)
        have hc00 := hind_01 q00
        simp only [indQ, if_neg hq00_nS, if_neg hq00_nS', mul_zero, add_zero] at hc00
        rcases hc00 with h00_0 | h00_1
        · have hT_emp : T = ∅ := by
            ext q; simp only [Finset.notMem_empty, iff_false, hind_iff]
            by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
            · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
          rw [hT_emp, Finset.card_empty] at hT_card; omega
        · -- `α = 1`, so `T = univ \ (S ∪ S')`, hence `3 * |S| = n`, contradicting `3 ∤ n`
          have hT_eq : T = Finset.univ \ (S ∪ S') := by
            ext q; rw [hind_iff, Finset.mem_sdiff, Finset.mem_union]
            by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
            · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
          have hdisj : Disjoint S S' := Finset.disjoint_iff_inter_eq_empty.mpr h11
          have hunion_card : (S ∪ S').card = 2 * S.card := by
            rw [Finset.card_union_of_disjoint hdisj, hS'_card]; omega
          have hT_c : T.card = Fintype.card Q - 2 * S.card := by
            rw [hT_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hunion_card]
          have hle_u : (S ∪ S').card ≤ Fintype.card Q := Finset.card_le_univ _
          exact absurd ⟨S.card, by omega⟩ h3
      · -- `S ∪ S' = univ` and `S ∩ S' = ∅`, so `T = ∅`
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h00
        have hT_emp : T = ∅ := by
          ext q; simp only [Finset.notMem_empty, iff_false, hind_iff]
          have hmem_u : q ∈ S ∪ S' := h00 (Finset.mem_univ q)
          rcases Finset.mem_union.mp hmem_u with hS | hS'
          · have hq_nS' : q ∉ S' := fun h => by
              have := Finset.mem_inter.mpr ⟨hS, h⟩; rw [h11] at this; exact Finset.notMem_empty q this
            simp [indQ, hS, hq_nS']; linarith
          · have hq_nS : q ∉ S := fun h => by
              have := Finset.mem_inter.mpr ⟨h, hS'⟩; rw [h11] at this; exact Finset.notMem_empty q this
            simp [indQ, hq_nS, hS']; linarith
        rw [hT_emp, Finset.card_empty] at hT_card; omega
  · -- Case `c10 = 0, c01 = 1`: `T = S'` or `T = univ \ S`
    by_cases h11 : (S ∩ S').Nonempty
    · obtain ⟨q11, hq11⟩ := h11
      have hc11 := hind_01 q11
      simp only [indQ, if_pos (Finset.mem_inter.mp hq11).1,
        if_pos (Finset.mem_inter.mp hq11).2, mul_one] at hc11
      rcases hc11 with h11_0 | h11_1
      · -- `α = 1`, `T = univ \ S`, contradiction
        have hT_eq : T = Finset.univ \ S := by
          ext q; rw [hind_iff, Finset.mem_sdiff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
            simp [indQ, hS, hS'] <;> linarith
        exact absurd hT_eq hT_nc1
      · -- `α = 0`, `T = S'`
        right; ext q; rw [hind_iff]
        by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
          simp [indQ, hS, hS'] <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h11
      by_cases h00 : (Finset.univ \ (S ∪ S')).Nonempty
      · obtain ⟨q00, hq00⟩ := h00
        have hq00_n := (Finset.mem_sdiff.mp hq00).2
        have hc00 := hind_01 q00
        simp only [indQ, if_neg (fun h => hq00_n (Finset.mem_union_left _ h)),
          if_neg (fun h => hq00_n (Finset.mem_union_right _ h)), mul_zero, add_zero] at hc00
        rcases hc00 with h00_0 | h00_1
        · right; ext q; rw [hind_iff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
          · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
        · have hT_eq : T = Finset.univ \ S := by
            ext q; rw [hind_iff, Finset.mem_sdiff]
            by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
            · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
          exact absurd hT_eq hT_nc1
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h00
        right; ext q; rw [hind_iff]
        rcases Finset.mem_union.mp (h00 (Finset.mem_univ q)) with hS | hS'
        · have hq_nS' : q ∉ S' := fun h => by
            have := Finset.mem_inter.mpr ⟨hS, h⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hS, hq_nS']; linarith
        · have hq_nS : q ∉ S := fun h => by
            have := Finset.mem_inter.mpr ⟨h, hS'⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hq_nS, hS']; linarith
  · -- Case `c10 = 1, c01 = 0`: `T = S` or `T = univ \ S'`
    by_cases h11 : (S ∩ S').Nonempty
    · obtain ⟨q11, hq11⟩ := h11
      have hc11 := hind_01 q11
      simp only [indQ, if_pos (Finset.mem_inter.mp hq11).1,
        if_pos (Finset.mem_inter.mp hq11).2, mul_one] at hc11
      rcases hc11 with h11_0 | h11_1
      · have hT_eq : T = Finset.univ \ S' := by
          ext q; rw [hind_iff, Finset.mem_sdiff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
            simp [indQ, hS, hS'] <;> linarith
        exact absurd hT_eq hT_nc2
      · left; ext q; rw [hind_iff]
        by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
          simp [indQ, hS, hS'] <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h11
      by_cases h00 : (Finset.univ \ (S ∪ S')).Nonempty
      · obtain ⟨q00, hq00⟩ := h00
        have hq00_n := (Finset.mem_sdiff.mp hq00).2
        have hc00 := hind_01 q00
        simp only [indQ, if_neg (fun h => hq00_n (Finset.mem_union_left _ h)),
          if_neg (fun h => hq00_n (Finset.mem_union_right _ h)), mul_zero, add_zero] at hc00
        rcases hc00 with h00_0 | h00_1
        · left; ext q; rw [hind_iff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
          · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
        · have hT_eq : T = Finset.univ \ S' := by
            ext q; rw [hind_iff, Finset.mem_sdiff]
            by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
            · exact absurd (Finset.mem_inter.mpr ⟨hS, hS'⟩) (by rw [h11]; simp)
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
            · simp [indQ, hS, hS']; linarith
          exact absurd hT_eq hT_nc2
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h00
        left; ext q; rw [hind_iff]
        rcases Finset.mem_union.mp (h00 (Finset.mem_univ q)) with hS | hS'
        · have hq_nS' : q ∉ S' := fun h => by
            have := Finset.mem_inter.mpr ⟨hS, h⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hS, hq_nS']; linarith
        · have hq_nS : q ∉ S := fun h => by
            have := Finset.mem_inter.mpr ⟨h, hS'⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hq_nS, hS']; linarith
  · -- Case `c10 = 1, c01 = 1`: `α + (α + β + γ) = 2`
    by_cases h11 : (S ∩ S').Nonempty
    · obtain ⟨q11, hq11⟩ := h11
      have hc11 := hind_01 q11
      simp only [indQ, if_pos (Finset.mem_inter.mp hq11).1,
        if_pos (Finset.mem_inter.mp hq11).2, mul_one] at hc11
      rcases hc11 with h11_0 | h11_1
      · -- `α = 2`, so `S ∪ S' = univ` (else `c00 = 2 ∉ {0, 1}`), and `T = univ \ (S ∩ S')`
        have h00_emp : Finset.univ \ (S ∪ S') = ∅ := by
          by_contra hne
          obtain ⟨q00, hq00⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hq00_n := (Finset.mem_sdiff.mp hq00).2
          have hc00 := hind_01 q00
          simp only [indQ, if_neg (fun h => hq00_n (Finset.mem_union_left _ h)),
            if_neg (fun h => hq00_n (Finset.mem_union_right _ h)), mul_zero, add_zero] at hc00
          rcases hc00 with h | h <;> linarith
        have huniv_eq : S ∪ S' = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun q => by
            by_contra hq
            have : q ∈ Finset.univ \ (S ∪ S') := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩
            rw [h00_emp] at this; exact Finset.notMem_empty q this
        have hT_eq : T = Finset.univ \ (S ∩ S') := by
          ext q; rw [hind_iff, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S'
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
          · simp [indQ, hS, hS']; linarith
          · have : q ∈ S ∪ S' := huniv_eq ▸ Finset.mem_univ q
            rcases Finset.mem_union.mp this with h | h <;> contradiction
        have hcard_inter : (S ∩ S').card + Fintype.card Q = 2 * S.card := by
          have h := Finset.card_union_add_card_inter S S'
          rw [huniv_eq, Finset.card_univ, hS'_card] at h; omega
        have hT_c : T.card = Fintype.card Q - (S ∩ S').card := by
          rw [hT_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hle_i : (S ∩ S').card ≤ Fintype.card Q := Finset.card_le_univ _
        exact absurd ⟨Fintype.card Q - S.card, by omega⟩ h3
      · -- `α = 1`, `T = univ`, contradiction
        have hT_univ : T = Finset.univ := by
          ext q; simp only [Finset.mem_univ, iff_true, hind_iff]
          by_cases hS : q ∈ S <;> by_cases hS' : q ∈ S' <;>
            simp [indQ, hS, hS'] <;> linarith
        rw [hT_univ, Finset.card_univ] at hT_card; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h11
      -- `S ∩ S' = ∅`, so `S ∪ S' ⊆ T`, hence `2 * |S| ≤ |T| = |S|`, contradiction!
      have hsub : S ∪ S' ⊆ T := by
        intro q hq
        rw [hind_iff]
        rcases Finset.mem_union.mp hq with hS | hS'
        · have hq_nS' : q ∉ S' := fun h => by
            have := Finset.mem_inter.mpr ⟨hS, h⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hS, hq_nS']; linarith
        · have hq_nS : q ∉ S := fun h => by
            have := Finset.mem_inter.mpr ⟨h, hS'⟩; rw [h11] at this; exact Finset.notMem_empty q this
          simp [indQ, hq_nS, hS']; linarith
      have hdisj : Disjoint S S' := Finset.disjoint_iff_inter_eq_empty.mpr h11
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hS'_card, hT_card] at hle
      omega

end ExtremeBadRigidity

/-! ### Discovery 8: Nested Orbit Cap Formula -/

section NestedOrbitCap

/-- **Discovery 8 (Nested Orbit Cap Formula)**:
Along any strictly cardinality-increasing chain `T : Fin s → Finset Q` (`1 ≤ |T i| < n`),
if `j : ℕ` and `Bad_j : Finset (Finset Q)` is a target set such that for every `i` with `j < c i`,
every `w` of length `≤ c i - 1 - j` preserves `|(A.preimage (T i) w)| = |(T i)|` and lands in
`Bad_j`, then
`∑ i : Fin s, c i ≤ j * s + Bad_j.card`. -/
theorem nested_orbit_cap {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync)
    {s : ℕ} (T : Fin s → Finset Q) (c : Fin s → ℕ)
    (hT_lt : ∀ i, 1 ≤ (T i).card ∧ (T i).card < Fintype.card Q)
    (hT_inj : Function.Injective (fun i => (T i).card))
    (j : ℕ) (Bad_j : Finset (Finset Q))
    (horb : ∀ i : Fin s, j < c i → ∀ w : List α, w.length ≤ c i - 1 - j →
      (A.preimage (T i) w).card = (T i).card ∧ A.preimage (T i) w ∈ Bad_j) :
    ∑ i : Fin s, c i ≤ j * s + Bad_j.card := by
  classical
  let orb : Fin s → Finset (Finset Q) := fun i =>
    if j < c i then preimageReach A (T i) (c i - 1 - j) else ∅
  have hsub : ∀ i : Fin s, orb i ⊆ Bad_j := by
    intro i X hX
    dsimp only [orb] at hX
    split_ifs at hX with hlt
    · rw [mem_preimageReach_iff] at hX
      obtain ⟨w, hw, rfl⟩ := hX
      exact (horb i hlt w hw).2
    · exact absurd hX (Finset.notMem_empty X)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) orb := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    dsimp only [orb] at hX₁ hX₂
    split_ifs at hX₁ with h1
    · split_ifs at hX₂ with h2
      · rw [mem_preimageReach_iff] at hX₁ hX₂
        obtain ⟨w₁, hw₁, rfl⟩ := hX₁
        obtain ⟨w₂, hw₂, heq⟩ := hX₂
        have hc1 := (horb i₁ h1 w₁ hw₁).1
        have hc2 := (horb i₂ h2 w₂ hw₂).1
        rw [heq] at hc2
        exact hne (hT_inj (hc1.symm.trans hc2))
      · exact Finset.notMem_empty X hX₂
    · exact Finset.notMem_empty X hX₁
  have hci_le : ∀ i : Fin s, c i ≤ j + (orb i).card := by
    intro i
    dsimp only [orb]
    by_cases hlt : j < c i
    · rw [if_pos hlt]
      have hgrow := preimage_orbit_growth A hsync (hT_lt i).1 (hT_lt i).2 (c i - 1 - j)
        (fun w hw => (horb i hlt w hw).1)
      omega
    · rw [if_neg hlt, Finset.card_empty]; omega
  have hsum_orb : ∑ i : Fin s, (orb i).card ≤ Bad_j.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hsub i)
  calc ∑ i : Fin s, c i
      ≤ ∑ i : Fin s, (j + (orb i).card) := Finset.sum_le_sum fun i _ => hci_le i
    _ = ∑ _i : Fin s, j + ∑ i : Fin s, (orb i).card := Finset.sum_add_distrib
    _ = s * j + ∑ i : Fin s, (orb i).card := by simp [Finset.sum_const]
    _ ≤ j * s + Bad_j.card := by rw [mul_comm s j]; omega

end NestedOrbitCap

/-! ### Discovery 9: Infinite Family `Order pq` (`{q, pq}` with `2^p ≤ p * q`) -/

section OrderPQFamily

/-- **Discovery 9 (Infinite Family of Orders `p * q`)**:
For any odd primes `p < q` with `2 ^ p ≤ p * q` (e.g., `p = 3` and ANY prime `q ≥ 5`;
`p = 5` and ANY prime `q ≥ 7`; `p = 7` and ANY prime `q ≥ 19`), if `a` is cycle-balanced of
order `p * q`, `dim K₀' ≥ p * q - p` (as holds whenever `K₀' ⊇ V_q ⊕ V_{pq}`), and
`p * q + 1 ≤ n`, then Černý's bound holds! -/
theorem order_pq_high_dim_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h2p : 2 ^ p ≤ p * q)
    (hord : ∀ x : Q, A.eval x (List.replicate (p * q) a) = x)
    (hbal : IsCycleBalanced A a)
    (hdim : p * q - p ≤ Module.finrank ℚ (K₀' A a))
    (hn : p * q + 1 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpq4 : 4 ≤ p * q := by nlinarith
  let D := p * q - 1
  let c : Fin (D + 1) → ℚ := fun _ => (1 : ℚ) / ((p * q : ℕ) : ℚ)
  have hc_pos : ∀ j, 0 < c j := fun _ => div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hc_sum : ∑ j : Fin (D + 1), c j = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show D + 1 = p * q by dsimp only [D]; omega]
    have h0 : ((p * q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0 := by
    intro x hx
    have h0 := sum_orbit_annihilates_K₀' A a (p * q) (by omega) hord hbal x hx
    exact (Fintype.sum_equiv (finCongr (by dsimp only [D]; omega : D + 1 = p * q)) _ _
      fun _ => rfl).trans h0
  by_cases hbig : D ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij D (by dsimp only [D]; omega) c hc_pos hc_sum
        hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · let e := D - Module.finrank ℚ (K₀' A a)
    have he1 : 1 ≤ e := by dsimp only [e]; omega
    have he_le : e + 1 ≤ p := by dsimp only [e, D]; omega
    have hpow_le : 2 ^ (e + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) he_le
    exact master_balanced_version_A_excess_orbit A hsync a hbij D e (by dsimp only [D]; omega)
      he1 c hc_pos hc_sum hann (by dsimp only [e]; omega)
      (by dsimp only [e, D]; omega) (by omega)

end OrderPQFamily

/-! ### Discovery 11: Universal `2r - 1` Combinatorial Theorem -/

section Combinatorial2rMinus1

/-- **Discovery 11 (Universal `2r - 1` Combinatorial Theorem)**:
For ANY `r ≥ 2` and ANY injective `u : Fin r → Fin r`, define the directed graph `G_u` on `Fin r`
with edges `v_t → f_t(k)` for all `t, k : ℕ` with `t + k ≤ r - 2` and `(u (r - 1) + k) % r ≠ r - 1`,
where `v_t = (u (r - 1) + t) % r` and `f_t(k) = (u ((u (r - 1) + k) % r) + t) % r`.
Then the number of nonempty subsets `M ⊆ Fin r` closed under `G_u` is ALWAYS `≤ 2 * r - 1`! -/
theorem card_closed_nonempty_Gu_le {r : ℕ} (hr : 2 ≤ r) (u : Fin r → Fin r)
    (hu : Function.Injective u) :
    let u0 := (u ⟨r - 1, by omega⟩).1
    let v : Fin r → Fin r := fun t => ⟨(u0 + t.1) % r, Nat.mod_lt _ (by omega)⟩
    let f : Fin r → Fin r → Fin r := fun t k =>
      ⟨((u ⟨(u0 + k.1) % r, Nat.mod_lt _ (by omega)⟩).1 + t.1) % r, Nat.mod_lt _ (by omega)⟩
    let Closed : Finset (Finset (Fin r)) :=
      Finset.univ.filter (fun M => M.Nonempty ∧
        ∀ t k : Fin r, t.1 + k.1 ≤ r - 2 → (u0 + k.1) % r ≠ r - 1 → v t ∈ M → f t k ∈ M)
    Closed.card ≤ 2 * r - 1 := by
  classical
  intro u0 v f Closed
  -- `v : Fin r → Fin r` is injective
  have hv_inj : Function.Injective v := by
    intro t₁ t₂ h
    have hval : (u0 + t₁.1) % r = (u0 + t₂.1) % r := congrArg Fin.val h
    have ht1 := t₁.2; have ht2 := t₂.2
    have hmod : u0 + t₁.1 ≡ u0 + t₂.1 [MOD r] := hval
    have hcancel : t₁.1 ≡ t₂.1 [MOD r] := Nat.ModEq.add_left_cancel' u0 hmod
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcancel ht1 ht2)
  -- For each `t`, `f t : Fin r → Fin r` is injective
  have hf_inj : ∀ t : Fin r, Function.Injective (f t) := by
    intro t k₁ k₂ h
    have hval : ((u ⟨(u0 + k₁.1) % r, Nat.mod_lt _ (by omega)⟩).1 + t.1) % r =
        ((u ⟨(u0 + k₂.1) % r, Nat.mod_lt _ (by omega)⟩).1 + t.1) % r := congrArg Fin.val h
    have hcancel : (u ⟨(u0 + k₁.1) % r, Nat.mod_lt _ (by omega)⟩).1 ≡
        (u ⟨(u0 + k₂.1) % r, Nat.mod_lt _ (by omega)⟩).1 [MOD r] :=
      Nat.ModEq.add_right_cancel' t.1 hval
    have hu_eq : u ⟨(u0 + k₁.1) % r, Nat.mod_lt _ (by omega)⟩ =
        u ⟨(u0 + k₂.1) % r, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcancel (u _).2 (u _).2)
    have harg := hu hu_eq
    have harg_val : (u0 + k₁.1) % r = (u0 + k₂.1) % r := congrArg Fin.val harg
    have hcancel2 : k₁.1 ≡ k₂.1 [MOD r] := Nat.ModEq.add_left_cancel' u0 harg_val
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcancel2 k₁.2 k₂.2)
  -- Partition `Closed` by the minimum `t : Fin r` such that `v t ∈ M`
  let Bucket : Fin r → Finset (Finset (Fin r)) := fun t =>
    Closed.filter (fun M => v t ∈ M ∧ ∀ t' : Fin r, t'.1 < t.1 → v t' ∉ M)
  have hcover : Closed ⊆ Finset.univ.biUnion Bucket := by
    intro M hM
    have hne : M.Nonempty := (Finset.mem_filter.mp hM).2.1
    -- Since `v` is bijective, `{t : Fin r | v t ∈ M}` is nonempty
    have hv_surj : Function.Surjective v := Finite.injective_iff_surjective.mp hv_inj
    obtain ⟨x, hxM⟩ := hne
    obtain ⟨t₁, rfl⟩ := hv_surj x
    have hex : ∃ n : ℕ, ∃ hn : n < r, v ⟨n, hn⟩ ∈ M := ⟨t₁.1, t₁.2, hxM⟩
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hex
    refine Finset.mem_biUnion.mpr ⟨⟨m, hm_lt⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨hM, hm_mem, fun t' ht' hmem => ?_⟩
    exact Nat.find_min hex ht' ⟨t'.2, hmem⟩
  -- Bound each bucket `Bucket t`: `≤ 2` for `t.1 ≤ r - 2`, and `≤ 1` for `t.1 = r - 1`
  have hbucket_le : ∀ t : Fin r, (Bucket t).card ≤ if t.1 < r - 1 then 2 else 1 := by
    intro t
    let X_t : Finset (Fin r) := (Finset.univ.filter (fun t' : Fin r => t'.1 < t.1)).image v
    let Y_t : Finset (Fin r) := (Finset.univ.filter (fun k : Fin r => t.1 + k.1 ≤ r - 2)).image (f t)
    have hX_card : X_t.card = t.1 := by
      rw [Finset.card_image_of_injective _ hv_inj]
      have hbij : (Finset.univ.filter (fun t' : Fin r => t'.1 < t.1)).card = (Finset.range t.1).card := by
        apply Finset.card_bij (fun (t' : Fin r) _ => t'.1)
        · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro b hb
          have hblt : b < t.1 := Finset.mem_range.mp hb
          exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hY_card : Y_t.card = if t.1 < r - 1 then r - 1 - t.1 else 0 := by
      rw [Finset.card_image_of_injective _ (hf_inj t)]
      split_ifs with hlt
      · have hbij : (Finset.univ.filter (fun k : Fin r => t.1 + k.1 ≤ r - 2)).card =
            (Finset.range (r - 1 - t.1)).card := by
          apply Finset.card_bij (fun (k : Fin r) _ => k.1)
          · intro a ha; have := (Finset.mem_filter.mp ha).2; exact Finset.mem_range.mpr (by omega)
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro b hb
            have hblt : b < r - 1 - t.1 := Finset.mem_range.mp hb
            exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; omega
    -- Every `M ∈ Bucket t` satisfies `Y_t ⊆ M` and `Disjoint X_t M`
    have hM_props : ∀ M ∈ Bucket t, Y_t ⊆ M ∧ Disjoint X_t M := by
      intro M hM
      have hMb := Finset.mem_filter.mp hM
      have hMc := (Finset.mem_filter.mp hMb.1).2
      have hvt : v t ∈ M := hMb.2.1
      have hmin : ∀ t' : Fin r, t'.1 < t.1 → v t' ∉ M := hMb.2.2
      constructor
      · intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        have hk_le : t.1 + k.1 ≤ r - 2 := (Finset.mem_filter.mp hk).2
        by_cases hlast : (u0 + k.1) % r = r - 1
        · have hf_eq : f t k = v t := by
            ext; dsimp only [f, v]
            have harg : (⟨(u0 + k.1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
              Fin.ext hlast
            rw [harg]
          rw [hf_eq]; exact hvt
        · exact hMc.2 t k hk_le hlast hvt
      · rw [Finset.disjoint_left]
        intro x hx hxM
        obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hx
        exact hmin t' (Finset.mem_filter.mp ht').2 hxM
    by_cases hlt : t.1 < r - 1
    · rw [if_pos hlt]
      by_cases hemp : (Bucket t).Nonempty
      · obtain ⟨M₀, hM₀⟩ := hemp
        have hdisj_XY : Disjoint X_t Y_t :=
          (hM_props M₀ hM₀).2.mono_right (hM_props M₀ hM₀).1
        have hunion_card : (X_t ∪ Y_t).card = r - 1 := by
          rw [Finset.card_union_of_disjoint hdisj_XY, hX_card, hY_card, if_pos hlt]; omega
        -- Every `M ∈ Bucket t` is determined by `M \ Y_t ⊆ univ \ (X_t ∪ Y_t)` (which has card 1)
        let Free : Finset (Fin r) := Finset.univ \ (X_t ∪ Y_t)
        have hFree_card : Free.card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hunion_card]
          omega
        have hinj : Set.InjOn (fun M : Finset (Fin r) => M \ Y_t) (Bucket t) := by
          intro M₁ hM₁ M₂ hM₂ heq
          dsimp only at heq
          have h1 := (hM_props M₁ hM₁).1
          have h2 := (hM_props M₂ hM₂).1
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        have hsub : (Bucket t).image (fun M => M \ Y_t) ⊆ Free.powerset := by
          intro A hA
          obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hA
          rw [Finset.mem_powerset]
          intro x hx
          have hxM : x ∈ M := (Finset.mem_sdiff.mp hx).1
          have hxnY : x ∉ Y_t := (Finset.mem_sdiff.mp hx).2
          have hxnX : x ∉ X_t := fun hxX => Finset.disjoint_left.mp (hM_props M hM).2 hxX hxM
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxnX, hxnY]⟩
        calc (Bucket t).card
            = ((Bucket t).image (fun M => M \ Y_t)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Free.powerset.card := Finset.card_le_card hsub
          _ = 2 ^ Free.card := Finset.card_powerset Free
          _ = 2 := by rw [hFree_card]; norm_num
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
    · rw [if_neg hlt]
      -- `t.1 = r - 1`: `X_t` has size `r - 1`, so `M = {v t}` is the unique possible element!
      have huniq : ∀ M₁ ∈ Bucket t, ∀ M₂ ∈ Bucket t, M₁ = M₂ := by
        intro M₁ hM₁ M₂ hM₂
        have hdisj1 := (hM_props M₁ hM₁).2
        have hdisj2 := (hM_props M₂ hM₂).2
        have hvt1 : v t ∈ M₁ := (Finset.mem_filter.mp hM₁).2.1
        have hvt2 : v t ∈ M₂ := (Finset.mem_filter.mp hM₂).2.1
        have hv_surj : Function.Surjective v := Finite.injective_iff_surjective.mp hv_inj
        ext x
        obtain ⟨s, rfl⟩ := hv_surj x
        by_cases hst : s = t
        · subst hst; simp [hvt1, hvt2]
        · have hslt : s.1 < t.1 := by have := s.2; have := t.2; omega
          have hsX : v s ∈ X_t := Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt⟩, rfl⟩
          have h1 : v s ∉ M₁ := Finset.disjoint_left.mp hdisj1 hsX
          have h2 : v s ∉ M₂ := Finset.disjoint_left.mp hdisj2 hsX
          simp [h1, h2]
      exact Finset.card_le_one.mpr huniq
  calc Closed.card
      ≤ (Finset.univ.biUnion Bucket).card := Finset.card_le_card hcover
    _ ≤ ∑ t : Fin r, (Bucket t).card := Finset.card_biUnion_le
    _ ≤ ∑ t : Fin r, (if t.1 < r - 1 then 2 else 1) := Finset.sum_le_sum fun t _ => hbucket_le t
    _ = 2 * r - 1 := by
        have hsplit : ∑ t : Fin r, (if t.1 < r - 1 then (2 : ℕ) else 1) =
            (∑ t : Fin r, (1 : ℕ)) + ∑ t : Fin r, (if t.1 < r - 1 then (1 : ℕ) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t _; split_ifs <;> omega
        rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Finset.sum_boole]
        have hflt : (Finset.univ.filter (fun t : Fin r => t.1 < r - 1)).card = r - 1 := by
          have hbij : (Finset.univ.filter (fun t : Fin r => t.1 < r - 1)).card = (Finset.range (r - 1)).card := by
            apply Finset.card_bij (fun (t : Fin r) _ => t.1)
            · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
            · intro a₁ _ a₂ _ h; exact Fin.ext h
            · intro b hb
              have hblt : b < r - 1 := Finset.mem_range.mp hb
              exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
          rw [hbij, Finset.card_range]
        rw [Nat.cast_id, hflt]; omega

end Combinatorial2rMinus1

/-! ### Discovery 13: Fast-Step Credit Amortized Bound -/

section FastStepCredit

/-- **Discovery 13 (Fast-Step Credit Amortized Bound)**:
Along a chain of `s` steps with step lengths `len : Fin s → ℕ`:
- every step has `len i ≤ (n - 1) + excess i`,
- every fast step `i ∈ Fast` has `len i + Δ ≤ n - 1` (saving `Δ` steps),
- total excess satisfies `∑ i, excess i ≤ (n - 2) + Fast.card * Δ`,
- and `s ≤ n - 2`.
Then the total length of the chain (plus `n - 1` for the final/initial step) is at most
`(n - 1) ^ 2`! -/
theorem fast_step_credit_bound {n s Δ : ℕ} (hn : 2 ≤ n) (hs : s ≤ n - 2)
    (len excess : Fin s → ℕ) (Fast : Finset (Fin s))
    (hstep : ∀ i : Fin s, len i ≤ (n - 1) + excess i)
    (hfast : ∀ i ∈ Fast, len i + Δ ≤ n - 1)
    (hsum : ∑ i : Fin s, excess i ≤ (n - 2) + Fast.card * Δ) :
    (∑ i : Fin s, len i) + 1 ≤ (n - 1) ^ 2 := by
  have h1 : ∀ i : Fin s, len i + (if i ∈ Fast then Δ else 0) ≤ (n - 1) + excess i := by
    intro i
    by_cases hi : i ∈ Fast
    · rw [if_pos hi]; have := hfast i hi; omega
    · rw [if_neg hi]; have := hstep i; omega
  have hsum_le : ∑ i : Fin s, (len i + (if i ∈ Fast then Δ else 0)) ≤
      ∑ i : Fin s, ((n - 1) + excess i) :=
    Finset.sum_le_sum fun i _ => h1 i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_le
  have hfast_sum : (∑ i : Fin s, if i ∈ Fast then Δ else 0) = Fast.card * Δ := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul]
  rw [hfast_sum] at hsum_le
  have hsq : (n - 2) * (n - 1) + (n - 2) + 1 = (n - 1) ^ 2 := by
    have : (n - 1) ^ 2 = (n - 1) * (n - 1) := sq (n - 1)
    rw [this, show n - 1 = (n - 2) + 1 by omega]
    ring
  have hs_mul : s * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hs
  omega

end FastStepCredit

/-! ### Discovery 14: Cut-Graph Structure for `lengthSpan` -/

section CutGraphLengthSpan

/-- Indicator basis vector `e_x : Q → ℚ`. -/
def basisVec {Q : Type*} [DecidableEq Q] (x : Q) : Q → ℚ :=
  fun q => if q = x then 1 else 0

lemma R_basisVec {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (u : List α) (x : Q) :
    R A u (basisVec x) = basisVec (A.eval x u) := by
  ext q
  simp only [R, Cerny.Linear.rowAct_apply, basisVec]
  rw [Finset.sum_eq_single x]
  · simp [eq_comm]
  · intro p _ hpx; simp [hpx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma rho_nil_eq {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Aut Q α) :
    ρ A [] = 0 := by
  ext q; simp [ρ, R_nil]

private lemma rho_append_eq {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (u v : List α) :
    ρ A (u ++ v) = R A v (ρ A u) + ρ A v := by
  ext q
  have hR : R A v (ρ A u) q =
      ((A.preimage {q} (u ++ v)).card : ℚ) - ((A.preimage {q} v).card : ℚ) := by
    have h1 : R A v (ρ A u) q = ∑ p ∈ A.preimage {q} v, ρ A u p := by
      simp only [R, Cerny.Linear.rowAct_apply, Aut.preimage, Finset.sum_filter,
        Finset.mem_singleton]
    rw [h1, sum_ρ_subset, Aut.preimage_append]
  simp only [Pi.add_apply, hR, ρ]
  ring

/-- **Discovery 14 (Cut-Graph Theorem for `lengthSpan`)**:
If every letter `σ : α` satisfies `ρ A [σ] ∈ span_ℚ {e_{x₀} - e_{y₀}}` (and some letter `σ₀`
has `ρ A [σ₀] = e_{x₀} - e_{y₀}`), then for every `l ≥ 1`,
`lengthSpan A l = span_ℚ {e_{x₀ · u} - e_{y₀ · u} | u.length ≤ l - 1}`. -/
theorem lengthSpan_eq_cut_span_of_rank_one_letters {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (x₀ y₀ : Q)
    (hgen : ∀ σ : α, ρ A [σ] ∈ Submodule.span ℚ ({basisVec x₀ - basisVec y₀} : Set (Q → ℚ)))
    (hex : ∃ σ₀ : α, ρ A [σ₀] = basisVec x₀ - basisVec y₀)
    (l : ℕ) (hl : 1 ≤ l) :
    lengthSpan A l = Submodule.span ℚ
      {v : Q → ℚ | ∃ u : List α, u.length ≤ l - 1 ∧
        v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)} := by
  apply le_antisymm
  · rw [lengthSpan, Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    have hsub : ∀ k : ℕ, ∀ w' : List α, w'.length ≤ k →
        ρ A w' ∈ Submodule.span ℚ
          {v : Q → ℚ | ∃ u : List α, u.length + 1 ≤ k ∧
            v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)} := by
      intro k
      induction k with
      | zero =>
        intro w' hw0
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw0), rho_nil_eq]
        exact Submodule.zero_mem _
      | succ k ihk =>
        intro w' hwk
        cases w' using List.reverseRecOn with
        | nil => rw [rho_nil_eq]; exact Submodule.zero_mem _
        | append_singleton u' σ' =>
          have hu'_le : u'.length ≤ k := by simp at hwk; omega
          rw [rho_append_eq]
          refine Submodule.add_mem _ ?_ ?_
          · have hmap : ∀ y ∈ Submodule.span ℚ
                {v : Q → ℚ | ∃ u : List α, u.length + 1 ≤ k ∧
                  v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)},
                R A [σ'] y ∈ Submodule.span ℚ
                  {v : Q → ℚ | ∃ u : List α, u.length + 1 ≤ k + 1 ∧
                    v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)} := by
              intro y hy
              induction hy using Submodule.span_induction with
              | mem z hz =>
                obtain ⟨v, hv, rfl⟩ := hz
                rw [map_sub, R_basisVec, R_basisVec]
                refine Submodule.subset_span ⟨v ++ [σ'], by simp; omega, ?_⟩
                simp [Aut.eval_append]
              | zero => simp
              | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
              | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
            exact hmap _ (ihk u' hu'_le)
          · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hgen σ')
            rw [← hc]
            exact Submodule.smul_mem _ c
              (Submodule.subset_span ⟨[], by simp, by simp [Aut.eval]⟩)
    refine Submodule.span_mono ?_ (hsub l w hw)
    rintro z ⟨v', hv', rfl⟩
    exact ⟨v', by omega, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩
    obtain ⟨σ₀, hσ₀⟩ := hex
    have hmem_l : ρ A (σ₀ :: u) ∈ lengthSpan A l :=
      Submodule.subset_span ⟨σ₀ :: u, by simp; omega, rfl⟩
    have hmem_u : ρ A u ∈ lengthSpan A l :=
      Submodule.subset_span ⟨u, by omega, rfl⟩
    have hsplit : ρ A (σ₀ :: u) = R A u (ρ A [σ₀]) + ρ A u := by
      simpa using rho_append_eq A [σ₀] u
    have hR_eq : R A u (ρ A [σ₀]) = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u) := by
      rw [hσ₀, map_sub, R_basisVec, R_basisVec]
    have hdiff : R A u (ρ A [σ₀]) = ρ A (σ₀ :: u) - ρ A u := by
      rw [hsplit]; abel
    rw [← hR_eq, hdiff]
    exact (lengthSpan A l).sub_mem hmem_l hmem_u

end CutGraphLengthSpan

/-! ### Discoveries 15 & 16: Quotient-Bijection Obstruction, `M₅` Dilemma & Closed-Subset Obstruction -/

section Discoveries15And16

/-- **Discovery 15 (Quotient-Bijection Obstruction / Type B Impossibility)**:
In ANY synchronizing automaton `A`, there cannot exist a surjection `π : Q → B` onto a type `B`
with `2 ≤ |B|` such that every letter `σ : α` induces a bijection on `B`. -/
theorem not_bijective_quotient_of_isSync {Q B α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B]
    (A : Aut Q α) (hsync : A.IsSync) (π : Q → B) (hsurj : Function.Surjective π)
    (hB : 2 ≤ Fintype.card B)
    (hquot : ∀ σ : α, ∃ f : B → B, Function.Bijective f ∧ ∀ q : Q, π (A.step q σ) = f (π q)) :
    False := by
  classical
  have hword : ∀ w : List α, ∃ f : B → B, Function.Bijective f ∧ ∀ q : Q, π (A.eval q w) = f (π q) := by
    intro w
    induction w with
    | nil => exact ⟨id, Function.bijective_id, fun _ => rfl⟩
    | cons σ u ih =>
      obtain ⟨fσ, hfσ_bij, hfσ_eq⟩ := hquot σ
      obtain ⟨fu, hfu_bij, hfu_eq⟩ := ih
      refine ⟨fu ∘ fσ, hfu_bij.comp hfσ_bij, fun q => ?_⟩
      change π (A.eval (A.step q σ) u) = fu (fσ (π q))
      rw [hfu_eq, hfσ_eq]
  obtain ⟨w₀, hw₀⟩ := hsync
  obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hw₀
  obtain ⟨f, hf_bij, hf_eq⟩ := hword w₀
  have hconst : ∀ b : B, f b = π q₀ := by
    intro b
    obtain ⟨q, rfl⟩ := hsurj b
    rw [← hf_eq q]
    have hmem : A.eval q w₀ ∈ A.image Finset.univ w₀ :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    rw [hq₀_eq, Finset.mem_singleton] at hmem
    rw [hmem]
  have ⟨b₁, b₂, hne⟩ : ∃ b₁ b₂ : B, b₁ ≠ b₂ := Fintype.one_lt_card_iff.mp (by omega)
  exact hne (hf_bij.1 ((hconst b₁).trans (hconst b₂).symm))

/-- **Discovery 15, Part 2 (`M₅` Exclusion from `Bad 1`)**:
If `A.preimage M₅ [a] = univ \ M₅` and `Bad 0` is complement-free, then neither `M₅` nor
`univ \ M₅` can satisfy `S ∈ Bad 0 ∧ A.preimage S [a] ∈ Bad 0`. -/
theorem not_mem_bad1_of_preimage_eq_compl {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (a : α) (Bad0 : Finset (Finset Q))
    (hnc : ∀ S ∈ Bad0, Finset.univ \ S ∉ Bad0)
    {M₅ : Finset Q} (hswap : A.preimage M₅ [a] = Finset.univ \ M₅) :
    ¬(M₅ ∈ Bad0 ∧ A.preimage M₅ [a] ∈ Bad0) ∧
    ¬(Finset.univ \ M₅ ∈ Bad0 ∧ A.preimage (Finset.univ \ M₅) [a] ∈ Bad0) := by
  constructor
  · rintro ⟨h1, h2⟩; rw [hswap] at h2; exact hnc M₅ h1 h2
  · rintro ⟨h1, h2⟩
    have hpre_c : A.preimage (Finset.univ \ M₅) [a] = M₅ := by
      have hc : A.preimage (Finset.univ \ M₅) [a] = Finset.univ \ A.preimage M₅ [a] := by
        ext q; simp [Aut.mem_preimage]
      rw [hc, hswap, Finset.sdiff_sdiff_eq_self (Finset.subset_univ M₅)]
    rw [hpre_c] at h2
    exact hnc M₅ h2 h1

/-- **Discovery 16 (Closed-Subset Obstruction for the Dimension-Jump Lemma)**:
In a synchronizing automaton `A`, there cannot exist a nonempty proper subset `K ⊂ Q` such that
every letter `σ : α` maps `K` into `K` and preserves `|(A.preimage (Q \ K) [σ])| = |Q \ K|`. -/
theorem not_closed_subset_of_preimage_compl_card {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (hsync : A.IsSync) {K : Finset Q}
    (hK1 : 1 ≤ K.card) (hKlt : K.card < Fintype.card Q)
    (hclosed : ∀ σ : α, ∀ q ∈ K, A.step q σ ∈ K)
    (hcard_c : ∀ σ : α, (A.preimage (Finset.univ \ K) [σ]).card = (Finset.univ \ K).card) :
    False := by
  classical
  have hclosed_c : ∀ σ : α, ∀ q ∈ Finset.univ \ K, A.step q σ ∈ Finset.univ \ K := by
    intro σ
    have hsub : A.preimage (Finset.univ \ K) [σ] ⊆ Finset.univ \ K := by
      intro q hq
      rw [Aut.mem_preimage, Aut.eval_singleton] at hq
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, fun hqK => ?_⟩
      exact (Finset.mem_sdiff.mp hq).2 (hclosed σ q hqK)
    have heq : A.preimage (Finset.univ \ K) [σ] = Finset.univ \ K :=
      Finset.eq_of_subset_of_card_le hsub (by have := hcard_c σ; omega)
    intro q hq
    rw [← heq, Aut.mem_preimage, Aut.eval_singleton] at hq
    exact hq
  have hword_K : ∀ w : List α, ∀ q ∈ K, A.eval q w ∈ K := by
    intro w; induction w with
    | nil => intro q hq; exact hq
    | cons σ u ih => intro q hq; exact ih _ (hclosed σ q hq)
  have hword_c : ∀ w : List α, ∀ q ∈ Finset.univ \ K, A.eval q w ∈ Finset.univ \ K := by
    intro w; induction w with
    | nil => intro q hq; exact hq
    | cons σ u ih => intro q hq; exact ih _ (hclosed_c σ q hq)
  obtain ⟨w₀, hw₀⟩ := hsync
  obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hw₀
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hc_pos : 0 < (Finset.univ \ K).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨q₂, hq₂⟩ := Finset.card_pos.mp hc_pos
  have h1 : A.eval q₁ w₀ = q₀ := by
    have hmem : A.eval q₁ w₀ ∈ A.image Finset.univ w₀ :=
      Finset.mem_image.mpr ⟨q₁, Finset.mem_univ q₁, rfl⟩
    rw [hq₀_eq, Finset.mem_singleton] at hmem; exact hmem
  have h2 : A.eval q₂ w₀ = q₀ := by
    have hmem : A.eval q₂ w₀ ∈ A.image Finset.univ w₀ :=
      Finset.mem_image.mpr ⟨q₂, Finset.mem_univ q₂, rfl⟩
    rw [hq₀_eq, Finset.mem_singleton] at hmem; exact hmem
  have hq₀K : q₀ ∈ K := h1 ▸ hword_K w₀ q₁ hq₁
  have hq₀c : q₀ ∈ Finset.univ \ K := h2 ▸ hword_c w₀ q₂ hq₂
  exact (Finset.mem_sdiff.mp hq₀c).2 hq₀K

/-- **Discovery 16, Result #2 (`M₅` Dilemma)**:
If `W₁` has `dim W₁ ≤ 3`, `1 ∈ W₁`, `Bad1` is a complement-free family of proper nonempty subsets
in `W₁`, and `M₅` is a proper nonempty subset in `W₁` with `M₅ ∉ Bad1` and `univ \ M₅ ∉ Bad1`,
then `Bad1.card ≤ 2`! -/
theorem card_bad1_le_two_of_extra_noncomp {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (W₁ : Submodule ℚ (Q → ℚ)) (hdim : Module.finrank ℚ W₁ ≤ 3)
    (hones : (fun _ : Q => (1 : ℚ)) ∈ W₁)
    (Bad1 : Finset (Finset Q))
    (hproper : ∀ S ∈ Bad1, 1 ≤ S.card ∧ S.card < Fintype.card Q)
    (hsub : ∀ S ∈ Bad1, indQ S ∈ W₁)
    (hnc : ∀ S ∈ Bad1, Finset.univ \ S ∉ Bad1)
    {M₅ : Finset Q} (hM₅_proper : 1 ≤ M₅.card ∧ M₅.card < Fintype.card Q)
    (hM₅_W : indQ M₅ ∈ W₁) (hM₅_not : M₅ ∉ Bad1) (hM₅c_not : Finset.univ \ M₅ ∉ Bad1) :
    Bad1.card ≤ 2 := by
  classical
  have hnc_ins : ∀ S ∈ insert M₅ Bad1, Finset.univ \ S ∉ insert M₅ Bad1 := by
    intro S hS hSc
    rcases Finset.mem_insert.mp hS with rfl | hSB
    · rcases Finset.mem_insert.mp hSc with heq | hScB
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hqc : q ∈ Finset.univ \ S := heq.symm ▸ hq
        exact (Finset.mem_sdiff.mp hqc).2 hq
      · exact hM₅c_not hScB
    · rcases Finset.mem_insert.mp hSc with heq | hScB
      · have hS_eq : S = Finset.univ \ M₅ := by
          rw [← heq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
        exact hM₅c_not (hS_eq ▸ hSB)
      · exact hnc S hSB hScB
  have hbound := card_noncomp_01_le_pow W₁ (by omega : 1 ≤ 3) hdim hones (insert M₅ Bad1)
    (fun S hS => by rcases Finset.mem_insert.mp hS with rfl | hSB; exact hM₅_proper; exact hproper S hSB)
    (fun S hS => by rcases Finset.mem_insert.mp hS with rfl | hSB; exact hM₅_W; exact hsub S hSB)
    hnc_ins
  rw [Finset.card_insert_of_notMem hM₅_not] at hbound
  omega

end Discoveries15And16

/-! ### Discovery 20: Sharp Generalized Nested Orbit Cap -/

section SharpNestedOrbitCap

/-- **Discovery 20 (Sharp Generalized Nested Orbit Cap)**:
Along any strictly cardinality-increasing chain `T : Fin s → Finset Q` (`2 ≤ |T i| < n`),
if `c i ≤ m(|T i|)` (where `m k = |Bad₀ ∩ {|X| = k}|`) and orbits of length `c i - 1 - j`
stay inside `Bad_j`, then for EVERY `j : ℕ`:
`∑ i, c i ≤ (∑ k ∈ Finset.Ico 2 (Fintype.card Q), min j (Bad₀.filter (·.card = k)).card) + Bad_j.card`. -/
theorem nested_orbit_cap_sharp {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync)
    {s : ℕ} (T : Fin s → Finset Q) (c : Fin s → ℕ)
    (hT_rng : ∀ i, 2 ≤ (T i).card ∧ (T i).card < Fintype.card Q)
    (hT_inj : Function.Injective (fun i => (T i).card))
    (j : ℕ) (Bad₀ Bad_j : Finset (Finset Q))
    (hcap0 : ∀ i : Fin s, c i ≤ (Bad₀.filter (fun X => X.card = (T i).card)).card)
    (horb : ∀ i : Fin s, j < c i → ∀ w : List α, w.length ≤ c i - 1 - j →
      (A.preimage (T i) w).card = (T i).card ∧ A.preimage (T i) w ∈ Bad_j) :
    ∑ i : Fin s, c i ≤
      (∑ k ∈ Finset.Ico 2 (Fintype.card Q),
        min j (Bad₀.filter (fun X => X.card = k)).card) + Bad_j.card := by
  classical
  let orb : Fin s → Finset (Finset Q) := fun i =>
    if j < c i then preimageReach A (T i) (c i - 1 - j) else ∅
  have hsub : ∀ i : Fin s, orb i ⊆ Bad_j := by
    intro i X hX
    dsimp only [orb] at hX
    split_ifs at hX with hlt
    · rw [mem_preimageReach_iff] at hX
      obtain ⟨w, hw, rfl⟩ := hX
      exact (horb i hlt w hw).2
    · exact absurd hX (Finset.notMem_empty X)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) orb := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    dsimp only [orb] at hX₁ hX₂
    split_ifs at hX₁ with h1
    · split_ifs at hX₂ with h2
      · rw [mem_preimageReach_iff] at hX₁ hX₂
        obtain ⟨w₁, hw₁, rfl⟩ := hX₁
        obtain ⟨w₂, hw₂, heq⟩ := hX₂
        have hc1 := (horb i₁ h1 w₁ hw₁).1
        have hc2 := (horb i₂ h2 w₂ hw₂).1
        rw [heq] at hc2
        exact hne (hT_inj (hc1.symm.trans hc2))
      · exact Finset.notMem_empty X hX₂
    · exact Finset.notMem_empty X hX₁
  have hci_le : ∀ i : Fin s,
      c i ≤ min j (Bad₀.filter (fun X => X.card = (T i).card)).card + (orb i).card := by
    intro i
    dsimp only [orb]
    by_cases hlt : j < c i
    · rw [if_pos hlt]
      have hgrow := preimage_orbit_growth A hsync (by have := (hT_rng i).1; omega)
        (hT_rng i).2 (c i - 1 - j) (fun w hw => (horb i hlt w hw).1)
      have h0 := hcap0 i
      omega
    · rw [if_neg hlt, Finset.card_empty, add_zero]
      exact le_min (Nat.le_of_not_lt hlt) (hcap0 i)
  have hsum_orb : ∑ i : Fin s, (orb i).card ≤ Bad_j.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hsub i)
  have hsum_min :
      ∑ i : Fin s, min j (Bad₀.filter (fun X => X.card = (T i).card)).card ≤
      ∑ k ∈ Finset.Ico 2 (Fintype.card Q),
        min j (Bad₀.filter (fun X => X.card = k)).card := by
    rw [← Finset.sum_image (f := fun k => min j (Bad₀.filter (fun X => X.card = k)).card)
      (g := fun i : Fin s => (T i).card) (fun i _ i' _ h => hT_inj h)]
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    exact Finset.mem_Ico.mpr (hT_rng i)
  calc ∑ i : Fin s, c i
      ≤ ∑ i : Fin s,
          (min j (Bad₀.filter (fun X => X.card = (T i).card)).card + (orb i).card) :=
        Finset.sum_le_sum fun i _ => hci_le i
    _ = (∑ i : Fin s, min j (Bad₀.filter (fun X => X.card = (T i).card)).card) +
          ∑ i : Fin s, (orb i).card := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add hsum_min hsum_orb

end SharpNestedOrbitCap

/-! ### Discovery 21: Universal Singleton-Complement `n`-Extensibility (All Cycle-Balanced Automata) -/

section SingletonComplExtensibility

private lemma card_preimage_eq_of_a_inv_pub {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) {a : α} (hbal : IsCycleBalanced A a) {S : Finset Q}
    (hinv : A.preimage S [a] = S) (σ : α) :
    (A.preimage S [σ]).card = S.card := by
  classical
  have hstep_mem : ∀ q ∈ S, A.step q a ∈ S := fun q hq => by
    have h1 : q ∈ A.preimage S [a] := hinv.symm ▸ hq
    simpa [Aut.mem_preimage] using h1
  have horb_sub : ∀ q ∈ S, orbit A a q ⊆ S := fun q hq r hr => by
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨k, rfl⟩ := hr
    induction k with
    | zero => simpa using hq
    | succ k ihk => rw [List.replicate_succ', Aut.eval_append]; exact hstep_mem _ ihk
  have horb_symm : ∀ {q r : Q}, r ∈ orbit A a q → q ∈ orbit A a r := by
    intro q r hr
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨k, hk⟩ := hr
    have hbij_m : ∀ m : ℕ, Function.Bijective (fun x => A.eval x (List.replicate m a)) := fun m => by
      induction m with
      | zero => exact Function.bijective_id
      | succ m ih =>
        have : (fun x => A.eval x (List.replicate (m + 1) a)) =
            (fun x => A.eval x (List.replicate m a)) ∘ (fun x => A.step x a) := by
          ext x; rw [List.replicate_succ]; rfl
        rw [this]; exact ih.comp hbal.1
    have hnotinj : ¬ Function.Injective
        (fun i : Fin (Fintype.card Q + 1) => A.eval q (List.replicate i.1 a)) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
    unfold Function.Injective at hnotinj; push_neg at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ A.eval q (List.replicate d a) = q := by
      have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
          A.eval q (List.replicate k₁ a) = A.eval q (List.replicate k₂ a) →
          A.eval q (List.replicate (k₂ - k₁) a) = q := fun k₁ k₂ hlt hEq => by
        apply (hbij_m k₁).1; dsimp only
        rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hEq.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hij_eq⟩
      · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
    obtain ⟨d, hd1, hd_eq⟩ := hex_d
    have hmul : ∀ t : ℕ, A.eval q (List.replicate (t * d) a) = q := fun t => by
      induction t with
      | zero => simp
      | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hd_eq]
    refine ⟨(k + 1) * d - k, ?_⟩
    rw [← hk, ← Aut.eval_append, ← List.replicate_add, Nat.add_sub_cancel' (by nlinarith), hmul]
  let Orbs : Finset (Finset Q) := S.image (orbit A a)
  have hOrbs_disj : (Orbs : Set (Finset Q)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨q₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]; intro x hx₁ hx₂; apply hne
    ext y
    have htr : ∀ {u v w : Q}, v ∈ orbit A a u → w ∈ orbit A a v → w ∈ orbit A a u := by
      intro u v w huv hvw
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at huv hvw ⊢
      obtain ⟨k₁, hk₁⟩ := huv; obtain ⟨k₂, hk₂⟩ := hvw
      exact ⟨k₁ + k₂, by rw [List.replicate_add, Aut.eval_append, hk₁, hk₂]⟩
    have h12 : q₂ ∈ orbit A a q₁ := htr hx₁ (horb_symm hx₂)
    exact ⟨fun hy => htr (horb_symm h12) hy, fun hy => htr h12 hy⟩
  have hS_eq : S = Orbs.biUnion id := by
    ext q; simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun hq => ⟨orbit A a q, ⟨q, hq, rfl⟩, by simp [orbit]; exact ⟨0, rfl⟩⟩,
           fun ⟨_, ⟨p, hp, rfl⟩, hqp⟩ => horb_sub p hp hqp⟩
  have hpre_eq : A.preimage S [σ] = Orbs.biUnion (fun O => A.preimage O [σ]) := by
    ext q; simp only [Aut.mem_preimage, Finset.mem_biUnion]; rw [hS_eq, Finset.mem_biUnion]; simp
  have hpre_disj : (Orbs : Set (Finset Q)).PairwiseDisjoint (fun O => A.preimage O [σ]) := by
    intro O₁ hO₁ O₂ hO₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    exact Finset.disjoint_left.mp (hOrbs_disj hO₁ hO₂ hne)
      ((Aut.mem_preimage A).mp hq₁) ((Aut.mem_preimage A).mp hq₂)
  rw [hpre_eq, Finset.card_biUnion hpre_disj]
  conv_rhs => rw [hS_eq, Finset.card_biUnion hOrbs_disj]
  refine Finset.sum_congr rfl fun O hO => ?_
  rcases Finset.mem_image.mp hO with ⟨q, _, rfl⟩
  exact hbal.2 σ q

/-- **Discovery 21 (Universal Singleton-Complement `n`-Extensibility)**:
In ANY synchronizing automaton `A` on `n ≥ 2` states cycle-balanced for ANY bijection `a`
(arbitrary order, arbitrary rank, arbitrary alphabet), EVERY subset of size `n - 1`
extends to `Finset.univ` in length `≤ n` (i.e. `∀ q, ∃ w, |w| ≤ n ∧ A.preimage {q} w = ∅`). -/
theorem singleton_compl_n_extensible {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) {a : α} (hbal : IsCycleBalanced A a)
    (hn2 : 2 ≤ Fintype.card Q) (q₀ : Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q ∧ A.preimage {q₀} w = ∅ := by
  classical
  let n := Fintype.card Q
  let T : ℕ → Finset Q := fun k =>
    Finset.univ.filter (fun q => ∃ w : List α, w.length ≤ k ∧ A.preimage {q} w = ∅)
  have hT_mono : ∀ k, T k ⊆ T (k + 1) := fun k q hq => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨w, hw, h0⟩ := hq; exact ⟨w, by omega, h0⟩
  have hT1_pos : 1 ≤ (T 1).card := by
    obtain ⟨b, hb⟩ := A.exists_nonbijective_letter hsync (by omega)
    have hnotsurj : ¬ Function.Surjective (fun q => A.step q b) := fun hs =>
      hb (Finite.surjective_iff_bijective.mp hs)
    unfold Function.Surjective at hnotsurj; push_neg at hnotsurj
    obtain ⟨z₀, hz₀⟩ := hnotsurj
    refine Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, [b], by simp, ?_⟩⟩
    ext p; simp [Aut.mem_preimage, hz₀ p]
  have hstrict : ∀ k, 1 ≤ k → (T k).card < n → (T k).card < (T (k + 1)).card := by
    intro k hk1 hlt
    by_contra hnot
    have heq : T k = T (k + 1) :=
      Finset.eq_of_subset_of_card_le (hT_mono k) (by omega)
    have hT1_sub : T 1 ⊆ T k := by
      clear heq hnot hlt
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; exact Finset.Subset.rfl
        · exact (ih (by omega)).trans (hT_mono m)
    have hK1 : 1 ≤ (T k).card := le_trans hT1_pos (Finset.card_le_card hT1_sub)
    have ha_inv : A.preimage (T k) [a] = T k := by
      have hsub_c : A.preimage (Finset.univ \ T k) [a] ⊆ Finset.univ \ T k := by
        intro p hp
        rw [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_sdiff] at hp
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpT => ?_⟩
        have hpT' := (Finset.mem_filter.mp hpT).2
        obtain ⟨w, hw, h0⟩ := hpT'
        apply hp.2
        rw [heq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w ++ [a], by simp; omega, ?_⟩
        rw [← Aut.preimage_append]
        have hsing : A.preimage {A.step p a} [a] = {p} := by
          ext x; simp only [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_singleton]
          exact ⟨fun h => hbal.1.1 h, fun h => h ▸ rfl⟩
        rw [hsing]; exact h0
      have hcard_a : (A.preimage (Finset.univ \ T k) [a]).card = (Finset.univ \ T k).card := by
        refine Finset.card_bij (fun q _ => A.step q a)
          (fun q hq => by simpa [Aut.mem_preimage] using hq)
          (fun _ _ _ _ h => hbal.1.1 h) ?_
        intro r hr; obtain ⟨q, hq⟩ := hbal.1.2 r
        exact ⟨q, by simp [Aut.mem_preimage, hq, hr], hq⟩
      have heq_c : A.preimage (Finset.univ \ T k) [a] = Finset.univ \ T k :=
        Finset.eq_of_subset_of_card_le hsub_c (le_of_eq hcard_a.symm)
      ext q
      have := Finset.ext_iff.mp heq_c q
      simp only [Aut.mem_preimage, Finset.mem_sdiff, Finset.mem_univ, true_and] at this ⊢
      tauto
    have hcard_c : ∀ σ : α,
        (A.preimage (Finset.univ \ T k) [σ]).card = (Finset.univ \ T k).card := by
      intro σ
      have h1 := card_preimage_eq_of_a_inv_pub A hbal ha_inv σ
      have hcomp : A.preimage (Finset.univ \ T k) [σ] = Finset.univ \ A.preimage (T k) [σ] := by
        ext p; simp [Aut.mem_preimage]
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, h1]
    have hclosed : ∀ σ : α, ∀ p ∈ T k, A.step p σ ∈ T k := by
      intro σ
      have hge1 : ∀ q ∈ Finset.univ \ T k, 1 ≤ (A.preimage {q} [σ]).card := by
        intro q hq
        by_contra h0
        have hemp : A.preimage {q} [σ] = ∅ := Finset.card_eq_zero.mp (by omega)
        have hq1 : q ∈ T 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ q, [σ], by simp, hemp⟩
        exact (Finset.mem_sdiff.mp hq).2 (hT1_sub hq1)
      have hsum_eq : ∑ q ∈ Finset.univ \ T k, (A.preimage {q} [σ]).card =
          ∑ _q ∈ Finset.univ \ T k, 1 := by
        have hpart : ∑ q ∈ Finset.univ \ T k, (A.preimage {q} [σ]).card =
            (A.preimage (Finset.univ \ T k) [σ]).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp [Aut.mem_preimage]
          · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro p hx hy
            simp only [Aut.mem_preimage, Finset.mem_singleton] at hx hy
            exact hxy (hx.symm.trans hy)
        rw [hpart, hcard_c σ, Finset.sum_const, smul_eq_mul, mul_one]
      have hall1 : ∀ q ∈ Finset.univ \ T k, (A.preimage {q} [σ]).card = 1 := fun q hq =>
        ((Finset.sum_eq_sum_iff_of_le (fun x hx => hge1 x hx)).mp hsum_eq.symm q hq).symm
      intro p hpT
      by_contra hnotT
      have hmem_c : A.step p σ ∈ Finset.univ \ T k := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩
      have h1 := hall1 (A.step p σ) hmem_c
      have hsing : A.preimage {A.step p σ} [σ] = {p} := by
        have hpm : p ∈ A.preimage {A.step p σ} [σ] := by simp [Aut.mem_preimage]
        exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpm) (by simp [h1])).symm
      obtain ⟨w, hw, h0⟩ := (Finset.mem_filter.mp hpT).2
      apply hnotT
      rw [heq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w ++ [σ], by simp; omega, ?_⟩
      rw [← Aut.preimage_append, hsing]; exact h0
    exact not_closed_subset_of_preimage_compl_card A hsync hK1 hlt hclosed hcard_c
  have hgrow : ∀ k, 1 ≤ k → k ≤ n → k ≤ (T k).card := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact hT1_pos
      · have hm_ge := ih (by omega) (by omega)
        by_cases hlt : (T m).card < n
        · have := hstrict m (by omega) hlt; omega
        · have hle := Finset.card_le_card (hT_mono m); omega
  have hTn : T n = Finset.univ := Finset.eq_univ_of_card (T n) (by
    have h1 := hgrow n (by omega) le_rfl
    have h2 : (T n).card ≤ n := Finset.card_le_univ (T n)
    omega)
  have hq_mem : q₀ ∈ T n := hTn ▸ Finset.mem_univ q₀
  exact (Finset.mem_filter.mp hq_mem).2

end SingletonComplExtensibility

/-! ### Complete Order-4 Balanced Černý Theorem in 10 Lines (Replacing 1,148 Legacy Lines!) -/

/-- **COMPLETE Order-4 Balanced Černý Theorem for ALL `n ≥ 1`** (10-line corollary of
`order_prime_sq_balanced_cerny_orbit` with `p = 2`, since `2^2 + 1 = 5 ≤ n` for all `n ≥ 5`
and `n = 4` is Dubuc!). -/
theorem order_four_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 4 a) = q)
    (hbal : IsCycleBalanced A a) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  apply order_prime_sq_balanced_cerny_orbit A hsync a 2 Nat.prime_two hord hbal
  intro _ hV4_ne _
  obtain ⟨q₀, hinj⟩ := exists_prime_sq_cycle_of_Vp2_ne_bot A a 2 Nat.prime_two hbal.1 hord hV4_ne
  have hge4 : 4 ≤ Fintype.card Q := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa using h
  by_cases hn4 : Fintype.card Q = 4
  · exact Or.inl hn4
  · exact Or.inr ⟨by omega, by omega⟩

/-! ### Free Reduction to Strongly Connected + Order 8 (Non-Minimal) & Order 10 (`dim ≥ 7`) -/

section StronglyConnectedAndOrder8_10

/-- **Free Reduction to Strongly Connected (`isCycleBalanced_restrict`)**:
If `A` is cycle-balanced for `a` and `C : Finset Q` is closed under all letters, then the
restricted automaton `A.restrict C hclosed` is ALSO cycle-balanced for `a`! -/
theorem isCycleBalanced_restrict {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) {a : α} (hbal : IsCycleBalanced A a)
    (C : Finset Q) (hclosed : ∀ q ∈ C, ∀ σ : α, A.step q σ ∈ C) :
    IsCycleBalanced (A.restrict C hclosed) a := by
  classical
  have hbij_res : Function.Bijective (fun q : C => (A.restrict C hclosed).step q a) := by
    apply Finite.injective_iff_bijective.mp
    intro q₁ q₂ h
    exact Subtype.ext (hbal.1.1 (congrArg Subtype.val h))
  refine ⟨hbij_res, fun σ q₀ => ?_⟩
  -- For every `q : C`, the `a`-orbit in `A.restrict C hclosed` maps bijectively onto `orbit A a q.1`
  have horb_val : ∀ q : C,
      (orbit (A.restrict C hclosed) a q).image Subtype.val = orbit A a q.1 := by
    intro q; ext x
    simp only [Finset.mem_image, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨k, hk⟩, rfl⟩
      exact ⟨k, by rw [← A.restrict_eval C hclosed q (List.replicate k a), hk]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(A.restrict C hclosed).eval q (List.replicate k a), ⟨k, rfl⟩,
        A.restrict_eval C hclosed q (List.replicate k a)⟩
  have horb_card : ∀ q : C, (orbit (A.restrict C hclosed) a q).card = (orbit A a q.1).card := by
    intro q
    rw [← horb_val q, Finset.card_image_of_injective _ Subtype.val_injective]
  have hpre_le : ∀ q : C,
      ((A.restrict C hclosed).preimage (orbit (A.restrict C hclosed) a q) [σ]).card ≤
      (orbit (A.restrict C hclosed) a q).card := by
    intro q
    have hsub : ((A.restrict C hclosed).preimage (orbit (A.restrict C hclosed) a q) [σ]).image
        Subtype.val ⊆ A.preimage (orbit A a q.1) [σ] := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Aut.mem_preimage] at hy ⊢
      rw [← horb_val q]
      exact Finset.mem_image.mpr ⟨_, hy, A.restrict_eval C hclosed y [σ]⟩
    calc ((A.restrict C hclosed).preimage (orbit (A.restrict C hclosed) a q) [σ]).card
        = (((A.restrict C hclosed).preimage (orbit (A.restrict C hclosed) a q) [σ]).image
            Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (A.preimage (orbit A a q.1) [σ]).card := Finset.card_le_card hsub
      _ = (orbit A a q.1).card := hbal.2 σ q.1
      _ = (orbit (A.restrict C hclosed) a q).card := (horb_card q).symm
  -- Partition `Finset.univ : Finset C` into distinct `a`-orbits; their preimages partition `univ`
  let Orbs : Finset (Finset C) := Finset.univ.image (orbit (A.restrict C hclosed) a)
  have horb_symm : ∀ {q r : C}, r ∈ orbit (A.restrict C hclosed) a q →
      q ∈ orbit (A.restrict C hclosed) a r := by
    intro q r hr
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨k, hk⟩ := hr
    have hbij_m : ∀ m : ℕ, Function.Bijective (fun x : C =>
        (A.restrict C hclosed).eval x (List.replicate m a)) := fun m => by
      induction m with
      | zero => exact Function.bijective_id
      | succ m ih =>
        have : (fun x : C => (A.restrict C hclosed).eval x (List.replicate (m + 1) a)) =
            (fun x : C => (A.restrict C hclosed).eval x (List.replicate m a)) ∘
            (fun x : C => (A.restrict C hclosed).step x a) := by
          ext x; rw [List.replicate_succ]; rfl
        rw [this]; exact ih.comp hbij_res
    have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card C + 1) =>
        (A.restrict C hclosed).eval q (List.replicate i.1 a)) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
    unfold Function.Injective at hnotinj; push_neg at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ (A.restrict C hclosed).eval q (List.replicate d a) = q := by
      have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
          (A.restrict C hclosed).eval q (List.replicate k₁ a) =
          (A.restrict C hclosed).eval q (List.replicate k₂ a) →
          (A.restrict C hclosed).eval q (List.replicate (k₂ - k₁) a) = q := fun k₁ k₂ hlt hEq => by
        apply (hbij_m k₁).1; dsimp only
        rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hEq.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hij_eq⟩
      · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
    obtain ⟨d, hd1, hd_eq⟩ := hex_d
    have hmul : ∀ t : ℕ, (A.restrict C hclosed).eval q (List.replicate (t * d) a) = q := fun t => by
      induction t with
      | zero => simp
      | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hd_eq]
    refine ⟨(k + 1) * d - k, ?_⟩
    rw [← hk, ← Aut.eval_append, ← List.replicate_add, Nat.add_sub_cancel' (by nlinarith), hmul]
  have hOrbs_disj : (Orbs : Set (Finset C)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨q₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]; intro x hx₁ hx₂; apply hne
    ext y
    have htr : ∀ {u v w : C}, v ∈ orbit (A.restrict C hclosed) a u →
        w ∈ orbit (A.restrict C hclosed) a v → w ∈ orbit (A.restrict C hclosed) a u := by
      intro u v w huv hvw
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at huv hvw ⊢
      obtain ⟨k₁, hk₁⟩ := huv; obtain ⟨k₂, hk₂⟩ := hvw
      exact ⟨k₁ + k₂, by rw [List.replicate_add, Aut.eval_append, hk₁, hk₂]⟩
    have h12 : q₂ ∈ orbit (A.restrict C hclosed) a q₁ := htr hx₁ (horb_symm hx₂)
    exact ⟨fun hy => htr (horb_symm h12) hy, fun hy => htr h12 hy⟩
  have huniv_eq : (Finset.univ : Finset C) = Orbs.biUnion id := by
    ext q; simp only [Orbs, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, id_eq, true_iff]
    exact ⟨orbit (A.restrict C hclosed) a q, ⟨q, trivial, rfl⟩,
      by simp [orbit]; exact ⟨0, rfl⟩⟩
  have hpre_disj : (Orbs : Set (Finset C)).PairwiseDisjoint
      (fun O => (A.restrict C hclosed).preimage O [σ]) := by
    intro O₁ hO₁ O₂ hO₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    exact Finset.disjoint_left.mp (hOrbs_disj hO₁ hO₂ hne)
      ((Aut.mem_preimage (A.restrict C hclosed)).mp hq₁)
      ((Aut.mem_preimage (A.restrict C hclosed)).mp hq₂)
  have hsum_eq : ∑ O ∈ Orbs, ((A.restrict C hclosed).preimage O [σ]).card =
      ∑ O ∈ Orbs, O.card := by
    rw [← Finset.card_biUnion hpre_disj]
    have h2 : ∑ O ∈ Orbs, O.card = (Orbs.biUnion id).card := (Finset.card_biUnion hOrbs_disj).symm
    rw [h2]
    have h1 : Orbs.biUnion (fun O => (A.restrict C hclosed).preimage O [σ]) = Finset.univ := by
      ext q; simp only [Finset.mem_biUnion, Aut.mem_preimage, Finset.mem_univ, iff_true]
      have hmem := huniv_eq ▸ Finset.mem_univ ((A.restrict C hclosed).eval q [σ])
      simpa [id_eq] using Finset.mem_biUnion.mp hmem
    rw [h1, ← huniv_eq]
  have hle_all : ∀ O ∈ Orbs, ((A.restrict C hclosed).preimage O [σ]).card ≤ O.card := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨q, _, rfl⟩
    exact hpre_le q
  exact (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq
    (orbit (A.restrict C hclosed) a q₀)
    (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩)

/-- **Order 8 Balanced Černý Theorem (All Non-Minimal Dimensions + Large `n`)**:
Closes `dim K₀' ≥ 7` (all `n`), `dim K₀' ∈ {5, 6}` (all `n ≥ 9`, covering `V₄ ⊕ V₈` and `V₂ ⊕ V₈`),
and `dim K₀' = 4` (`K₀' = V₈`, all `n ≥ 17`) in one clean 25-line theorem! -/
theorem order_eight_balanced_cerny_nonminimal {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (hbal : IsCycleBalanced A a)
    (hcase : (7 ≤ Module.finrank ℚ (K₀' A a)) ∨
             (5 ≤ Module.finrank ℚ (K₀' A a) ∧ 9 ≤ Fintype.card Q) ∨
             (4 ≤ Module.finrank ℚ (K₀' A a) ∧ 17 ≤ Fintype.card Q)) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let c : Fin 8 → ℚ := fun _ => (1 : ℚ) / 8
  have hc_pos : ∀ j, 0 < c j := fun _ => by norm_num [c]
  have hc_sum : ∑ j : Fin 8, c j = 1 := by simp [c]
  have hann : ∀ x ∈ K₀' A a, ∑ j : Fin 8, c j • R A (List.replicate j.1 a) x = 0 :=
    fun x hx => sum_orbit_annihilates_K₀' A a 8 (by decide) hord hbal x hx
  by_cases h7 : 7 ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij 7 (by decide) c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · rcases hcase with h7' | ⟨hd5, hn9⟩ | ⟨hd4, hn17⟩
    · omega
    · let e := 7 - Module.finrank ℚ (K₀' A a)
      have he1 : 1 ≤ e := by dsimp only [e]; omega
      have he_le : e + 1 ≤ 3 := by dsimp only [e]; omega
      have hpow : 2 ^ (e + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he_le
      exact master_balanced_version_A_excess_orbit A hsync a hbij 7 e (by decide) he1 c
        hc_pos hc_sum hann (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)
    · let e := 7 - Module.finrank ℚ (K₀' A a)
      have he1 : 1 ≤ e := by dsimp only [e]; omega
      have he_le : e + 1 ≤ 4 := by dsimp only [e]; omega
      have hpow : 2 ^ (e + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) he_le
      exact master_balanced_version_A_excess_orbit A hsync a hbij 7 e (by decide) he1 c
        hc_pos hc_sum hann (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

/-- **Order 10 Balanced Černý Theorem (`dim K₀' ≥ 7`)**:
Closes `dim K₀' ≥ 9` (all `n`) and `dim K₀' ∈ {7, 8}` (all `n ≥ 11`) via
`master_balanced_version_A_excess_orbit` (`D = 9, e ≤ 2 ⇒ 2^3 + 1 = 9 ≤ 11 ≤ n`). -/
theorem order_ten_balanced_cerny_of_dim_ge_7 {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    (hbal : IsCycleBalanced A a)
    (hdim : 7 ≤ Module.finrank ℚ (K₀' A a))
    (hn : 9 ≤ Module.finrank ℚ (K₀' A a) ∨ 11 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let c : Fin 10 → ℚ := fun _ => (1 : ℚ) / 10
  have hc_pos : ∀ j, 0 < c j := fun _ => by norm_num [c]
  have hc_sum : ∑ j : Fin 10, c j = 1 := by simp [c]
  have hann : ∀ x ∈ K₀' A a, ∑ j : Fin 10, c j • R A (List.replicate j.1 a) x = 0 :=
    fun x hx => sum_orbit_annihilates_K₀' A a 10 (by decide) hord hbal x hx
  by_cases h9 : 9 ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij 9 (by decide) c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · have hn11 : 11 ≤ Fintype.card Q := hn.resolve_left h9
    let e := 9 - Module.finrank ℚ (K₀' A a)
    have he1 : 1 ≤ e := by dsimp only [e]; omega
    have he_le : e + 1 ≤ 3 := by dsimp only [e]; omega
    have hpow : 2 ^ (e + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he_le
    exact master_balanced_version_A_excess_orbit A hsync a hbij 9 e (by decide) he1 c
      hc_pos hc_sum hann (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

end StronglyConnectedAndOrder8_10

/-! ### Order 12 Optimal `AllCoeffsPos` Polynomials (`{4, 6}`, `{12}`, `{2, 3, 12}`) & High-Dim Closure -/

section OrderTwelveDiscoveries

/-- Explicit degree-6 `AllCoeffsPos` multiple of `Φ_4(X) * Φ_6(X)`:
`P_{4,6}(X) = (X^2 + 1)(X^2 - X + 1)(X + 1)^2 = X^6 + X^5 + X^4 + 2 X^3 + X^2 + X + 1`. -/
noncomputable def polyP46 : Polynomial ℚ :=
  X ^ 6 + X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1

lemma polyP46_eq_mul :
    polyP46 = (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X + 1) ^ 2 := by
  unfold polyP46; ring

lemma natDegree_polyP46 : polyP46.natDegree = 6 := by
  have hle : polyP46.natDegree ≤ 6 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyP46, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X, Polynomial.coeff_one]
    have h6 : N ≠ 6 := by omega
    have h5 : N ≠ 5 := by omega
    have h4 : N ≠ 4 := by omega
    have h3 : N ≠ 3 := by omega
    have h2 : N ≠ 2 := by omega
    have h1 : 1 ≠ N := by omega
    have h0 : N ≠ 0 := by omega
    simp [h6, h5, h4, h3, h2, h1, h0]
  have htop : polyP46.coeff 6 ≠ 0 := by
    simp [polyP46, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop)

lemma allCoeffsPos_polyP46 : AllCoeffsPos polyP46 := by
  have hne : polyP46 ≠ 0 := by
    intro h0; have := natDegree_polyP46; rw [h0, Polynomial.natDegree_zero] at this; omega
  refine ⟨hne, fun k hk => ?_⟩
  rw [natDegree_polyP46] at hk
  interval_cases k <;>
    simp [polyP46, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- **Order 12 `{4, 6}` Theorem**:
If `K₀'` is annihilated by `Φ_4(R[a]) * Φ_6(R[a])` (`(R[a]^2 + I)(R[a]^2 - R[a] + I)`),
`4 ≤ dim K₀'`, and `n ≥ 9` (or `6 ≤ dim K₀'`), then Černý's bound holds! -/
theorem order_twelve_phi4_phi6_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hann46 : ∀ x ∈ K₀' A a,
      Polynomial.aeval (R A [a]) ((X ^ 2 + 1 : Polynomial ℚ) * (X ^ 2 - X + 1)) x = 0)
    (hdim : 4 ≤ Module.finrank ℚ (K₀' A a))
    (hn : 6 ≤ Module.finrank ℚ (K₀' A a) ∨ 9 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hann : ∀ x ∈ K₀' A a, Polynomial.aeval (R A [a]) polyP46 x = 0 := by
    intro x hx
    rw [polyP46_eq_mul, mul_comm _ ((X + 1 : Polynomial ℚ) ^ 2), map_mul]
    change (Polynomial.aeval (R A [a]) ((X + 1 : Polynomial ℚ) ^ 2))
      ((Polynomial.aeval (R A [a]) ((X ^ 2 + 1 : Polynomial ℚ) * (X ^ 2 - X + 1))) x) = 0
    rw [hann46 x hx, map_zero]
  by_cases h6 : 6 ≤ Module.finrank ℚ (K₀' A a)
  · exact cerny_of_allCoeffsPos_annihilator A hsync a hbij polyP46 allCoeffsPos_polyP46
      (by rw [natDegree_polyP46]; omega) hann (by rw [natDegree_polyP46]; exact h6)
  · have hn9 : 9 ≤ Fintype.card Q := hn.resolve_left h6
    let c : Fin 7 → ℚ := fun j => polyP46.coeff j.1 / 8
    have hc_pos : ∀ j : Fin 7, 0 < c j := fun j => by
      have h := allCoeffsPos_polyP46.2 j.1 (by rw [natDegree_polyP46]; omega)
      dsimp only [c]; positivity
    have hc_sum : ∑ j : Fin 7, c j = 1 := by
      simp only [c, Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num [polyP46, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 7, c j • R A (List.replicate j.1 a) x = 0 := by
      intro x hx
      have h0 := hann x hx
      have haeval : Polynomial.aeval (R A [a]) polyP46 x =
          ∑ j : Fin 7, polyP46.coeff j.1 • R A (List.replicate j.1 a) x := by
        have hpow_R : ∀ k : ℕ, (R A [a]) ^ k = R A (List.replicate k a) := fun k => by
          induction k with
          | zero => simp [R_nil]; rfl
          | succ k ih =>
            rw [pow_succ', ih, List.replicate_succ', R_append]; rfl
        rw [Polynomial.aeval_eq_sum_range' (show polyP46.natDegree < 7 by rw [natDegree_polyP46]; omega)]
        rw [LinearMap.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        rw [LinearMap.smul_apply, hpow_R j.1]
      rw [haeval] at h0
      have hsc : ∑ j : Fin 7, c j • R A (List.replicate j.1 a) x =
          ((1 : ℚ) / 8) • ∑ j : Fin 7, polyP46.coeff j.1 • R A (List.replicate j.1 a) x := by
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro j _
        dsimp only [c]; rw [smul_smul]; ring_nf
      rw [hsc, h0, smul_zero]
    let e := 6 - Module.finrank ℚ (K₀' A a)
    have he1 : 1 ≤ e := by dsimp only [e]; omega
    have he_le : e + 1 ≤ 3 := by dsimp only [e]; omega
    have hpow : 2 ^ (e + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he_le
    exact master_balanced_version_A_excess_orbit A hsync a hbij 6 e (by decide) he1 c
      hc_pos hc_sum hann_c (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

/-- Explicit degree-9 `AllCoeffsPos` multiple of `Φ_{12}(X) = X^4 - X^2 + 1` (lifting `F_6(X^2) * (1 + X)`):
`F_{12}(X) = 2 X^9 + 2 X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + 2 X + 2`. -/
noncomputable def polyF12 : Polynomial ℚ :=
  2 * X ^ 9 + 2 * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 2 * X + 2

lemma polyF12_eq_mul :
    polyF12 = (X ^ 4 - X ^ 2 + 1) * (2 * X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 2 * X + 2) := by
  unfold polyF12; ring

lemma natDegree_polyF12 : polyF12.natDegree = 9 := by
  have hle : polyF12.natDegree ≤ 9 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyF12, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X, show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
    have h9 : N ≠ 9 := by omega
    have h8 : N ≠ 8 := by omega
    have h7 : N ≠ 7 := by omega
    have h6 : N ≠ 6 := by omega
    have h5 : N ≠ 5 := by omega
    have h4 : N ≠ 4 := by omega
    have h3 : N ≠ 3 := by omega
    have h2 : N ≠ 2 := by omega
    have h1 : 1 ≠ N := by omega
    have h0 : N ≠ 0 := by omega
    simp [Polynomial.coeff_X, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have htop : polyF12.coeff 9 ≠ 0 := by
    simp [polyF12, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop)

lemma allCoeffsPos_polyF12 : AllCoeffsPos polyF12 := by
  have hne : polyF12 ≠ 0 := by
    intro h0; have := natDegree_polyF12; rw [h0, Polynomial.natDegree_zero] at this; omega
  refine ⟨hne, fun k hk => ?_⟩
  rw [natDegree_polyF12] at hk
  interval_cases k <;>
    simp [polyF12, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]

/-- **Order 12 High-Dim Closure (`dim K₀' ≥ 9` for `n ≥ 13`)**:
Closes `{2,3,4,6,12}` (all `n`) and `{2,3,4,12}`, `{2,3,6,12}`, `{2,4,6,12}`, `{3,4,6,12}`
for all `n ≥ 13` (with `n = 12` Dubuc)! -/
theorem order_twelve_balanced_cerny_of_dim_ge_9 {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 12 a) = q)
    (hbal : IsCycleBalanced A a)
    (hdim : 9 ≤ Module.finrank ℚ (K₀' A a))
    (hn : 11 ≤ Module.finrank ℚ (K₀' A a) ∨ 13 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let c : Fin 12 → ℚ := fun _ => (1 : ℚ) / 12
  have hc_pos : ∀ j, 0 < c j := fun _ => by norm_num [c]
  have hc_sum : ∑ j : Fin 12, c j = 1 := by simp [c]
  have hann : ∀ x ∈ K₀' A a, ∑ j : Fin 12, c j • R A (List.replicate j.1 a) x = 0 :=
    fun x hx => sum_orbit_annihilates_K₀' A a 12 (by decide) hord hbal x hx
  by_cases h11 : 11 ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij 11 (by decide) c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · have hn13 : 13 ≤ Fintype.card Q := hn.resolve_left h11
    let e := 11 - Module.finrank ℚ (K₀' A a)
    have he1 : 1 ≤ e := by dsimp only [e]; omega
    have he_le : e + 1 ≤ 3 := by dsimp only [e]; omega
    have hpow : 2 ^ (e + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he_le
    exact master_balanced_version_A_excess_orbit A hsync a hbij 11 e (by decide) he1 c
      hc_pos hc_sum hann (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

/-- **Bloco 2.1**: Optimal degree-9 `AllCoeffsPos` polynomial for `{2, 3, 12}` (and `{3, 12}`):
`P_{2,3,12}(X) = (X + 1)(X^2 + X + 1)(X^4 - X^2 + 1)(2 X^2 - X + 2)
  = 2 X^9 + 3 X^8 + 2 X^7 + X^6 + X^5 + X^4 + X^3 + 2 X^2 + 3 X + 2`. -/
noncomputable def polyP2312 : Polynomial ℚ :=
  2 * X ^ 9 + 3 * X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 2 * X ^ 2 + 3 * X + 2

lemma polyP2312_eq_mul :
    polyP2312 = (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1) * (2 * X ^ 2 - X + 2) := by
  unfold polyP2312; ring

lemma natDegree_polyP2312 : polyP2312.natDegree = 9 := by
  have hle : polyP2312.natDegree ≤ 9 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyP2312, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
    have h9 : N ≠ 9 := by omega
    have h8 : N ≠ 8 := by omega
    have h7 : N ≠ 7 := by omega
    have h6 : N ≠ 6 := by omega
    have h5 : N ≠ 5 := by omega
    have h4 : N ≠ 4 := by omega
    have h3 : N ≠ 3 := by omega
    have h2 : N ≠ 2 := by omega
    have h1 : 1 ≠ N := by omega
    have h0 : N ≠ 0 := by omega
    simp [Polynomial.coeff_X, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have htop : polyP2312.coeff 9 ≠ 0 := by
    simp [polyP2312, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop)

lemma allCoeffsPos_polyP2312 : AllCoeffsPos polyP2312 := by
  have hne : polyP2312 ≠ 0 := by
    intro h0; have := natDegree_polyP2312; rw [h0, Polynomial.natDegree_zero] at this; omega
  refine ⟨hne, fun k hk => ?_⟩
  rw [natDegree_polyP2312] at hk
  interval_cases k <;>
    simp [polyP2312, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]

/-- **Bloco 2.2**: Optimal degree-10 `AllCoeffsPos` polynomial for `{2, 6, 12}` (and `{6, 12}`):
`P_{2,6,12}(X) = (X + 1)(X^2 - X + 1)(X^4 - X^2 + 1)(2 X^3 + 3 X^2 + 3 X + 2)
  = 2 X^10 + 3 X^9 + X^8 + X^7 + 2 X^6 + 2 X^5 + 2 X^4 + X^3 + X^2 + 3 X + 2`. -/
noncomputable def polyP2612 : Polynomial ℚ :=
  2 * X ^ 10 + 3 * X ^ 9 + X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + X ^ 2 +
    3 * X + 2

lemma polyP2612_eq_mul :
    polyP2612 = (X + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1) *
      (2 * X ^ 3 + 3 * X ^ 2 + 3 * X + 2) := by
  unfold polyP2612; ring

lemma natDegree_polyP2612 : polyP2612.natDegree = 10 := by
  have hle : polyP2612.natDegree ≤ 10 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyP2612, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
    have h10 : N ≠ 10 := by omega
    have h9 : N ≠ 9 := by omega
    have h8 : N ≠ 8 := by omega
    have h7 : N ≠ 7 := by omega
    have h6 : N ≠ 6 := by omega
    have h5 : N ≠ 5 := by omega
    have h4 : N ≠ 4 := by omega
    have h3 : N ≠ 3 := by omega
    have h2 : N ≠ 2 := by omega
    have h1 : 1 ≠ N := by omega
    have h0 : N ≠ 0 := by omega
    simp [Polynomial.coeff_X, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have htop : polyP2612.coeff 10 ≠ 0 := by
    simp [polyP2612, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop)

lemma allCoeffsPos_polyP2612 : AllCoeffsPos polyP2612 := by
  have hne : polyP2612 ≠ 0 := by
    intro h0; have := natDegree_polyP2612; rw [h0, Polynomial.natDegree_zero] at this; omega
  refine ⟨hne, fun k hk => ?_⟩
  rw [natDegree_polyP2612] at hk
  interval_cases k <;>
    simp [polyP2612, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C]

end OrderTwelveDiscoveries

/-! ### Bloco 3: Universal Cycle Existence (`exists_orbit_multiple_of_cyclotomic_ne_bot`) -/

section UniversalCycleExistence

/-- **Bloco 3.1 (Universal Cycle Existence from Cyclotomic Kernel)**:
If `a` is a bijection on `Q` and `K₀' A a ⊓ ker (Φ_d (R A [a])) ≠ ⊥` (`1 ≤ d`),
then there exists `q₀ : Q` whose `a`-orbit size is divisible by `d`
(in particular, `d ≤ (orbit A a q₀).card ≤ Fintype.card Q`). -/
theorem exists_orbit_multiple_of_cyclotomic_ne_bot {Q α : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q]
    (A : Aut Q α) (a : α) (hbij : Function.Bijective (fun q => A.step q a))
    {d : ℕ} (hd : 1 ≤ d)
    (hne : K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic d ℚ)) ≠ ⊥) :
    ∃ q₀ : Q, d ∣ (orbit A a q₀).card := by
  classical
  -- Pick nonzero `v ∈ K₀' ⊓ ker (Φ_d (R A [a]))` and `q₀ : Q` with `v q₀ ≠ 0`.
  have hex_v : ∃ v ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic d ℚ)),
      v ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hne (eq_bot_iff.mpr hall)
  obtain ⟨v, ⟨_, hv_ker⟩, hv_ne⟩ := hex_v
  have hex_q : ∃ q₀ : Q, v q₀ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv_ne (funext hall)
  obtain ⟨q₀, hq₀⟩ := hex_q
  refine ⟨q₀, ?_⟩
  -- Let `O = orbit A a q₀`, `k = O.card ≥ 1`.
  set O := orbit A a q₀
  set k := O.card
  have hq₀_mem : q₀ ∈ O := by simp [O, orbit]; exact ⟨0, rfl⟩
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨q₀, hq₀_mem⟩
  -- Restrict `v` to `O`: `w q = if q ∈ O then v q else 0`.
  let w : Q → ℚ := fun q => if q ∈ O then v q else 0
  have hw_ne : w ≠ 0 := by
    intro h0; have := congrFun h0 q₀; simp [w, hq₀_mem] at this; exact hq₀ this
  -- `O` is `a`-invariant (`q ∈ O ↔ A.step q a ∈ O`), so `R A [a]` commutes with restriction to `O`!
  have hO_step : ∀ q : Q, q ∈ O ↔ A.step q a ∈ O := by
    intro q
    simp only [O, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + 1, by rw [List.replicate_succ', Aut.eval_append]; rfl⟩
    · rintro ⟨t, ht⟩
      -- Since `a` is a bijection on finite `Q`, `q₀` is periodic under `a`
      have hnotinj : ¬ Function.Injective
          (fun i : Fin (Fintype.card Q + 1) => A.eval q₀ (List.replicate i.1 a)) := fun hinj => by
        have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
      unfold Function.Injective at hnotinj; push_neg at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hbij_m : ∀ m : ℕ, Function.Bijective (fun x => A.eval x (List.replicate m a)) := fun m => by
        induction m with
        | zero => exact Function.bijective_id
        | succ m ih =>
          have : (fun x => A.eval x (List.replicate (m + 1) a)) =
              (fun x => A.eval x (List.replicate m a)) ∘ (fun x => A.step x a) := by
            ext x; rw [List.replicate_succ]; rfl
          rw [this]; exact ih.comp hbij
      have hex_per : ∃ p : ℕ, 1 ≤ p ∧ A.eval q₀ (List.replicate p a) = q₀ := by
        have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
            A.eval q₀ (List.replicate k₁ a) = A.eval q₀ (List.replicate k₂ a) →
            A.eval q₀ (List.replicate (k₂ - k₁) a) = q₀ := fun k₁ k₂ hlt hEq => by
          apply (hbij_m k₁).1; dsimp only
          rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hEq.symm
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hij_eq⟩
        · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
      obtain ⟨p, hp1, hp_eq⟩ := hex_per
      cases t with
      | zero =>
        refine ⟨p - 1, ?_⟩
        apply hbij.1
        change A.step (A.eval q₀ (List.replicate (p - 1) a)) a = A.step q a
        rw [← ht]
        have h1 : A.step (A.eval q₀ (List.replicate (p - 1) a)) a = A.eval q₀ (List.replicate p a) := by
          rw [show p = (p - 1) + 1 by omega, List.replicate_succ', Aut.eval_append]; rfl
        rw [h1, hp_eq]; rfl
      | succ t' =>
        refine ⟨t', ?_⟩
        apply hbij.1
        change A.step (A.eval q₀ (List.replicate t' a)) a = A.step q a
        rw [← ht, List.replicate_succ', Aut.eval_append]; rfl
  -- For any `P : Polynomial ℚ`, `aeval (R A [a]) P w` equals `(aeval (R A [a]) P v)` restricted to `O`
  have hR_restrict : ∀ (f : Q → ℚ),
      R A [a] (fun q => if q ∈ O then f q else 0) = fun q => if q ∈ O then R A [a] f q else 0 := by
    intro f; ext q
    simp only [R, Cerny.Linear.rowAct_apply, Aut.eval_singleton]
    by_cases hqO : q ∈ O
    · simp only [hqO, ↓reduceIte]
      apply Finset.sum_congr rfl; intro p _
      by_cases hpq : A.step p a = q
      · have hpO : p ∈ O := (hO_step p).mpr (hpq ▸ hqO)
        simp only [hpq, hpO, ↓reduceIte]
      · simp only [hpq, ↓reduceIte]
    · simp only [hqO, ↓reduceIte]
      apply Finset.sum_eq_zero; intro p _
      by_cases hpq : A.step p a = q
      · have hpO : p ∉ O := fun hp => hqO (hpq ▸ (hO_step p).mp hp)
        simp only [hpq, hpO, ↓reduceIte]
      · simp only [hpq, ↓reduceIte]
  have haeval_restrict : ∀ P : Polynomial ℚ,
      Polynomial.aeval (R A [a]) P w = fun q => if q ∈ O then Polynomial.aeval (R A [a]) P v q else 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      ext q; simp only [map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂]
      split_ifs <;> ring
    | monomial n c =>
      have hpow : ∀ m : ℕ, ((R A [a]) ^ m) w = fun q => if q ∈ O then ((R A [a]) ^ m) v q else 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', Module.End.mul_apply, ihm, hR_restrict]
          rfl
      ext q
      rw [Polynomial.aeval_monomial, Module.End.mul_apply]
      change (algebraMap ℚ (Module.End ℚ (Q → ℚ)) c) (((R A [a]) ^ n) w) q =
        if q ∈ O then (algebraMap ℚ (Module.End ℚ (Q → ℚ)) c) (((R A [a]) ^ n) v) q else 0
      rw [hpow n]
      simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
        Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
  -- Hence `Φ_d (R A [a]) w = 0`!
  have hw_cyc : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic d ℚ) w = 0 := by
    rw [haeval_restrict, LinearMap.mem_ker.mp hv_ker]; ext q; simp
  -- Also `(X^k - 1) (R A [a]) w = 0` because `a^k` fixes every element of `O`!
  have hpow_k_O : ∀ q ∈ O, A.eval q (List.replicate k a) = q := by
    -- The `k = O.card` powers `q₀, a(q₀), ..., a^{k-1}(q₀)` are all in `O`; since `|O| = k`,
    -- `a^k` fixes `q₀` and hence every `q ∈ O`.
    have hbij_m : ∀ m : ℕ, Function.Bijective (fun x => A.eval x (List.replicate m a)) := fun m => by
      induction m with
      | zero => exact Function.bijective_id
      | succ m ih =>
        have : (fun x => A.eval x (List.replicate (m + 1) a)) =
            (fun x => A.eval x (List.replicate m a)) ∘ (fun x => A.step x a) := by
          ext x; rw [List.replicate_succ]; rfl
        rw [this]; exact ih.comp hbij
    -- Let `p₀` be the minimal positive period of `q₀` under `a`; then `O.card = p₀`, so `k = p₀`!
    have hex_per : ∃ p : ℕ, 1 ≤ p ∧ A.eval q₀ (List.replicate p a) = q₀ := by
      have hnotinj : ¬ Function.Injective
          (fun i : Fin (Fintype.card Q + 1) => A.eval q₀ (List.replicate i.1 a)) := fun hinj => by
        have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
      unfold Function.Injective at hnotinj; push_neg at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
          A.eval q₀ (List.replicate k₁ a) = A.eval q₀ (List.replicate k₂ a) →
          A.eval q₀ (List.replicate (k₂ - k₁) a) = q₀ := fun k₁ k₂ hlt hEq => by
        apply (hbij_m k₁).1; dsimp only
        rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hEq.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hij_eq⟩
      · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
    let p₀ := Nat.find hex_per
    obtain ⟨hp₀1, hp₀_eq⟩ := Nat.find_spec hex_per
    have hp₀_min : ∀ m : ℕ, 1 ≤ m → m < p₀ → A.eval q₀ (List.replicate m a) ≠ q₀ :=
      fun m hm1 hmlt hEq => Nat.find_min hex_per hmlt ⟨hm1, hEq⟩
    have hO_eq_img : O = (Finset.range p₀).image (fun i => A.eval q₀ (List.replicate i a)) := by
      ext x; simp only [O, orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t % p₀, Nat.mod_lt t (by omega), ?_⟩
        have hmul : ∀ q_n : ℕ, A.eval q₀ (List.replicate (q_n * p₀) a) = q₀ := fun q_n => by
          induction q_n with
          | zero => simp
          | succ q_n ih => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, ih, hp₀_eq]
        have hdiv := Nat.div_add_mod t p₀
        conv_rhs => rw [← hdiv, mul_comm p₀ (t / p₀), List.replicate_add, Aut.eval_append, hmul]
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    have hinj_p₀ : Set.InjOn (fun i => A.eval q₀ (List.replicate i a)) (Finset.range p₀) := by
      intro i hi j hj hEq
      have hi' : i < p₀ := Finset.mem_range.mp hi
      have hj' : j < p₀ := Finset.mem_range.mp hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hp₀_min (j - i) (by omega) (by omega)
        apply (hbij_m i).1; dsimp only
        rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hEq.symm
      · apply hp₀_min (i - j) (by omega) (by omega)
        apply (hbij_m j).1; dsimp only
        rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hgt)]; exact hEq
    have hk_eq : k = p₀ := by
      change O.card = p₀
      rw [hO_eq_img, Finset.card_image_of_injOn hinj_p₀, Finset.card_range]
    intro q hq
    simp only [O, orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨t, rfl⟩ := hq
    rw [hk_eq, ← Aut.eval_append, ← List.replicate_add, add_comm t p₀, List.replicate_add,
      Aut.eval_append, hp₀_eq]
  have hw_Xk : Polynomial.aeval (R A [a]) ((X : Polynomial ℚ) ^ k - 1) w = 0 := by
    have hpow_R : ∀ m : ℕ, (R A [a]) ^ m = R A (List.replicate m a) := fun m => by
      induction m with
      | zero => simp [R_nil]; rfl
      | succ m ih => rw [pow_succ', ih, List.replicate_succ', R_append]; rfl
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply, hpow_R k,
      Module.End.one_apply]
    rw [sub_eq_zero]
    ext q
    simp only [R, Cerny.Linear.rowAct_apply]
    by_cases hqO : q ∈ O
    · rw [Finset.sum_eq_single q]
      · rw [if_pos (hpow_k_O q hqO)]
      · intro p _ hpq
        by_cases hpO : p ∈ O
        · rw [hpow_k_O p hpO, if_neg hpq]
        · simp [w, hpO]
      · intro hnot; exact absurd (Finset.mem_univ q) hnot
    · simp only [w, if_neg hqO]
      apply Finset.sum_eq_zero; intro p _
      by_cases hpO : p ∈ O
      · rw [hpow_k_O p hpO, if_neg (fun (h : p = q) => hqO (h ▸ hpO))]
      · simp [hpO]
  -- Since `Φ_d` is irreducible over `ℚ` and `Φ_d (R A [a]) w = 0` with `w ≠ 0`,
  -- if `¬ (Φ_d ∣ X^k - 1)`, then `IsCoprime Φ_d (X^k - 1)`, forcing `w = 0`, contradiction!
  have hdvd_poly : Polynomial.cyclotomic d ℚ ∣ (X : Polynomial ℚ) ^ k - 1 := by
    have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by omega)
    by_contra hndvd
    have hcop : IsCoprime (Polynomial.cyclotomic d ℚ) ((X : Polynomial ℚ) ^ k - 1) :=
      hirr.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨u, u', hu⟩ := hcop
    have h1 : Polynomial.aeval (R A [a]) (1 : Polynomial ℚ) w = 0 := by
      rw [← hu, map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, hw_cyc, hw_Xk, map_zero, map_zero, add_zero]
    simp at h1
    exact hw_ne h1
  -- Finally, `Φ_d ∣ X^k - 1 = ∏_{c ∣ k} Φ_c` and `Φ_d` is irreducible ⇒ `d ∣ k`!
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk_pos ℚ] at hdvd_poly
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  have hex_c : ∃ c ∈ Nat.divisors k, Polynomial.cyclotomic d ℚ ∣ Polynomial.cyclotomic c ℚ := by
    have hdvd_prod : ∀ S : Finset ℕ, Polynomial.cyclotomic d ℚ ∣ ∏ c ∈ S, Polynomial.cyclotomic c ℚ →
        ∃ c ∈ S, Polynomial.cyclotomic d ℚ ∣ Polynomial.cyclotomic c ℚ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h1; simp only [Finset.prod_empty] at h1
        exact absurd (isUnit_of_dvd_one h1) hirr.not_isUnit
      | @insert a S ha ih =>
        intro hprod
        rw [Finset.prod_insert ha] at hprod
        rcases hirr.prime.2.2 _ _ hprod with hda | hdS
        · exact ⟨a, Finset.mem_insert_self a S, hda⟩
        · obtain ⟨c, hcS, hdc⟩ := ih hdS
          exact ⟨c, Finset.mem_insert_of_mem hcS, hdc⟩
    exact hdvd_prod (Nat.divisors k) hdvd_poly
  obtain ⟨c, hc_mem, hc_dvd⟩ := hex_c
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc_mem).1 hk_pos
  have hirr_c : Irreducible (Polynomial.cyclotomic c ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hc_pos
  -- Two monic irreducible cyclotomic polynomials with `Φ_d ∣ Φ_c` must be equal, hence `d = c ∣ k`!
  have hdeg_eq : (Polynomial.cyclotomic d ℚ).natDegree = (Polynomial.cyclotomic c ℚ).natDegree := by
    obtain ⟨u, hu⟩ := hc_dvd
    have hu_unit : IsUnit u := (hirr_c.isUnit_or_isUnit hu).resolve_left hirr.not_isUnit
    have hdeg := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero d ℚ) hu_unit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero] at hdeg
    exact hdeg.symm
  -- Even simpler: `Φ_d` and `Φ_c` are equal; if `d ≠ c`, `Φ_d * Φ_c ∣ X^(d*c) - 1`?
  -- Better: `Φ_d ∣ Φ_c` implies `d = c` via `Polynomial.cyclotomic_eq_of_dvd` or root of unity!
  -- Actually, in `ℂ`, every primitive `d`-th root of unity is a root of `Φ_d`, hence of `Φ_c`,
  -- hence has order `c`, so `d = c`!
  have hdc : d = c := by
    obtain ⟨u, hu⟩ := hc_dvd
    have hu_unit : IsUnit u := (hirr_c.isUnit_or_isUnit hu).resolve_left hirr.not_isUnit
    have hmon_d := Polynomial.cyclotomic.monic d ℚ
    have hmon_c := Polynomial.cyclotomic.monic c ℚ
    have hu_eq1 : u = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, hmon_d.leadingCoeff, hmon_c.leadingCoeff, one_mul] at hlc
      have hu0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      rw [Polynomial.leadingCoeff, hu0] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, ← hlc, map_one]
    rw [hu_eq1, mul_one] at hu
    by_contra hne_dc
    have hprod_dc := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < d * c by nlinarith) ℚ
    have hd_mem : d ∈ Nat.divisors (d * c) := Nat.mem_divisors.mpr ⟨dvd_mul_right d c, by nlinarith⟩
    have hc_mem' : c ∈ Nat.divisors (d * c) := Nat.mem_divisors.mpr ⟨dvd_mul_left c d, by nlinarith⟩
    have hsq_dvd : Polynomial.cyclotomic d ℚ * Polynomial.cyclotomic d ℚ ∣
        (X : Polynomial ℚ) ^ (d * c) - 1 := by
      have hsub : ({d, c} : Finset ℕ) ⊆ Nat.divisors (d * c) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hd_mem
        · rw [Finset.mem_singleton.mp hx]; exact hc_mem'
      have hsplit := (Finset.prod_sdiff hsub (f := fun x => Polynomial.cyclotomic x ℚ)).symm
      rw [Finset.prod_pair hne_dc, hprod_dc, hu] at hsplit
      exact ⟨∏ x ∈ Nat.divisors (d * c) \ {d, c}, Polynomial.cyclotomic x ℚ,
        by rw [hsplit, mul_comm]⟩
    -- Differentiate `X^(d*c) - 1 = Φ_d * Φ_d * q` to get `Φ_d ∣ (d*c) * X^(d*c - 1)`
    obtain ⟨q, hq⟩ := hsq_dvd
    have hderiv := congrArg Polynomial.derivative hq
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul] at hderiv
    have hdvd_deriv : Polynomial.cyclotomic d ℚ ∣
        Polynomial.C ((d * c : ℕ) : ℚ) * (X : Polynomial ℚ) ^ (d * c - 1) := by
      refine ⟨Polynomial.derivative (Polynomial.cyclotomic d ℚ) * q +
        Polynomial.cyclotomic d ℚ * Polynomial.derivative q +
        Polynomial.derivative (Polynomial.cyclotomic d ℚ) * q, ?_⟩
      rw [hderiv]; ring
    have hdvd_Xpow : Polynomial.cyclotomic d ℚ ∣ (X : Polynomial ℚ) ^ (d * c - 1) := by
      obtain ⟨r, hr⟩ := hdvd_deriv
      refine ⟨Polynomial.C (((d * c : ℕ) : ℚ)⁻¹) * r, ?_⟩
      have hne0 : ((d * c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      have h1 : Polynomial.C (((d * c : ℕ) : ℚ)⁻¹) *
          (Polynomial.C ((d * c : ℕ) : ℚ) * (X : Polynomial ℚ) ^ (d * c - 1)) =
          (X : Polynomial ℚ) ^ (d * c - 1) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne0, map_one, one_mul]
      rw [← h1, hr]; ring
    have hdvd_X : Polynomial.cyclotomic d ℚ ∣ (X : Polynomial ℚ) :=
      hirr.prime.dvd_of_dvd_pow hdvd_Xpow
    have heval0 : (Polynomial.cyclotomic d ℚ).eval 0 = 0 := by
      obtain ⟨s, hs⟩ := hdvd_X
      have h := congrArg (Polynomial.eval 0) hs
      simp only [Polynomial.eval_X, Polynomial.eval_mul] at h
      by_cases h0 : (Polynomial.cyclotomic d ℚ).eval 0 = 0
      · exact h0
      · exfalso
        -- `Φ_d ∣ X` and `Φ_d` is irreducible with `X` irreducible ⇒ `Φ_d` and `X` are associates!
        have hX_irr : Irreducible (X : Polynomial ℚ) := Polynomial.irreducible_X
        have hs_unit : IsUnit s := (hX_irr.isUnit_or_isUnit hs).resolve_left hirr.not_isUnit
        have hs_ne : s.eval 0 ≠ 0 := by
          obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hs_unit
          simpa [Polynomial.eval_C] using ha.ne_zero
        exact mul_ne_zero h0 hs_ne h.symm
    have hq0 := congrArg (Polynomial.eval 0) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul, heval0, zero_mul, zero_pow (by nlinarith : d * c ≠ 0)] at hq0
    norm_num at hq0
  rw [hdc]
  exact (Nat.mem_divisors.mp hc_mem).1

end UniversalCycleExistence

end Cerny.NewDiscoveries
