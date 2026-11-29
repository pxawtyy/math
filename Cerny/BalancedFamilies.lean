import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Cerny.Defs
import Cerny.BalancedPermutations
import Cerny.OneClusterAnnular
import Cerny.AmortizedBalanced
import Cerny.UniversalBalanced

/-!
# Infinite Families of Balanced Permutations and Order-6 Closure (`n ≤ 6` and `n ≥ 13`)

Built on top of `Cerny.UniversalBalanced`, this module proves:
1. `ker_mul_eq_sup_of_isCoprime`: universal Bézout direct-sum decomposition for `T`-invariant
   subspaces annihilated by coprime polynomials.
2. `prime_cyclotomic_support_balanced_cerny`: full Černý bound `(n - 1)^2` for ALL `n`
   whenever `K₀' A a` has support on any finite set `P` of distinct primes.
3. `order_two_prime_no_phi2p_balanced_cerny` and `order_two_prime_phip_phi2p_balanced_cerny`:
   generalization of the Order-6 theorems to EVERY odd prime `p` (`m = 2 * p`, ALL `n`).
4. `order_prime_sq_balanced_cerny`: Order `p^2` for EVERY prime `p` (all `n` in non-minimal
   cases, plus `n = p^2` and `n ≥ max (p^2 + 1) (3 * 2^p - 2*p - 1)` in the minimal `Φ_{p^2}` case).
5. `order_six_v2_v6_high_dim` (`V₂ ⊕ V₆` with `dim ≥ 4`, ALL `n`) and
   `order_six_balanced_cerny_ge_13` (COMPLETE Order 6 for all `n ≤ 6` and all `n ≥ 13`).
-/

namespace Cerny.BalancedFamilies

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced Cerny.UniversalBalanced

/-! ### 1. Universal Polynomial Decomposition, Irreducible Orbits & Positivity -/

section PolyTools

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma K₀'_inf_ker_aeval_inv {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) {a : α} (hbij : Function.Bijective (fun q => A.step q a))
    (F : Polynomial ℚ) :
    ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) F),
      R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) F) := by
  rintro x ⟨hxK, hxker⟩
  refine ⟨K₀'_R_a_inv A hbij hxK, ?_⟩
  have hx0 : Polynomial.aeval (R A [a]) F x = 0 := hxker
  change Polynomial.aeval (R A [a]) F (R A [a] x) = 0
  have hcomm : Polynomial.aeval (R A [a]) F * Polynomial.aeval (R A [a]) (Polynomial.X : Polynomial ℚ) =
      Polynomial.aeval (R A [a]) (Polynomial.X : Polynomial ℚ) * Polynomial.aeval (R A [a]) F := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hpt := congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L x) hcomm
  rw [show Polynomial.aeval (R A [a]) (Polynomial.X : Polynomial ℚ) = R A [a] by simp] at hpt
  change (Polynomial.aeval (R A [a]) F * R A [a]) x = (R A [a] * Polynomial.aeval (R A [a]) F) x at hpt
  change Polynomial.aeval (R A [a]) F (R A [a] x) =
    R A [a] (Polynomial.aeval (R A [a]) F x) at hpt
  rw [hpt, hx0, map_zero]


private lemma inf_ker_aeval_mul_left {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) (W : Submodule ℚ V) (P Q : Polynomial ℚ) :
    (W ⊓ LinearMap.ker (Polynomial.aeval T (P * Q))) ⊓
        LinearMap.ker (Polynomial.aeval T P) =
      W ⊓ LinearMap.ker (Polynomial.aeval T P) := by
  ext x
  constructor
  · rintro ⟨⟨hxW, _⟩, hxP⟩; exact ⟨hxW, hxP⟩
  · rintro ⟨hxW, hxP⟩
    refine ⟨⟨hxW, ?_⟩, hxP⟩
    have hP : Polynomial.aeval T P x = 0 := hxP
    change Polynomial.aeval T (P * Q) x = 0
    rw [mul_comm, map_mul]
    change Polynomial.aeval T Q (Polynomial.aeval T P x) = 0
    rw [hP, map_zero]

private lemma inf_ker_aeval_mul_right {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) (W : Submodule ℚ V) (P Q : Polynomial ℚ) :
    (W ⊓ LinearMap.ker (Polynomial.aeval T (P * Q))) ⊓
        LinearMap.ker (Polynomial.aeval T Q) =
      W ⊓ LinearMap.ker (Polynomial.aeval T Q) := by
  rw [mul_comm]; exact inf_ker_aeval_mul_left T W Q P

private lemma R_a_rep {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (a : α) (k : ℕ) (x : Q → ℚ) :
    R A [a] (R A (List.replicate k a) x) = R A (List.replicate (k + 1) a) x := by
  rw [← LinearMap.comp_apply, ← R_append, ← List.replicate_succ']

private lemma R_a_a {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (a : α) (x : Q → ℚ) :
    R A [a] (R A [a] x) = R A (List.replicate 2 a) x :=
  R_a_rep A a 1 x


private lemma neg_one_pow_two_mul (t : ℕ) : (-1 : ℚ) ^ (2 * t) = 1 := by
  rw [pow_mul]; norm_num

private lemma neg_one_pow_two_mul_add_one (t : ℕ) : (-1 : ℚ) ^ (2 * t + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]; ring

private lemma sum_neg_one_pow_odd (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ j = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      neg_one_pow_two_mul_add_one m,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, neg_one_pow_two_mul]
    ring

private lemma two_mul_le_three_mul_two_pow (k : ℕ) : 2 * k ≤ 3 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith


/-- Universal Bézout decomposition: if `IsCoprime P Q` in `Polynomial ℚ` and `W` is
`T`-invariant and annihilated by `P * Q`, then `W = (W ⊓ ker P(T)) ⊕ (W ⊓ ker Q(T))`. -/
lemma ker_mul_eq_sup_of_isCoprime {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) (W : Submodule ℚ V) (hTW : ∀ x ∈ W, T x ∈ W)
    {P Q : Polynomial ℚ} (hcop : IsCoprime P Q)
    (hann : ∀ x ∈ W, Polynomial.aeval T (P * Q) x = 0) :
    (W ⊓ LinearMap.ker (Polynomial.aeval T P)) ⊔ (W ⊓ LinearMap.ker (Polynomial.aeval T Q)) = W ∧
    (W ⊓ LinearMap.ker (Polynomial.aeval T P)) ⊓ (W ⊓ LinearMap.ker (Polynomial.aeval T Q)) = ⊥ := by
  have haeval_W : ∀ (F : Polynomial ℚ) {x : V}, x ∈ W → Polynomial.aeval T F x ∈ W := by
    intro F x hx
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact W.add_mem ih₁ ih₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      change (c • (T ^ k)) x ∈ W
      rw [LinearMap.smul_apply]
      have hpow : ∀ m : ℕ, (T ^ m) x ∈ W := fun m => by
        induction m with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ']; exact hTW _ ihm
      exact W.smul_mem c (hpow k)
  obtain ⟨A, B, hAB⟩ := hcop
  constructor
  · apply le_antisymm
    · exact sup_le inf_le_left inf_le_left
    · intro x hx
      have h1 : x = Polynomial.aeval T (B * Q) x + Polynomial.aeval T (A * P) x := by
        have hid : Polynomial.aeval T (A * P + B * Q) x = x := by rw [hAB, map_one]; rfl
        rw [map_add, LinearMap.add_apply, add_comm] at hid
        exact hid.symm
      rw [h1]
      refine Submodule.add_mem_sup ⟨haeval_W (B * Q) hx, ?_⟩ ⟨haeval_W (A * P) hx, ?_⟩
      · change Polynomial.aeval T P (Polynomial.aeval T (B * Q) x) = 0
        have hmul : P * (B * Q) = B * (P * Q) := by ring
        change (Polynomial.aeval T P * Polynomial.aeval T (B * Q)) x = 0
        rw [← map_mul, hmul, map_mul]
        change Polynomial.aeval T B (Polynomial.aeval T (P * Q) x) = 0
        rw [hann x hx, map_zero]
      · change Polynomial.aeval T Q (Polynomial.aeval T (A * P) x) = 0
        have hmul : Q * (A * P) = A * (P * Q) := by ring
        change (Polynomial.aeval T Q * Polynomial.aeval T (A * P)) x = 0
        rw [← map_mul, hmul, map_mul]
        change Polynomial.aeval T A (Polynomial.aeval T (P * Q) x) = 0
        rw [hann x hx, map_zero]
  · rw [eq_bot_iff]
    rintro x ⟨⟨_, hxP⟩, ⟨_, hxQ⟩⟩
    change Polynomial.aeval T P x = 0 at hxP
    change Polynomial.aeval T Q x = 0 at hxQ
    rw [Submodule.mem_bot]
    have hid : Polynomial.aeval T (A * P + B * Q) x = x := by rw [hAB, map_one]; rfl
    rw [map_add, map_mul, map_mul, LinearMap.add_apply] at hid
    change Polynomial.aeval T A (Polynomial.aeval T P x) +
      Polynomial.aeval T B (Polynomial.aeval T Q x) = x at hid
    rw [hxP, hxQ, map_zero, map_zero, add_zero] at hid
    exact hid.symm

/-- General irreducible-polynomial orbit linear independence over `ℚ`. -/
lemma irred_orbit_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) {P : Polynomial ℚ} (hirr : Irreducible P) (hdeg : 1 ≤ P.natDegree)
    {v : V} (hv : v ≠ 0) (hann : Polynomial.aeval T P v = 0) :
    LinearIndependent ℚ (fun j : Fin P.natDegree => (T ^ j.1) v) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hcoeff
  let g : Polynomial ℚ := ∑ j : Fin P.natDegree, Polynomial.C (coeff j) * Polynomial.X ^ j.1
  have hdeg_g : g.natDegree < P.natDegree := by
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]; omega
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      apply (Finset.sup_le fun j _ => ?_).trans_lt (by omega : P.natDegree - 1 < P.natDegree)
      calc (Polynomial.C (coeff j) * Polynomial.X ^ j.1).natDegree
          ≤ (Polynomial.C (coeff j)).natDegree + (Polynomial.X ^ j.1).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + j.1 := by simp
        _ ≤ P.natDegree - 1 := by omega
  have hg_eval : Polynomial.aeval T g v = 0 := by
    simp only [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact hcoeff
  let I : Ideal (Polynomial ℚ) :=
    { carrier := {F | Polynomial.aeval T F v = 0}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at *; rw [h₁, h₂, add_zero]
      smul_mem' := fun F₁ _ h₂ => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        change (Polynomial.aeval T F₁) ((Polynomial.aeval T _) v) = 0; rw [h₂, map_zero] }
  have hdvd : P ∣ g := by
    by_contra hndvd
    obtain ⟨a₁, b₁, hab⟩ := (hirr.coprime_iff_not_dvd.mpr hndvd).symm
    have h1 : (1 : Polynomial ℚ) ∈ I := by
      rw [← hab]; exact I.add_mem (I.smul_mem a₁ hg_eval) (I.smul_mem b₁ hann)
    simp [I, hv] at h1
  have hg_zero : g = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg_g
  intro j
  have hcj := congrArg (fun F : Polynomial ℚ => F.coeff j.1) hg_zero
  simp [g] at hcj
  rw [Finset.sum_eq_single j] at hcj
  · simpa [Polynomial.coeff_C_mul_X_pow] using hcj
  · intro k _ hkj
    have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hne]
  · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs

lemma natDegree_le_finrank_irred_ker {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V]
    (T : V →ₗ[ℚ] V) (W : Submodule ℚ V) (hTW : ∀ x ∈ W, T x ∈ W)
    {P : Polynomial ℚ} (hirr : Irreducible P) (hdeg : 1 ≤ P.natDegree)
    (hW_ne : W ≠ ⊥) (hann : ∀ x ∈ W, Polynomial.aeval T P x = 0) :
    P.natDegree ≤ Module.finrank ℚ W := by
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra hall; push_neg at hall; exact hW_ne (eq_bot_iff.mpr hall)
  obtain ⟨v, hvW, hv0⟩ := hex
  have hli := irred_orbit_linearIndependent T hirr hdeg hv0 (hann v hvW)
  have hpow_mem : ∀ k : ℕ, (T ^ k) v ∈ W := fun k => by
    induction k with
    | zero => simpa using hvW
    | succ k ih => rw [pow_succ']; exact hTW _ ih
  have hsub : Submodule.span ℚ (Set.range (fun j : Fin P.natDegree => (T ^ j.1) v)) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hpow_mem j.1
  calc P.natDegree = Fintype.card (Fin P.natDegree) := (Fintype.card_fin _).symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin P.natDegree => (T ^ j.1) v))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℚ W := Submodule.finrank_mono hsub

/-- All coefficients up to `natDegree` are strictly positive. -/
def AllCoeffsPos (F : Polynomial ℚ) : Prop :=
  F ≠ 0 ∧ ∀ k ≤ F.natDegree, 0 < F.coeff k

lemma allCoeffsPos_mul {F G : Polynomial ℚ} (hF : AllCoeffsPos F) (hG : AllCoeffsPos G) :
    AllCoeffsPos (F * G) := by
  have hne : F * G ≠ 0 := mul_ne_zero hF.1 hG.1
  refine ⟨hne, fun k hk => ?_⟩
  rw [Polynomial.natDegree_mul hF.1 hG.1] at hk
  rw [Polynomial.coeff_mul]
  have hnonneg : ∀ p ∈ Finset.antidiagonal k, 0 ≤ F.coeff p.1 * G.coeff p.2 := by
    intro p _
    have h1 : 0 ≤ F.coeff p.1 := by
      by_cases hp1 : p.1 ≤ F.natDegree
      · exact le_of_lt (hF.2 p.1 hp1)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h2 : 0 ≤ G.coeff p.2 := by
      by_cases hp2 : p.2 ≤ G.natDegree
      · exact le_of_lt (hG.2 p.2 hp2)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact mul_nonneg h1 h2
  let i := min k F.natDegree
  have hiF : i ≤ F.natDegree := min_le_right k F.natDegree
  have hkjG : k - i ≤ G.natDegree := by dsimp only [i]; omega
  have hmem : (i, k - i) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]; dsimp only [i]; omega
  have hpos : 0 < F.coeff i * G.coeff (k - i) := mul_pos (hF.2 i hiF) (hG.2 (k - i) hkjG)
  have hsplit := Finset.add_sum_erase (Finset.antidiagonal k)
    (fun p => F.coeff p.1 * G.coeff p.2) hmem
  have hrest : 0 ≤ ∑ p ∈ (Finset.antidiagonal k).erase (i, k - i), F.coeff p.1 * G.coeff p.2 :=
    Finset.sum_nonneg fun p hp => hnonneg p (Finset.mem_of_mem_erase hp)
  linarith

lemma allCoeffsPos_cyclotomic_prime {p : ℕ} (hp : Nat.Prime p) :
    AllCoeffsPos (Polynomial.cyclotomic p ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdef : Polynomial.cyclotomic p ℚ = ∑ j ∈ Finset.range p, Polynomial.X ^ j :=
    Polynomial.cyclotomic_prime ℚ p
  have hdeg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hne : Polynomial.cyclotomic p ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero p ℚ
  refine ⟨hne, fun k hk => ?_⟩
  rw [hdeg] at hk
  rw [hdef]
  have hkp : k < p := by have := hp.two_le; omega
  have hcoeff : (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ j).coeff k = 1 := by
    simp [Polynomial.coeff_X_pow, hkp]
  rw [hcoeff]; norm_num

lemma aeval_R_eq_sum {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (a : α) (F : Polynomial ℚ) (x : Q → ℚ) :
    Polynomial.aeval (R A [a]) F x =
      ∑ j : Fin (F.natDegree + 1), F.coeff j.1 • R A (List.replicate j.1 a) x := by
  have hF : F = ∑ j ∈ Finset.range (F.natDegree + 1),
      Polynomial.C (F.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range F]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hF]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
    LinearMap.smul_apply, R_replicate_eq_pow]

/-- Any `AllCoeffsPos` polynomial `F` (`natDegree F ≥ 1`) annihilating `K₀' A a` with
`F.natDegree ≤ dim K₀' A a` gives immediate Černý bound `(n - 1)^2` for ALL `n`! -/
theorem cerny_of_allCoeffsPos_annihilator {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (F : Polynomial ℚ) (hpos : AllCoeffsPos F) (hdeg1 : 1 ≤ F.natDegree)
    (hann : ∀ x ∈ K₀' A a, Polynomial.aeval (R A [a]) F x = 0)
    (hdim : F.natDegree ≤ Module.finrank ℚ (K₀' A a)) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  let D := F.natDegree
  let S : ℚ := ∑ j : Fin (D + 1), F.coeff j.1
  have hS_pos : 0 < S := by
    have h0 : 0 < F.coeff 0 := hpos.2 0 (Nat.zero_le _)
    have hrest : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase 0, F.coeff j.1 :=
      Finset.sum_nonneg fun j _ => le_of_lt (hpos.2 j.1 (Nat.le_of_lt_succ j.2))
    have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin (D + 1) => F.coeff j.1)
      (Finset.mem_univ (0 : Fin (D + 1)))
    change 0 < ∑ j : Fin (D + 1), F.coeff j.1
    rw [← hsp]
    change 0 < F.coeff 0 + _
    linarith
  let c : Fin (D + 1) → ℚ := fun j => F.coeff j.1 / S
  have hc_pos : ∀ j : Fin (D + 1), 0 < c j := fun j =>
    div_pos (hpos.2 j.1 (Nat.le_of_lt_succ j.2)) hS_pos
  have hc_sum : ∑ j : Fin (D + 1), c j = 1 := by
    dsimp only [c]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hS_pos)
  have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0 := by
    intro x hx
    have h0 := hann x hx
    rw [aeval_R_eq_sum] at h0
    have hsc : ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x =
        S⁻¹ • ∑ j : Fin (D + 1), F.coeff j.1 • R A (List.replicate j.1 a) x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [c]; rw [div_eq_inv_mul, mul_smul]
    rw [hsc, h0, smul_zero]
  apply BalancedPermutations.cerny_of_n_extensible A hsync
  intro T hT1 hTlt
  obtain ⟨w, hl, hg⟩ :=
    master_balanced_version_A A hsync a hbij D hdeg1 c hc_pos hc_sum hann_c hT1 hTlt
  exact ⟨w, by dsimp only [D] at hdim hl ⊢; omega, hg⟩

private lemma dubuc_of_distinct_orbit {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (m : ℕ) (hcard : Fintype.card Q = m) (hord : ∀ q : Q, A.eval q (List.replicate m a) = q)
    (q₀ : Q) (hinj : Function.Injective (fun i : Fin m => A.eval q₀ (List.replicate i.1 a))) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let orb : Finset Q := Finset.univ.image (fun i : Fin m => A.eval q₀ (List.replicate i.1 a))
  have horb_univ : orb = Finset.univ := Finset.eq_univ_of_card orb
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard])
  apply Cerny.OneClusterAnnular.dubuc_circular_bound A hsync a hbij
  intro p r
  have hp : p ∈ orb := horb_univ ▸ Finset.mem_univ p
  have hr : r ∈ orb := horb_univ ▸ Finset.mem_univ r
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
  refine ⟨m - i.1 + j.1, ?_⟩
  rw [← Aut.eval_append, ← List.replicate_add]
  have hadd : i.1 + (m - i.1 + j.1) = m + j.1 := by omega
  rw [hadd, List.replicate_add, Aut.eval_append, hord q₀]

lemma R_bij_eval_at {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) {a : α} (hbij : Function.Bijective (fun q => A.step q a))
    (k : ℕ) (x : Q → ℚ) (p : Q) :
    R A (List.replicate k a) x (A.eval p (List.replicate k a)) = x p := by
  have hbij_k : Function.Bijective (fun q => A.eval q (List.replicate k a)) := by
    induction k with
    | zero => exact Function.bijective_id
    | succ k ih =>
      have : (fun q => A.eval q (List.replicate (k + 1) a)) =
          (fun q => A.eval q (List.replicate k a)) ∘ (fun q => A.step q a) := by
        ext q; rw [List.replicate_succ]; rfl
      rw [this]; exact ih.comp hbij
  change (∑ r : Q, if A.eval r (List.replicate k a) = A.eval p (List.replicate k a) then x r else 0) = x p
  rw [Finset.sum_eq_single p]
  · simp
  · intro r _ hr; rw [if_neg (fun h => hr (hbij_k.1 h))]
  · intro h; exact absurd (Finset.mem_univ p) h

end PolyTools

/-! ### 2. Infinite Family A: Arbitrary Prime-Cyclotomic Support (ALL `n`) -/

section PrimeSupport

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Infinite Family A (`prime_cyclotomic_support_balanced_cerny`):**
If `a` is a bijection on `Q`, `P` is a nonempty finite set of distinct primes, `K₀' A a` is
annihilated by `∏ p ∈ P, Φ_p(R[a])`, and every component `K₀' ⊓ ker Φ_p(R[a])` is nontrivial,
then `rt(A) ≤ (n - 1)^2` unconditionally for ALL `n`! -/
theorem prime_cyclotomic_support_balanced_cerny [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (P : Finset ℕ) (hP_ne : P.Nonempty) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hann : ∀ x ∈ K₀' A a,
      Polynomial.aeval (R A [a]) (∏ p ∈ P, Polynomial.cyclotomic p ℚ) x = 0)
    (hcomp : ∀ p ∈ P,
      K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ)) ≠ ⊥) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hcop_pair : ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q →
      IsCoprime (Polynomial.cyclotomic p ℚ) (Polynomial.cyclotomic q ℚ) := by
    intro p q hp hq hpq
    have hirr_p := Polynomial.cyclotomic.irreducible_rat hp.pos
    have hirr_q := Polynomial.cyclotomic.irreducible_rat hq.pos
    rw [hirr_p.coprime_iff_not_dvd]
    intro hdvd
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.cyclotomic_ne_zero q ℚ)
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp, Nat.totient_prime hq] at hdeg_le
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hirr_q.isUnit_or_isUnit hu).resolve_left hirr_p.not_isUnit
    have hdeg_u : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    have hdeg_eq : (Polynomial.cyclotomic q ℚ).natDegree = (Polynomial.cyclotomic p ℚ).natDegree := by
      rw [hu, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p ℚ) hu_unit.ne_zero,
        hdeg_u, add_zero]
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp, Nat.totient_prime hq] at hdeg_eq
    have hp2 := hp.two_le; have hq2 := hq.two_le
    omega
  -- By induction on `S ⊆ P`: `∏ p ∈ S, Φ_p` has `AllCoeffsPos`, degree `∑ p ∈ S, (p - 1)`,
  -- and `∑ p ∈ S, (p - 1) ≤ finrank (K₀' ⊓ ker (∏ p ∈ S, Φ_p))`.
  have hind : ∀ S : Finset ℕ, S ⊆ P → S.Nonempty →
      AllCoeffsPos (∏ p ∈ S, Polynomial.cyclotomic p ℚ) ∧
      (∏ p ∈ S, Polynomial.cyclotomic p ℚ).natDegree = ∑ p ∈ S, (p - 1) ∧
      ∑ p ∈ S, (p - 1) ≤
        Module.finrank ℚ ↥
          (K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (∏ p ∈ S, Polynomial.cyclotomic p ℚ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
    | @insert p S hpS ih =>
      intro hsub _
      have hp : Nat.Prime p := hP_prime p (hsub (Finset.mem_insert_self p S))
      by_cases hS0 : S = ∅
      · subst hS0
        have hprod1 : ∏ q ∈ insert p ∅, Polynomial.cyclotomic q ℚ = Polynomial.cyclotomic p ℚ := by
          rw [Finset.prod_insert hpS, Finset.prod_empty, mul_one]
        have hsum1 : ∑ q ∈ insert p ∅, (q - 1) = p - 1 := by
          rw [Finset.sum_insert hpS, Finset.sum_empty, add_zero]
        rw [hprod1, hsum1]
        refine ⟨allCoeffsPos_cyclotomic_prime hp,
          by rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp], ?_⟩
        have htot := totient_le_finrank_cyclotomic_ker (R A [a]) _
          (K₀'_inf_ker_aeval_inv A hbij (Polynomial.cyclotomic p ℚ)) hp.pos
          (hcomp p (hsub (Finset.mem_insert_self p ∅))) (fun _ hx => hx.2)
        rwa [Nat.totient_prime hp] at htot
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have hS_sub : S ⊆ P := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        obtain ⟨hposS, hdegS, hfrS⟩ := ih hS_sub hS_ne
        have hpos_p := allCoeffsPos_cyclotomic_prime hp
        have hpos_all : AllCoeffsPos (∏ q ∈ insert p S, Polynomial.cyclotomic q ℚ) := by
          rw [Finset.prod_insert hpS]; exact allCoeffsPos_mul hpos_p hposS
        have hdeg_all : (∏ q ∈ insert p S, Polynomial.cyclotomic q ℚ).natDegree =
            ∑ q ∈ insert p S, (q - 1) := by
          rw [Finset.prod_insert hpS, Polynomial.natDegree_mul hpos_p.1 hposS.1,
            Polynomial.natDegree_cyclotomic, Nat.totient_prime hp, hdegS, Finset.sum_insert hpS]
        refine ⟨hpos_all, hdeg_all, ?_⟩
        let W_all := K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a])
          (Polynomial.cyclotomic p ℚ * ∏ q ∈ S, Polynomial.cyclotomic q ℚ))
        have hTW_all : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ * ∏ q ∈ S, Polynomial.cyclotomic q ℚ)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ * ∏ q ∈ S, Polynomial.cyclotomic q ℚ)) := K₀'_inf_ker_aeval_inv A hbij (Polynomial.cyclotomic p ℚ * ∏ q ∈ S, Polynomial.cyclotomic q ℚ)
        have hcop_pS : IsCoprime (Polynomial.cyclotomic p ℚ) (∏ q ∈ S, Polynomial.cyclotomic q ℚ) :=
          IsCoprime.prod_right fun q hq =>
            hcop_pair hp (hP_prime q (hS_sub hq)) (fun hEq => hpS (hEq ▸ hq))
        obtain ⟨hsup, hinf⟩ := ker_mul_eq_sup_of_isCoprime (R A [a]) W_all hTW_all hcop_pS
          (fun _ hx => hx.2)
        have hWp_eq : _ := inf_ker_aeval_mul_left (R A [a]) (K₀' A a) (Polynomial.cyclotomic p ℚ) (∏ q ∈ S, Polynomial.cyclotomic q ℚ)
        have hWS_eq : _ := inf_ker_aeval_mul_right (R A [a]) (K₀' A a) (Polynomial.cyclotomic p ℚ) (∏ q ∈ S, Polynomial.cyclotomic q ℚ)
        have hfr_p : p - 1 ≤ Module.finrank ℚ ↥
            (K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ))) := by
          have hTWp : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ)) := K₀'_inf_ker_aeval_inv A hbij (Polynomial.cyclotomic p ℚ)
          have htot := totient_le_finrank_cyclotomic_ker (R A [a]) _ hTWp hp.pos
            (hcomp p (hsub (Finset.mem_insert_self p S))) (fun _ hx => hx.2)
          rwa [Nat.totient_prime hp] at htot
        have hsum_fr := Submodule.finrank_sup_add_finrank_inf_eq
          (W_all ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ)))
          (W_all ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (∏ q ∈ S, Polynomial.cyclotomic q ℚ)))
        rw [hsup, hinf, finrank_bot, add_zero, hWp_eq, hWS_eq] at hsum_fr
        rw [Finset.sum_insert hpS, Finset.prod_insert hpS]
        change (p - 1) + ∑ q ∈ S, (q - 1) ≤ Module.finrank ℚ W_all
        omega
  obtain ⟨hposP, hdegP, hfrP⟩ := hind P Finset.Subset.rfl hP_ne
  have hdeg1 : 1 ≤ (∏ p ∈ P, Polynomial.cyclotomic p ℚ).natDegree := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    have h1 : p₀ - 1 ≤ ∑ p ∈ P, (p - 1) :=
      Finset.single_le_sum (fun (q : ℕ) (_ : q ∈ P) => Nat.zero_le (q - 1)) hp₀
    have hp0_2 := (hP_prime p₀ hp₀).two_le
    omega
  have hdim_le : Module.finrank ℚ ↥
      (K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (∏ p ∈ P, Polynomial.cyclotomic p ℚ))) ≤
      Module.finrank ℚ (K₀' A a) := Submodule.finrank_mono inf_le_left
  exact cerny_of_allCoeffsPos_annihilator A hsync a hbij
    (∏ p ∈ P, Polynomial.cyclotomic p ℚ) hposP hdeg1 hann (by omega)

end PrimeSupport

/-! ### 3. Infinite Family B: Order `2 * p` for EVERY Odd Prime `p` (ALL `n`) -/

section OrderTwoPrime

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Explicit polynomial `Q_{2p}(X) = ∑_{j < p} (-1)^j X^j = Φ_p(-X)` for odd prime `p`. -/
noncomputable def polyPhi2p (p : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range p, Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ j

/-- Explicit polynomial `Φ_p(X) = ∑_{j < p} X^j` for prime `p`. -/
noncomputable def polyPhip (p : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ j

/-- Components `V_p` and `V_{2p}` of `K₀' A a`. -/
noncomputable def Vp (A : Aut Q α) (a : α) (p : ℕ) : Submodule ℚ (Q → ℚ) :=
  K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p))

noncomputable def V2p (A : Aut Q α) (a : α) (p : ℕ) : Submodule ℚ (Q → ℚ) :=
  K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhi2p p))

private lemma polyPhip_eq_cyclotomic {p : ℕ} (hp : Nat.Prime p) :
    polyPhip p = Polynomial.cyclotomic p ℚ := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact (Polynomial.cyclotomic_prime ℚ p).symm

private lemma polyPhi2p_eq_comp_neg {p : ℕ} (hp : Nat.Prime p) :
    polyPhi2p p = (Polynomial.cyclotomic p ℚ).comp (-Polynomial.X) := by
  rw [← polyPhip_eq_cyclotomic hp]
  simp only [polyPhi2p, polyPhip, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
    mul_pow, ← map_pow]

private lemma irreducible_polyPhi2p {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (polyPhi2p p) := by
  rw [polyPhi2p_eq_comp_neg hp]
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let σ : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := fun F => F.comp (-Polynomial.X)
      invFun := fun F => F.comp (-Polynomial.X)
      left_inv := fun F => by simp [Polynomial.comp_assoc]
      right_inv := fun F => by simp [Polynomial.comp_assoc]
      map_mul' := fun F G => Polynomial.mul_comp F G (-Polynomial.X)
      map_add' := fun F G => by rw [Polynomial.add_comp] }
  exact (MulEquiv.irreducible_iff σ.toMulEquiv).mpr hirr

private lemma natDegree_polyPhi2p {p : ℕ} (hp : Nat.Prime p) :
    (polyPhi2p p).natDegree = p - 1 := by
  rw [polyPhi2p_eq_comp_neg hp, Polynomial.natDegree_comp,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
    Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]

private lemma X_add_one_mul_polyPhi2p {p : ℕ} (hp_odd : p % 2 = 1) :
    (Polynomial.X + 1) * polyPhi2p p = Polynomial.X ^ p + 1 := by
  dsimp only [polyPhi2p]
  rw [add_mul, one_mul, Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range p, Polynomial.X * (Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ j) =
      ∑ j ∈ Finset.range p, Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
  rw [h1]
  have htel : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ (j + 1)) +
      (∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ j) =
      Polynomial.C ((-1 : ℚ) ^ m) * Polynomial.X ^ (m + 1) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun j => Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ (j + 1)) (n := k + 1)]
      rw [Finset.sum_range_succ (f := fun j => Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ j) (n := k + 1)]
      have hC : Polynomial.C ((-1 : ℚ) ^ (k + 1)) = -Polynomial.C ((-1 : ℚ) ^ k) := by
        rw [pow_succ, mul_neg_one, map_neg]
      have hcancel : Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k + 1) +
          Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 1) = 0 := by
        rw [hC]; ring
      calc _ = ((∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ (j + 1)) +
                (∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.X ^ j)) +
                Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 2) +
                Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 1) := by
                  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
                  abel
        _ = (Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k + 1) + 1) +
            Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 2) +
            Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 1) := by rw [ih]
        _ = (Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k + 1) +
            Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 1)) +
            Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 2) + 1 := by ring
        _ = Polynomial.C ((-1 : ℚ) ^ (k + 1)) * Polynomial.X ^ (k + 2) + 1 := by
            rw [hcancel, zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  rw [htel (2 * m), neg_one_pow_two_mul m, map_one, one_mul]

private lemma polyPhip_mul_X_pow_add_one (p : ℕ) :
    polyPhip p * (Polynomial.X ^ p + 1) = ∑ k ∈ Finset.range (2 * p), Polynomial.X ^ k := by
  dsimp only [polyPhip]
  rw [mul_add, mul_one, Finset.sum_mul]
  have hsplit : ∑ k ∈ Finset.range (2 * p), (Polynomial.X : Polynomial ℚ) ^ k =
      (∑ j ∈ Finset.range p, Polynomial.X ^ j) +
      ∑ j ∈ Finset.range p, Polynomial.X ^ (j + p) := by
    rw [show 2 * p = p + p by omega, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
  rw [hsplit, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => (pow_add Polynomial.X j p).symm

/-- Any nonzero `v ∈ V2p A a p` (for odd prime `p`) forces a `2 * p`-cycle of `a`. -/
lemma exists_two_prime_cycle_of_V2p_ne_bot (A : Aut Q α) (a : α)
    (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate (2 * p) a) = q)
    (hV2p : V2p A a p ≠ ⊥) :
    ∃ q₀ : Q, Function.Injective (fun i : Fin (2 * p) => A.eval q₀ (List.replicate i.1 a)) := by
  have hex : ∃ v ∈ V2p A a p, v ≠ 0 := by
    by_contra hall; push_neg at hall; exact hV2p (eq_bot_iff.mpr hall)
  obtain ⟨v, hv, hv0⟩ := hex
  have hv_ann : Polynomial.aeval (R A [a]) (polyPhi2p p) v = 0 := hv.2
  have hTp_ann : R A (List.replicate p a) v + v = 0 := by
    have hmul := congrArg (fun F => Polynomial.aeval (R A [a]) F v) (X_add_one_mul_polyPhi2p hp_odd)
    have hL : Polynomial.aeval (R A [a]) ((Polynomial.X + 1) * polyPhi2p p) v = 0 := by
      rw [map_mul]
      change Polynomial.aeval (R A [a]) (Polynomial.X + 1)
        (Polynomial.aeval (R A [a]) (polyPhi2p p) v) = 0
      rw [hv_ann, map_zero]
    have hR : Polynomial.aeval (R A [a]) ((Polynomial.X : Polynomial ℚ) ^ p + 1) v = R A (List.replicate p a) v + v := by
      rw [map_add, map_pow, Polynomial.aeval_X, map_one, LinearMap.add_apply, R_replicate_eq_pow]
      rfl
    exact hR.symm.trans (hmul.symm.trans hL)
  have hex_q0 : ∃ q₀ : Q, v q₀ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv0 (funext hall)
  obtain ⟨q₀, hq0_ne⟩ := hex_q0
  refine ⟨q₀, ?_⟩
  by_contra hninj
  unfold Function.Injective at hninj; push_neg at hninj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hninj
  have hbij_k : ∀ k : ℕ, Function.Bijective (fun q => A.eval q (List.replicate k a)) := fun k => by
    induction k with
    | zero => exact Function.bijective_id
    | succ k ih =>
      have : (fun q => A.eval q (List.replicate (k + 1) a)) =
          (fun q => A.eval q (List.replicate k a)) ∘ (fun q => A.step q a) := by
        ext q; rw [List.replicate_succ]; rfl
      rw [this]; exact ih.comp hbij
  have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      A.eval q₀ (List.replicate k₁ a) = A.eval q₀ (List.replicate k₂ a) →
      A.eval q₀ (List.replicate (k₂ - k₁) a) = q₀ := by
    intro k₁ k₂ hlt heq
    have h1 : A.eval (A.eval q₀ (List.replicate (k₂ - k₁) a)) (List.replicate k₁ a) =
        A.eval q₀ (List.replicate k₁ a) := by
      rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq.symm
    exact (hbij_k k₁).1 h1
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d < 2 * p ∧ A.eval q₀ (List.replicate d a) = q₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, by omega, hcancel i.1 j.1 hlt hij_eq⟩
    · exact ⟨i.1 - j.1, by omega, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
  obtain ⟨d, hd1, hd_lt, hd_eq⟩ := hex_d
  have heval_mod : ∀ t : ℕ, A.eval q₀ (List.replicate (t * d) a) = q₀ := fun t => by
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hd_eq]
  have heval_2p : ∀ t : ℕ, A.eval q₀ (List.replicate (t * (2 * p)) a) = q₀ := fun t => by
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hord q₀]
  let g := Nat.gcd d (2 * p)
  have hg_dvd : g ∣ 2 * p := Nat.gcd_dvd_right d (2 * p)
  have hg_lt : g < 2 * p := lt_of_le_of_lt (Nat.gcd_le_left (2 * p) (by omega)) hd_lt
  have hg_fix : A.eval q₀ (List.replicate g a) = q₀ := by
    have hpow_g : ∀ m₁ m₂ : ℕ, A.eval q₀ (List.replicate m₁ a) = q₀ →
        A.eval q₀ (List.replicate m₂ a) = q₀ →
        A.eval q₀ (List.replicate (Nat.gcd m₁ m₂) a) = q₀ := by
      intro m₁
      induction m₁ using Nat.strong_induction_on with
      | ind m₁ ih =>
        intro m₂ hm₁ hm₂
        by_cases h0 : m₁ = 0
        · subst h0; simpa using hm₂
        · rw [Nat.gcd_rec]
          apply ih (m₂ % m₁) (Nat.mod_lt m₂ (by omega)) m₁ ?_ hm₁
          have hdiv : m₂ = (m₂ / m₁) * m₁ + m₂ % m₁ := (Nat.div_add_mod' m₂ m₁).symm
          have hmul : ∀ t : ℕ, A.eval q₀ (List.replicate (t * m₁) a) = q₀ := fun t => by
            induction t with
            | zero => simp
            | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hm₁]
          rw [hdiv, List.replicate_add, Aut.eval_append, hmul] at hm₂
          exact hm₂
    exact hpow_g d (2 * p) hd_eq (hord q₀)
  have hp_fix_contra : A.eval q₀ (List.replicate p a) = q₀ → False := by
    intro hp_fix
    have hR := R_bij_eval_at A hbij p v q₀
    rw [hp_fix] at hR
    have h0 := congrFun hTp_ann q₀
    simp only [Pi.add_apply, Pi.zero_apply, hR] at h0
    exact hq0_ne (by linarith)
  have h2_fix_contra : A.eval q₀ (List.replicate 2 a) = q₀ → False := by
    intro h2_fix
    have h2_even : ∀ t : ℕ, A.eval q₀ (List.replicate (2 * t) a) = q₀ := fun t => by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, List.replicate_add, Aut.eval_append, iht, h2_fix]
    have hp_eq_step : A.eval q₀ (List.replicate p a) = A.step q₀ a := by
      rw [show p = 2 * (p / 2) + 1 by omega, List.replicate_add, Aut.eval_append, h2_even (p / 2)]
      rfl
    have hstep_v : v (A.step q₀ a) = -v q₀ := by
      have hR := R_bij_eval_at A hbij p v q₀
      rw [hp_eq_step] at hR
      have h0 := congrFun hTp_ann (A.step q₀ a)
      simp only [Pi.add_apply, Pi.zero_apply, hR] at h0
      linarith
    have hRj_q0 : ∀ j : ℕ, R A (List.replicate j a) v q₀ = (-1 : ℚ) ^ j * v q₀ := by
      intro j
      rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · have hR := R_bij_eval_at A hbij (2 * t) v q₀
        rw [h2_even t] at hR
        rw [hR, neg_one_pow_two_mul t, one_mul]
      · have hodd_step : A.eval (A.step q₀ a) (List.replicate (2 * t + 1) a) = q₀ := by
          have h1 : A.eval q₀ (List.replicate (2 * (t + 1)) a) = q₀ := h2_even (t + 1)
          rw [show 2 * (t + 1) = 1 + (2 * t + 1) by omega, List.replicate_add, Aut.eval_append] at h1
          exact h1
        have hR := R_bij_eval_at A hbij (2 * t + 1) v (A.step q₀ a)
        rw [hodd_step, hstep_v] at hR
        rw [hR, neg_one_pow_two_mul_add_one t]; ring
    have h0 : ∑ j ∈ Finset.range p, (-1 : ℚ) ^ j *
        ((Polynomial.aeval (R A [a])) ((Polynomial.X : Polynomial ℚ) ^ j)) v q₀ = 0 := by
      have h := congrFun hv_ann q₀
      simpa only [polyPhi2p, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, LinearMap.smul_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ← map_pow] using h
    have hterm : ∀ j ∈ Finset.range p,
        (-1 : ℚ) ^ j * ((Polynomial.aeval (R A [a])) ((Polynomial.X : Polynomial ℚ) ^ j)) v q₀ = v q₀ := fun j _ => by
      rw [map_pow, Polynomial.aeval_X, R_replicate_eq_pow A a j, hRj_q0 j, ← mul_assoc, ← mul_pow]
      have hneg : ((-1 : ℚ) * (-1 : ℚ)) ^ j = 1 := by norm_num
      rw [hneg, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact hq0_ne ((mul_eq_zero.mp h0).resolve_left hp0)
  have hcases : g ∣ p ∨ g ∣ 2 := by
    by_cases h2g : 2 ∣ g
    · obtain ⟨k, hg_eq⟩ := h2g
      have hg_dvd' : 2 * k ∣ 2 * p := by simpa [hg_eq] using hg_dvd
      have hkp : k ∣ p := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hg_dvd'
      rcases (Nat.dvd_prime hp).mp hkp with hk1 | hk1
      · right
        rw [hg_eq, hk1]
      · rw [hg_eq, hk1] at hg_lt
        omega
    · left
      have hcop2 : Nat.Coprime g 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2g |>.symm
      exact hcop2.dvd_of_dvd_mul_left hg_dvd
  have hpow_g : ∀ k : ℕ, A.eval q₀ (List.replicate (k * g) a) = q₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ihk => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, ihk, hg_fix]
  rcases hcases with ⟨k, hk⟩ | ⟨k, hk⟩
  · apply hp_fix_contra
    rw [hk, mul_comm]
    exact hpow_g k
  · apply h2_fix_contra
    rw [hk, mul_comm]
    exact hpow_g k

/-- Direct-sum decomposition `K₀' = V₂ ⊕ (Vp ⊕ V2p)` for ANY odd prime `p`. -/
lemma order_two_prime_decomp (A : Aut Q α) (a : α)
    (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hord : ∀ q : Q, A.eval q (List.replicate (2 * p) a) = q)
    (hbal : IsCycleBalanced A a) :
    V₂ A a ⊔ (Vp A a p ⊔ V2p A a p) = K₀' A a ∧
    Vp A a p ⊓ V2p A a p = ⊥ ∧
    V₂ A a ⊓ (Vp A a p ⊔ V2p A a p) = ⊥ := by
  have hbij := hbal.1
  have hV2_eq : V₂ A a = K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) ((Polynomial.X : Polynomial ℚ) + 1)) := by
    ext x; simp [V₂, LinearMap.mem_ker]
  have hann_all : ∀ x ∈ K₀' A a,
      Polynomial.aeval (R A [a]) ((Polynomial.X + 1) * (polyPhip p * polyPhi2p p)) x = 0 := by
    intro x hx
    have hmul : (Polynomial.X + 1) * (polyPhip p * polyPhi2p p) =
        ∑ k ∈ Finset.range (2 * p), Polynomial.X ^ k := by
      calc (Polynomial.X + 1) * (polyPhip p * polyPhi2p p)
          = polyPhip p * ((Polynomial.X + 1) * polyPhi2p p) := by ring
        _ = polyPhip p * (Polynomial.X ^ p + 1) := by rw [X_add_one_mul_polyPhi2p hp_odd]
        _ = ∑ k ∈ Finset.range (2 * p), Polynomial.X ^ k := polyPhip_mul_X_pow_add_one p
    rw [hmul, map_sum]
    simp only [map_pow, Polynomial.aeval_X, LinearMap.coe_sum, Finset.sum_apply]
    have h0 := sum_orbit_annihilates_K₀' A a (2 * p) (by have := hp.two_le; omega) hord hbal x hx
    rw [← Finset.smul_sum, smul_eq_zero] at h0
    have hne : (1 : ℚ) / ((2 * p : ℕ) : ℚ) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (by have := hp.two_le; omega))
    have hsum0 := h0.resolve_left hne
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun j _ => by rw [R_replicate_eq_pow]).trans hsum0
  have hirr2 : Irreducible (Polynomial.X + 1 : Polynomial ℚ) := by
    have h2 : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.cyclotomic 2 ℚ := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Polynomial.cyclotomic_prime ℚ 2, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_comm]
    rw [h2]; exact Polynomial.cyclotomic.irreducible_rat (by decide)
  have hirr_p : Irreducible (polyPhip p) := by
    rw [polyPhip_eq_cyclotomic hp]; exact Polynomial.cyclotomic.irreducible_rat hp.pos
  have hirr_2p : Irreducible (polyPhi2p p) := irreducible_polyPhi2p hp
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_em1 : (polyPhip p).eval (-1) = 1 := by
    dsimp only [polyPhip]
    rw [poly_eval_sum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [show p = 2 * (p / 2) + 1 by omega]; exact sum_neg_one_pow_odd (p / 2)
  have h2p_em1 : (polyPhi2p p).eval (-1) = (p : ℚ) := by
    dsimp only [polyPhi2p]
    rw [poly_eval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hterm : ∀ j ∈ Finset.range p, (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := fun j _ => by
      rw [← mul_pow]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2p_e1 : (polyPhi2p p).eval 1 = 1 := by
    dsimp only [polyPhi2p]
    rw [poly_eval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    rw [show p = 2 * (p / 2) + 1 by omega]; exact sum_neg_one_pow_odd (p / 2)
  have hcop_2_p : IsCoprime (Polynomial.X + 1 : Polynomial ℚ) (polyPhip p) := by
    rw [hirr2.coprime_iff_not_dvd]; rintro ⟨u, hu⟩
    have h1 := congrArg (fun F : Polynomial ℚ => F.eval (-1)) hu
    rw [hp_em1] at h1; simp at h1
  have hcop_2_2p : IsCoprime (Polynomial.X + 1 : Polynomial ℚ) (polyPhi2p p) := by
    rw [hirr2.coprime_iff_not_dvd]; rintro ⟨u, hu⟩
    have h1 := congrArg (fun F : Polynomial ℚ => F.eval (-1)) hu
    rw [h2p_em1] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, neg_add_cancel, zero_mul] at h1
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) h1
  have hcop_p_2p : IsCoprime (polyPhip p) (polyPhi2p p) := by
    rw [hirr_p.coprime_iff_not_dvd]; rintro ⟨u, hu⟩
    have hu_unit : IsUnit u := (hirr_2p.isUnit_or_isUnit hu).resolve_left hirr_p.not_isUnit
    have hdeg_u : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    obtain ⟨c, rfl⟩ : ∃ c : ℚ, u = Polynomial.C c :=
      ⟨u.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg_u⟩
    have h1 := congrArg (fun F : Polynomial ℚ => F.eval 1) hu
    have h2 := congrArg (fun F : Polynomial ℚ => F.eval (-1)) hu
    have hp_e1 : (polyPhip p).eval 1 = (p : ℚ) := by
      rw [polyPhip, poly_eval_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hp_e1, h2p_e1, hp_em1, h2p_em1] at h1 h2
    have hc_eq : c = (p : ℚ) := by linarith
    have hsq : (p : ℚ) * (p : ℚ) = 1 := by nlinarith [h1, h2]
    have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    nlinarith

  obtain ⟨hsup1, hinf1⟩ := ker_mul_eq_sup_of_isCoprime (R A [a]) (K₀' A a)
    (fun _ hx => K₀'_R_a_inv A hbij hx) (hcop_2_p.mul_right hcop_2_2p) hann_all
  let Wp2p := K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p * polyPhi2p p))
  have hTW_p2p : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p * polyPhi2p p)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p * polyPhi2p p)) := K₀'_inf_ker_aeval_inv A hbij (polyPhip p * polyPhi2p p)
  obtain ⟨hsup2, hinf2⟩ := ker_mul_eq_sup_of_isCoprime (R A [a]) Wp2p hTW_p2p hcop_p_2p
    (fun _ hx => hx.2)
  have hVp_eq : _ := inf_ker_aeval_mul_left (R A [a]) (K₀' A a) (polyPhip p) (polyPhi2p p)
  have hV2p_eq : _ := inf_ker_aeval_mul_right (R A [a]) (K₀' A a) (polyPhip p) (polyPhi2p p)
  rw [hVp_eq, hV2p_eq] at hsup2 hinf2
  rw [← hV2_eq] at hsup1 hinf1
  change V₂ A a ⊔ Wp2p = K₀' A a at hsup1
  change V₂ A a ⊓ Wp2p = ⊥ at hinf1
  rw [← hsup2] at hsup1 hinf1
  exact ⟨hsup1, hinf2, hinf1⟩

/-- **Generalization of `order_six_no_phi6_balanced_cerny` to EVERY odd prime `p` (ALL `n`):** -/
theorem order_two_prime_no_phi2p_balanced_cerny [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hord : ∀ q : Q, A.eval q (List.replicate (2 * p) a) = q)
    (hbal : IsCycleBalanced A a)
    (hV2p : V2p A a p = ⊥) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  by_cases hn1 : Fintype.card Q = 1
  · apply BalancedPermutations.cerny_of_n_extensible A hsync; intro S hS1 hSlt; omega
  · obtain ⟨hsup, _, hinf⟩ := order_two_prime_decomp A a p hp hp_odd hord hbal
    rw [hV2p, sup_bot_eq] at hsup hinf
    have hV2_cyc : V₂ A a = K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 2 ℚ)) := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ext x
      rw [Polynomial.cyclotomic_prime ℚ 2, Finset.sum_range_succ, Finset.sum_range_one]
      simp [V₂, LinearMap.mem_ker, add_comm]
    have hVp_cyc : Vp A a p = K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ)) := by
      rw [Vp, polyPhip_eq_cyclotomic hp]
    by_cases hV2_bot : V₂ A a = ⊥
    · have hKeq : K₀' A a = Vp A a p := by rw [← hsup, hV2_bot, bot_sup_eq]
      have hVp_ne : Vp A a p ≠ ⊥ := by
        rw [← hKeq]; exact K₀'_ne_bot_of_isSync A hsync a hbij (by have := Fintype.card_pos (α := Q); omega)
      apply prime_cyclotomic_support_balanced_cerny A hsync a hbij {p} (Finset.singleton_nonempty p)
        (by simp [hp])
      · intro x hx; rw [Finset.prod_singleton, ← polyPhip_eq_cyclotomic hp]; exact (hKeq ▸ hx).2
      · intro q hq; rw [Finset.mem_singleton.mp hq, ← hVp_cyc]; exact hVp_ne
    · by_cases hVp_bot : Vp A a p = ⊥
      · have hKeq : K₀' A a = V₂ A a := by rw [← hsup, hVp_bot, sup_bot_eq]
        apply prime_cyclotomic_support_balanced_cerny A hsync a hbij {2} (Finset.singleton_nonempty 2)
          (by simp [Nat.prime_two])
        · intro x hx; rw [Finset.prod_singleton]; exact (hV2_cyc ▸ (hKeq ▸ hx)).2
        · intro q hq; rw [Finset.mem_singleton.mp hq, ← hV2_cyc]; exact hV2_bot
      · have h2ne : (2 : ℕ) ≠ p := by omega
        apply prime_cyclotomic_support_balanced_cerny A hsync a hbij {2, p}
          (Finset.insert_nonempty 2 {p}) (by simp [Nat.prime_two, hp])
        · intro x hx
          rw [Finset.prod_pair h2ne]
          rcases Submodule.mem_sup.mp (hsup.symm ▸ hx) with ⟨v₂, hv₂, v_p, hv_p, rfl⟩
          rw [map_add]
          have h1 : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic p ℚ) v₂ = 0 := by
            rw [mul_comm, map_mul]
            change Polynomial.aeval (R A [a]) _ (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 2 ℚ) v₂) = 0
            have hv2ker : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 2 ℚ) v₂ = 0 := by
              rw [hV2_cyc] at hv₂
              exact hv₂.2
            rw [hv2ker, map_zero]
          have h2 : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic p ℚ) v_p = 0 := by
            rw [map_mul]
            change Polynomial.aeval (R A [a]) _ (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ) v_p) = 0
            have hvker : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic p ℚ) v_p = 0 := by
              rw [hVp_cyc] at hv_p
              exact hv_p.2
            rw [hvker, map_zero]
          rw [h1, h2, add_zero]
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · rw [← hV2_cyc]; exact hV2_bot
          · rw [← hVp_cyc]; exact hVp_bot

/-- **Generalization of `order_six_phi3_phi6_balanced_cerny` to EVERY odd prime `p` (ALL `n`):** -/
theorem order_two_prime_phip_phi2p_balanced_cerny [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hord : ∀ q : Q, A.eval q (List.replicate (2 * p) a) = q)
    (hbal : IsCycleBalanced A a)
    (hVp : Vp A a p ≠ ⊥) (hV2p : V2p A a p ≠ ⊥) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨hsup, hinf_p2p, hinf2⟩ := order_two_prime_decomp A a p hp hp_odd hord hbal
  have hdim_p2p : Module.finrank ℚ ↥(Vp A a p ⊔ V2p A a p) =
      Module.finrank ℚ (Vp A a p) + Module.finrank ℚ (V2p A a p) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Vp A a p) (V2p A a p)
    rw [hinf_p2p, finrank_bot, add_zero] at h; exact h
  have hdim_all : Module.finrank ℚ (K₀' A a) =
      Module.finrank ℚ (V₂ A a) + Module.finrank ℚ (Vp A a p) + Module.finrank ℚ (V2p A a p) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (V₂ A a) (Vp A a p ⊔ V2p A a p)
    rw [hsup, hinf2, finrank_bot, add_zero, hdim_p2p] at h; omega
  have hfr_p : p - 1 ≤ Module.finrank ℚ (Vp A a p) := by
    have hTW : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p)) := K₀'_inf_ker_aeval_inv A hbij (polyPhip p)
    have h := natDegree_le_finrank_irred_ker (R A [a]) (Vp A a p) hTW
      (by rw [polyPhip_eq_cyclotomic hp]; exact Polynomial.cyclotomic.irreducible_rat hp.pos)
      (by rw [polyPhip_eq_cyclotomic hp, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]; omega)
      hVp (fun _ hx => hx.2)
    rwa [polyPhip_eq_cyclotomic hp, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at h
  have hfr_2p : p - 1 ≤ Module.finrank ℚ (V2p A a p) := by
    have hTW : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhi2p p)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhi2p p)) := K₀'_inf_ker_aeval_inv A hbij (polyPhi2p p)
    have h := natDegree_le_finrank_irred_ker (R A [a]) (V2p A a p) hTW
      (irreducible_polyPhi2p hp) (by rw [natDegree_polyPhi2p hp]; omega) hV2p (fun _ hx => hx.2)
    rwa [natDegree_polyPhi2p hp] at h
  let c : Fin ((2 * p - 1) + 1) → ℚ := fun _ => (1 : ℚ) / ((2 * p : ℕ) : ℚ)
  have hc_pos : ∀ j, 0 < c j := fun _ => div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hc_sum : ∑ j : Fin ((2 * p - 1) + 1), c j = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (2 * p - 1) + 1 = 2 * p by omega]
    have h0 : ((2 * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hann : ∀ x ∈ K₀' A a,
      ∑ j : Fin ((2 * p - 1) + 1), c j • R A (List.replicate j.1 a) x = 0 := by
    intro x hx
    have h0 := sum_orbit_annihilates_K₀' A a (2 * p) (by omega) hord hbal x hx
    exact (Fintype.sum_equiv (finCongr (by omega : (2 * p - 1) + 1 = 2 * p)) _ _ fun _ => rfl).trans h0
  by_cases hbig : 2 * p - 1 ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij (2 * p - 1) (by omega) c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · have hd_eq : Module.finrank ℚ (K₀' A a) = 2 * p - 2 := by omega
    obtain ⟨q₀, hinj⟩ := exists_two_prime_cycle_of_V2p_ne_bot A a p hp hp_odd hbij hord hV2p
    have hn_ge : 2 * p ≤ Fintype.card Q := by
      have := Fintype.card_le_of_injective _ hinj; rwa [Fintype.card_fin] at this
    by_cases hn_eq : Fintype.card Q = 2 * p
    · exact dubuc_of_distinct_orbit A hsync a hbij (2 * p) hn_eq hord q₀ hinj
    · exact master_balanced_version_A_excess A hsync a hbij (2 * p - 1) 1 (by omega) le_rfl c
        hc_pos hc_sum hann (by omega) (by omega) (by omega)

end OrderTwoPrime

/-! ### 4. Infinite Family C: Order `p^2` for EVERY Prime `p` -/

section OrderPrimeSq

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Explicit polynomial `Q_{p^2}(X) = ∑_{j < p} X^{j * p} = Φ_{p^2}(X)`. -/
noncomputable def polyPhip2 (p : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ (j * p)

/-- Component `V_{p^2}` of `K₀' A a`. -/
noncomputable def Vp2 (A : Aut Q α) (a : α) (p : ℕ) : Submodule ℚ (Q → ℚ) :=
  K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip2 p))

private lemma polyPhip_mul_polyPhip2 (p : ℕ) :
    polyPhip p * polyPhip2 p = ∑ k ∈ Finset.range (p * p), Polynomial.X ^ k := by
  dsimp only [polyPhip, polyPhip2]
  rw [Finset.sum_mul]
  have h1 : ∀ i ∈ Finset.range p,
      (Polynomial.X : Polynomial ℚ) ^ i * ∑ j ∈ Finset.range p, Polynomial.X ^ (j * p) =
      ∑ j ∈ Finset.range p, Polynomial.X ^ (j * p + i) := fun i _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [← pow_add, add_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ji _ => ji.1 * p + ji.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ hji
      simp only [Finset.mem_product, Finset.mem_range] at hji ⊢
      have : j * p + i < (j + 1) * p := by nlinarith
      have : (j + 1) * p ≤ p * p := Nat.mul_le_mul_right p hji.1
      omega
    · rintro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ hEq
      simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
      have hdiv1 : (j₁ * p + i₁) / p = j₁ := by
        rw [mul_comm j₁ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h₁.2, add_zero]
      have hdiv2 : (j₂ * p + i₂) / p = j₂ := by
        rw [mul_comm j₂ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h₂.2, add_zero]
      have hj : j₁ = j₂ := by rw [← hdiv1, hEq, hdiv2]
      subst j₂
      exact Prod.ext rfl (Nat.add_left_cancel hEq)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k / p, k % p), ?_, Nat.div_add_mod' k p⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hp_pos).mpr hk, Nat.mod_lt k hp_pos⟩
    · intro _ _; rfl

private lemma polyPhip2_eq_cyclotomic {p : ℕ} (hp : Nat.Prime p) :
    polyPhip2 p = Polynomial.cyclotomic (p * p) ℚ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < p * p by nlinarith [hp.pos]) ℚ
  have hdivs : Nat.divisors (p * p) = {1, p, p * p} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      rcases (Nat.dvd_prime_pow hp).mp (show d ∣ p ^ 2 by simpa [sq] using hd) with ⟨k, hk, rfl⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by ring))
    · rintro (hd | hd | hd) <;> rw [hd]
      · exact ⟨one_dvd _, by nlinarith [hp.pos]⟩
      · exact ⟨dvd_mul_right p p, by nlinarith [hp.pos]⟩
      · exact ⟨dvd_rfl, by nlinarith [hp.pos]⟩
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  have h1p2 : (1 : ℕ) ≠ p * p := by nlinarith [hp.two_le]
  have hpp2 : p ≠ p * p := by nlinarith [hp.two_le]
  rw [hdivs, Finset.prod_insert (by simp [h1p, h1p2]), Finset.prod_insert (by simp [hpp2]),
    Finset.prod_singleton, Polynomial.cyclotomic_one, ← polyPhip_eq_cyclotomic hp] at hprod
  have hgeom : (Polynomial.X - 1 : Polynomial ℚ) * (polyPhip p * polyPhip2 p) =
      Polynomial.X ^ (p * p) - 1 := by
    rw [polyPhip_mul_polyPhip2]
    have := geom_sum_mul (Polynomial.X : Polynomial ℚ) (p * p)
    rw [mul_comm] at this; exact this
  have hcancel : (Polynomial.X - 1 : Polynomial ℚ) * polyPhip p * polyPhip2 p =
      (Polynomial.X - 1) * polyPhip p * Polynomial.cyclotomic (p * p) ℚ := by
    calc (Polynomial.X - 1) * polyPhip p * polyPhip2 p
        = (Polynomial.X - 1) * (polyPhip p * polyPhip2 p) := by ring
      _ = Polynomial.X ^ (p * p) - 1 := hgeom
      _ = (Polynomial.X - 1) * (polyPhip p * Polynomial.cyclotomic (p * p) ℚ) := hprod.symm
      _ = (Polynomial.X - 1) * polyPhip p * Polynomial.cyclotomic (p * p) ℚ := by ring
  have hne : (Polynomial.X - 1 : Polynomial ℚ) * polyPhip p ≠ 0 := by
    refine mul_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)) ?_
    rw [polyPhip_eq_cyclotomic hp]; exact Polynomial.cyclotomic_ne_zero p ℚ
  exact mul_left_cancel₀ hne hcancel

lemma exists_prime_sq_cycle_of_Vp2_ne_bot (A : Aut Q α) (a : α)
    (p : ℕ) (hp : Nat.Prime p)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate (p * p) a) = q)
    (hVp2 : Vp2 A a p ≠ ⊥) :
    ∃ q₀ : Q, Function.Injective (fun i : Fin (p * p) => A.eval q₀ (List.replicate i.1 a)) := by
  have hex : ∃ v ∈ Vp2 A a p, v ≠ 0 := by
    by_contra hall; push_neg at hall; exact hVp2 (eq_bot_iff.mpr hall)
  obtain ⟨v, hv, hv0⟩ := hex
  have hex_q0 : ∃ q₀ : Q, v q₀ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv0 (funext hall)
  obtain ⟨q₀, hq0_ne⟩ := hex_q0
  refine ⟨q₀, ?_⟩
  by_contra hninj
  unfold Function.Injective at hninj; push_neg at hninj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hninj
  have hbij_k : ∀ k : ℕ, Function.Bijective (fun q => A.eval q (List.replicate k a)) := fun k => by
    induction k with
    | zero => exact Function.bijective_id
    | succ k ih =>
      have : (fun q => A.eval q (List.replicate (k + 1) a)) =
          (fun q => A.eval q (List.replicate k a)) ∘ (fun q => A.step q a) := by
        ext q; rw [List.replicate_succ]; rfl
      rw [this]; exact ih.comp hbij
  have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      A.eval q₀ (List.replicate k₁ a) = A.eval q₀ (List.replicate k₂ a) →
      A.eval q₀ (List.replicate (k₂ - k₁) a) = q₀ := by
    intro k₁ k₂ hlt heq
    have h1 : A.eval (A.eval q₀ (List.replicate (k₂ - k₁) a)) (List.replicate k₁ a) =
        A.eval q₀ (List.replicate k₁ a) := by
      rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq.symm
    exact (hbij_k k₁).1 h1
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d < p * p ∧ A.eval q₀ (List.replicate d a) = q₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, by omega, hcancel i.1 j.1 hlt hij_eq⟩
    · exact ⟨i.1 - j.1, by omega, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
  obtain ⟨d, hd1, hd_lt, hd_eq⟩ := hex_d
  have hpow_g : ∀ m₁ m₂ : ℕ, A.eval q₀ (List.replicate m₁ a) = q₀ →
      A.eval q₀ (List.replicate m₂ a) = q₀ →
      A.eval q₀ (List.replicate (Nat.gcd m₁ m₂) a) = q₀ := by
    intro m₁
    induction m₁ using Nat.strong_induction_on with
    | ind m₁ ih =>
      intro m₂ hm₁ hm₂
      by_cases h0 : m₁ = 0
      · subst h0; simpa using hm₂
      · rw [Nat.gcd_rec]
        apply ih (m₂ % m₁) (Nat.mod_lt m₂ (by omega)) m₁ ?_ hm₁
        have hdiv : m₂ = (m₂ / m₁) * m₁ + m₂ % m₁ := (Nat.div_add_mod' m₂ m₁).symm
        have hmul : ∀ t : ℕ, A.eval q₀ (List.replicate (t * m₁) a) = q₀ := fun t => by
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hm₁]
        rw [hdiv, List.replicate_add, Aut.eval_append, hmul] at hm₂
        exact hm₂
  let g := Nat.gcd d (p * p)
  have hg_fix : A.eval q₀ (List.replicate g a) = q₀ := hpow_g d (p * p) hd_eq (hord q₀)
  have hg_lt : g < p * p := lt_of_le_of_lt (Nat.gcd_le_left (p * p) (by omega)) hd_lt
  have hg_dvd_p : g ∣ p := by
    have hdvd : g ∣ p ^ 2 := by simpa [sq] using Nat.gcd_dvd_right d (p * p)
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk, hgk⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [hgk]; exact one_dvd p
    · rw [hgk]; simp
    · rw [hgk, sq] at hg_lt; exact absurd hg_lt (lt_irrefl _)
  have hpow_g : ∀ k : ℕ, A.eval q₀ (List.replicate (k * g) a) = q₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ihk => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, ihk, hg_fix]
  have hp_fix : A.eval q₀ (List.replicate p a) = q₀ := by
    obtain ⟨k, hk⟩ := hg_dvd_p
    rw [hk, mul_comm]
    exact hpow_g k
  have hjp_fix : ∀ j : ℕ, A.eval q₀ (List.replicate (j * p) a) = q₀ := fun j => by
    induction j with
    | zero => simp
    | succ j ihj => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, ihj, hp_fix]
  have h0 := congrFun hv.2 q₀
  simp only [polyPhip2, map_sum, map_pow, Polynomial.aeval_X, LinearMap.coe_sum,
    Finset.sum_apply, Pi.zero_apply] at h0
  have hterm : ∀ j ∈ Finset.range p, (((R A [a]) ^ (j * p)) v) q₀ = v q₀ := fun j _ => by
    rw [R_replicate_eq_pow]
    have hR := R_bij_eval_at A hbij (j * p) v q₀
    rwa [hjp_fix j] at hR
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
  exact hq0_ne ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero))

/-- **Order `p^2` Balanced Černý Theorem (EVERY prime `p`):**
- Always holds for ALL `n` when `Vp2 = ⊥`, or `Vp ≠ ⊥ ∧ Vp2 ≠ ⊥`, or `p^2 - 1 ≤ dim K₀'`.
- In the minimal `K₀' = Vp2` case (`p * (p - 1) ≤ dim K₀' < p^2 - 1`), holds for `n = p^2`
  (Dubuc) and ALL `n ≥ max (p^2 + 1) (3 * 2^p - 2 * p - 1)`! -/
theorem order_prime_sq_balanced_cerny [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (p : ℕ) (hp : Nat.Prime p)
    (hord : ∀ q : Q, A.eval q (List.replicate (p * p) a) = q)
    (hbal : IsCycleBalanced A a)
    (hmin_case : Vp A a p = ⊥ → Vp2 A a p ≠ ⊥ → Module.finrank ℚ (K₀' A a) < p * p - 1 →
      Fintype.card Q = p * p ∨
      (p * p + 1 ≤ Fintype.card Q ∧ 3 * 2 ^ p - 2 * p - 1 ≤ Fintype.card Q)) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  have hp2 : 2 ≤ p := hp.two_le
  have hpp_ge4 : 4 ≤ p * p := by nlinarith
  have hpp_pos : 0 < p * p := by omega
  have hpp_ne0 : p * p ≠ 0 := by omega
  have htot_p2 : Nat.totient (p * p) = p * (p - 1) := by
    rw [show p * p = p ^ 2 by ring, Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp
  have hsum_eq : (p - 1) + p * (p - 1) = p * p - 1 := by
    have h1 : (p - 1) + p * (p - 1) = (p + 1) * (p - 1) := by ring
    have h2 : (p + 1) * (p - 1) + 1 = p * p := by
      calc (p + 1) * (p - 1) + 1 = p * (p - 1) + (p - 1 + 1) := by ring
        _ = p * (p - 1) + p := by rw [Nat.sub_add_cancel (by omega)]
        _ = p * ((p - 1) + 1) := by ring
        _ = p * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  by_cases hn1 : Fintype.card Q = 1
  · apply BalancedPermutations.cerny_of_n_extensible A hsync; intro S hS1 hSlt; omega
  · have hcop : IsCoprime (polyPhip p) (polyPhip2 p) := by
      have hirr1 : Irreducible (polyPhip p) := by
        rw [polyPhip_eq_cyclotomic hp]; exact Polynomial.cyclotomic.irreducible_rat hp.pos
      have hirr2 : Irreducible (polyPhip2 p) := by
        rw [polyPhip2_eq_cyclotomic hp]; exact Polynomial.cyclotomic.irreducible_rat (by nlinarith)
      rw [hirr1.coprime_iff_not_dvd]; intro hdvd
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u := (hirr2.isUnit_or_isUnit hu).resolve_left hirr1.not_isUnit
      have hdeg := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul (by rw [polyPhip_eq_cyclotomic hp]; exact Polynomial.cyclotomic_ne_zero p ℚ)
        hu_unit.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero,
        polyPhip_eq_cyclotomic hp, polyPhip2_eq_cyclotomic hp,
        Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime hp, htot_p2] at hdeg
      have heq1 : p * (p - 1) = 1 * (p - 1) := by simpa using hdeg
      have hp1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) heq1
      omega
    have hann_all : ∀ x ∈ K₀' A a,
        Polynomial.aeval (R A [a]) (polyPhip p * polyPhip2 p) x = 0 := by
      intro x hx
      rw [polyPhip_mul_polyPhip2, map_sum]
      simp only [map_pow, Polynomial.aeval_X, LinearMap.coe_sum, Finset.sum_apply]
      have h0 := sum_orbit_annihilates_K₀' A a (p * p) (by omega) hord hbal x hx
      rw [← Finset.smul_sum, smul_eq_zero] at h0
      have hne : (1 : ℚ) / ((p * p : ℕ) : ℚ) ≠ 0 :=
        one_div_ne_zero (Nat.cast_ne_zero.mpr hpp_ne0)
      have hsum0 := h0.resolve_left hne
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_congr rfl fun j _ => by rw [R_replicate_eq_pow]).trans hsum0
    obtain ⟨hsup, hinf⟩ := ker_mul_eq_sup_of_isCoprime (R A [a]) (K₀' A a)
      (fun _ hx => K₀'_R_a_inv A hbij hx) hcop hann_all
    change Vp A a p ⊔ Vp2 A a p = K₀' A a at hsup
    change Vp A a p ⊓ Vp2 A a p = ⊥ at hinf
    have hdim_sum : Module.finrank ℚ (K₀' A a) =
        Module.finrank ℚ (Vp A a p) + Module.finrank ℚ (Vp2 A a p) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (Vp A a p) (Vp2 A a p)
      rw [hsup, hinf, finrank_bot, add_zero] at h; exact h
    by_cases hVp2_bot : Vp2 A a p = ⊥
    · have hKeq : K₀' A a = Vp A a p := by rw [← hsup, hVp2_bot, sup_bot_eq]
      have hVp_ne : Vp A a p ≠ ⊥ := by
        rw [← hKeq]; exact K₀'_ne_bot_of_isSync A hsync a hbij (by have := Fintype.card_pos (α := Q); omega)
      apply prime_cyclotomic_support_balanced_cerny A hsync a hbij {p} (Finset.singleton_nonempty p)
        (by simp [hp])
      · intro x hx; rw [Finset.prod_singleton, ← polyPhip_eq_cyclotomic hp]; exact (hKeq ▸ hx).2
      · intro q hq; rw [Finset.mem_singleton.mp hq, ← polyPhip_eq_cyclotomic hp]; exact hVp_ne
    · have hfr_p2 : p * (p - 1) ≤ Module.finrank ℚ (Vp2 A a p) := by
        have htot := totient_le_finrank_cyclotomic_ker (R A [a]) (Vp2 A a p)
          (K₀'_inf_ker_aeval_inv A hbij (polyPhip2 p)) hpp_pos hVp2_bot
          (fun _ hx => by rw [← polyPhip2_eq_cyclotomic hp]; exact hx.2)
        rwa [htot_p2] at htot
      let c : Fin ((p * p - 1) + 1) → ℚ := fun _ => (1 : ℚ) / ((p * p : ℕ) : ℚ)
      have hc_pos : ∀ j, 0 < c j := fun _ => div_pos one_pos (Nat.cast_pos.mpr hpp_pos)
      have hc_sum : ∑ j : Fin ((p * p - 1) + 1), c j = 1 := by
        simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (p * p - 1) + 1 = p * p by omega]
        have h0 : ((p * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp_ne0
        field_simp
      have hann_c : ∀ x ∈ K₀' A a,
          ∑ j : Fin ((p * p - 1) + 1), c j • R A (List.replicate j.1 a) x = 0 := by
        intro x hx
        have h0 := sum_orbit_annihilates_K₀' A a (p * p) (by omega) hord hbal x hx
        exact (Fintype.sum_equiv (finCongr (by omega : (p * p - 1) + 1 = p * p)) _ _ fun _ => rfl).trans h0
      by_cases hbig : p * p - 1 ≤ Module.finrank ℚ (K₀' A a)
      · apply BalancedPermutations.cerny_of_n_extensible A hsync
        intro S hS1 hSlt
        obtain ⟨w, hl, hg⟩ :=
          master_balanced_version_A A hsync a hbij (p * p - 1) (by omega) c hc_pos hc_sum
            hann_c hS1 hSlt
        exact ⟨w, by omega, hg⟩
      · have hVp_bot : Vp A a p = ⊥ := by
          by_contra hVp_ne
          have hTW : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhip p)) := K₀'_inf_ker_aeval_inv A hbij (polyPhip p)
          have hfr_p : p - 1 ≤ Module.finrank ℚ (Vp A a p) := by
            have htot := totient_le_finrank_cyclotomic_ker (R A [a]) (Vp A a p)
              (K₀'_inf_ker_aeval_inv A hbij (polyPhip p)) hp.pos hVp_ne
              (fun _ hx => by rw [← polyPhip_eq_cyclotomic hp]; exact hx.2)
            rwa [Nat.totient_prime hp] at htot
          omega
        rcases hmin_case hVp_bot hVp2_bot (by omega) with hn_eq | ⟨hroom_n, hthresh_n⟩
        · obtain ⟨q₀, hinj⟩ := exists_prime_sq_cycle_of_Vp2_ne_bot A a p hp hbij hord hVp2_bot
          exact dubuc_of_distinct_orbit A hsync a hbij (p * p) hn_eq hord q₀ hinj
        · let e := p * p - 1 - Module.finrank ℚ (K₀' A a)
          have he1 : 1 ≤ e := by dsimp only [e]; omega
          have he_le : e ≤ p - 1 := by
            have h1 : p * (p - 1) ≤ Module.finrank ℚ (K₀' A a) := by omega
            dsimp only [e]; omega
          have hmono : 3 * 2 ^ (e + 1) - 2 * e - 3 ≤ 3 * 2 ^ p - 2 * p - 1 := by
            have hstep : ∀ x y : ℕ, x ≤ y →
                3 * 2 ^ (x + 1) - 2 * x - 3 ≤ 3 * 2 ^ (y + 1) - 2 * y - 3 := by
              intro x y hxy
              induction hxy with
              | refl => exact le_rfl
              | @step k _ ih =>
                have hp' : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
                have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
                omega
            have hm := hstep e (p - 1) he_le
            have hge : 2 * p ≤ 3 * 2 ^ p := two_mul_le_three_mul_two_pow p
            have hrew : 3 * 2 ^ (p - 1 + 1) - 2 * (p - 1) - 3 = 3 * 2 ^ p - 2 * p - 1 := by
              rw [show p - 1 + 1 = p by omega]; omega
            omega
          exact master_balanced_version_A_excess A hsync a hbij (p * p - 1) e (by omega) he1
            c hc_pos hc_sum hann_c (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

end OrderPrimeSq

/-! ### 5. Order 6 Closure: `V₂ ⊕ V₆` with `dim ≥ 4` (ALL `n`) & COMPLETE Order 6 for `n ≤ 6` and `n ≥ 13` -/

section OrderSixClosure

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma aeval_polyPhip3 (A : Aut Q α) (a : α) (x : Q → ℚ) :
    Polynomial.aeval (R A [a]) (polyPhip 3) x =
      R A (List.replicate 2 a) x + R A [a] x + x := by
  have h3 : polyPhip 3 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    simp only [polyPhip, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  rw [h3, map_add, map_add, map_pow, map_one, Polynomial.aeval_X,
    LinearMap.add_apply, LinearMap.add_apply, R_replicate_eq_pow]
  rfl

private lemma aeval_polyPhi2p3 (A : Aut Q α) (a : α) (x : Q → ℚ) :
    Polynomial.aeval (R A [a]) (polyPhi2p 3) x =
      R A (List.replicate 2 a) x - R A [a] x + x := by
  have h3 : polyPhi2p 3 = Polynomial.X ^ 2 - Polynomial.X + 1 := by
    simp only [polyPhi2p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    norm_num; ring
  rw [h3, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
    LinearMap.add_apply, LinearMap.sub_apply, R_replicate_eq_pow]
  rfl

private lemma V3_eq_Vp3 (A : Aut Q α) (a : α) : V₃ A a = Vp A a 3 := by
  ext x
  change (x ∈ K₀' A a ∧ R A (List.replicate 2 a) x + R A [a] x + x = 0) ↔
    (x ∈ K₀' A a ∧ Polynomial.aeval (R A [a]) (polyPhip 3) x = 0)
  rw [aeval_polyPhip3]

private lemma V6_eq_V2p3 (A : Aut Q α) (a : α) : V₆ A a = V2p A a 3 := by
  ext x
  change (x ∈ K₀' A a ∧ R A (List.replicate 2 a) x - R A [a] x + x = 0) ↔
    (x ∈ K₀' A a ∧ Polynomial.aeval (R A [a]) (polyPhi2p 3) x = 0)
  rw [aeval_polyPhi2p3]


theorem order_six_v2_v6_high_dim [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hV6 : V₆ A a ≠ ⊥)
    (hd4 : 4 ≤ Module.finrank ℚ (K₀' A a)) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let c : Fin 6 → ℚ := fun _ => (1 : ℚ) / 6
  have hc_pos : ∀ j : Fin 6, 0 < c j := fun _ => by norm_num [c]
  have hc_sum : ∑ j : Fin 6, c j = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hann : ∀ x ∈ K₀' A a, ∑ j : Fin 6, c j • R A (List.replicate j.1 a) x = 0 := by
    intro x hx; simpa [c] using sum_orbit_annihilates_K₀' A a 6 (by decide) hord hbal x hx
  by_cases hd5 : 5 ≤ Module.finrank ℚ (K₀' A a)
  · apply BalancedPermutations.cerny_of_n_extensible A hsync
    intro S hS1 hSlt
    obtain ⟨w, hl, hg⟩ :=
      master_balanced_version_A A hsync a hbij 5 (by decide) c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, by omega, hg⟩
  · have hd_eq4 : Module.finrank ℚ (K₀' A a) = 4 := by omega
    have hV2p3 : V2p A a 3 ≠ ⊥ := by rwa [← V6_eq_V2p3 A a]
    obtain ⟨q₀, hinj⟩ :=
      exists_two_prime_cycle_of_V2p_ne_bot A a 3 Nat.prime_three (by decide) hbij hord hV2p3
    have hn6 : 6 ≤ Fintype.card Q := by
      have := Fintype.card_le_of_injective _ hinj; rwa [Fintype.card_fin] at this
    by_cases hn_eq6 : Fintype.card Q = 6
    · exact dubuc_of_distinct_orbit A hsync a hbij 6 hn_eq6 hord q₀ hinj
    · exact master_balanced_version_A_excess A hsync a hbij 5 1 (by decide) le_rfl c
        hc_pos hc_sum hann (by omega) (by omega) (by omega)

/-- **COMPLETE Order-6 Balanced Černý Theorem for `n ≤ 6` and ALL `n ≥ 13`:**
No hypothesis on cyclotomic components whatsoever — resolves all 7 nonempty combinations
of `(V₂, V₃, V₆)`! -/
theorem order_six_balanced_cerny_ge_13 [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hn : Fintype.card Q ≤ 6 ∨ 13 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  by_cases hV6 : V₆ A a = ⊥
  · exact order_six_no_phi6_balanced_cerny A hsync a hord hbal hV6
  · by_cases hV3 : V₃ A a ≠ ⊥
    · exact order_six_phi3_phi6_balanced_cerny A hsync a hord hbal hV3 hV6
    · push_neg at hV3
      by_cases hd4 : 4 ≤ Module.finrank ℚ (K₀' A a)
      · exact order_six_v2_v6_high_dim A hsync a hord hbal hV6 hd4
      · -- Remaining minimal cases: `V₃ = ⊥`, `V₆ ≠ ⊥`, `dim K₀' ∈ {2, 3}` (`V₆` dim 2 or `V₂ ⊕ V₆` dim 3)
        have hV2p3 : V2p A a 3 ≠ ⊥ := by rwa [← V6_eq_V2p3 A a]
        obtain ⟨q₀, hinj⟩ :=
          exists_two_prime_cycle_of_V2p_ne_bot A a 3 Nat.prime_three (by decide) hbij hord hV2p3
        have hn6 : 6 ≤ Fintype.card Q := by
          have := Fintype.card_le_of_injective _ hinj; rwa [Fintype.card_fin] at this
        rcases hn with hle6 | hge13
        · exact dubuc_of_distinct_orbit A hsync a hbij 6 (by omega) hord q₀ hinj
        · obtain ⟨hsup, _, _⟩ := order_two_prime_decomp A a 3 Nat.prime_three (by decide) hord hbal
          rw [← V3_eq_Vp3 A a, ← V6_eq_V2p3 A a, hV3, bot_sup_eq] at hsup
          have hcube : ∀ x ∈ K₀' A a, R A (List.replicate 3 a) x + x = 0 := by
            intro x hx
            rcases Submodule.mem_sup.mp (hsup.symm ▸ hx) with ⟨v₂, hv₂, v₆, hv₆, rfl⟩
            have h2_0 : R A [a] v₂ + v₂ = 0 := hv₂.2
            have h2_1 : R A (List.replicate 2 a) v₂ + R A [a] v₂ = 0 := by
              have h := congrArg (R A [a]) h2_0
              rw [map_add, map_zero, R_a_a A a v₂] at h; exact h
            have h2_2 : R A (List.replicate 3 a) v₂ + R A (List.replicate 2 a) v₂ = 0 := by
              have h := congrArg (R A [a]) h2_1
              rw [map_add, map_zero, R_a_rep A a 2 v₂, R_a_a A a v₂] at h; exact h
            have h2_3 : R A (List.replicate 3 a) v₂ + v₂ = 0 := by
              ext q
              have e0 := congrFun h2_0 q
              have e1 := congrFun h2_1 q
              have e2 := congrFun h2_2 q
              simp only [Pi.add_apply, Pi.zero_apply] at e0 e1 e2 ⊢
              linarith
            have h6_0 : R A (List.replicate 2 a) v₆ - R A [a] v₆ + v₆ = 0 := hv₆.2
            have h6_1 : R A (List.replicate 3 a) v₆ - R A (List.replicate 2 a) v₆ + R A [a] v₆ = 0 := by
              have h := congrArg (R A [a]) h6_0
              rw [map_add, map_sub, map_zero, R_a_rep A a 2 v₆, R_a_a A a v₆] at h; exact h
            have h6_3 : R A (List.replicate 3 a) v₆ + v₆ = 0 := by
              ext q
              have e0 := congrFun h6_0 q
              have e1 := congrFun h6_1 q
              simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e0 e1 ⊢
              linarith
            rw [map_add]
            calc R A (List.replicate 3 a) v₂ + R A (List.replicate 3 a) v₆ + (v₂ + v₆)
                = (R A (List.replicate 3 a) v₂ + v₂) + (R A (List.replicate 3 a) v₆ + v₆) := by abel
              _ = 0 := by rw [h2_3, h6_3, add_zero]
          let c : Fin 4 → ℚ := fun j => if j.1 = 0 ∨ j.1 = 3 then (1 : ℚ) / 2 else 0
          have hc_nonneg : ∀ j : Fin 4, 0 ≤ c j := by intro j; fin_cases j <;> norm_num [c]
          have hc0_pos : 0 < c 0 := by norm_num [c]
          have hc_sum : ∑ j : Fin 4, c j = 1 := by
            rw [Fin.sum_univ_four]; norm_num [c]
          have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 4, c j • R A (List.replicate j.1 a) x = 0 := by
            intro x hx
            rw [Fin.sum_univ_four]
            simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              List.replicate_zero, R_nil, LinearMap.id_apply]
            norm_num
            change (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • R A (List.replicate 3 a) x = 0
            have hc : x + R A (List.replicate 3 a) x = 0 := by
              rw [add_comm]
              exact hcube x hx
            rw [← smul_add, hc, smul_zero]
          have hfr6 : 2 ≤ Module.finrank ℚ (V₆ A a) := by
            have hTW : ∀ x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhi2p 3)), R A [a] x ∈ K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (polyPhi2p 3)) := K₀'_inf_ker_aeval_inv A hbij (polyPhi2p 3)
            have h := natDegree_le_finrank_irred_ker (R A [a]) (V2p A a 3) hTW
              (irreducible_polyPhi2p Nat.prime_three)
              (by rw [natDegree_polyPhi2p Nat.prime_three]; decide) hV2p3 (fun _ hx => hx.2)
            rw [natDegree_polyPhi2p Nat.prime_three, ← V6_eq_V2p3 A a] at h
            exact h
          have hd2 : 2 ≤ Module.finrank ℚ (K₀' A a) :=
            le_trans hfr6 (Submodule.finrank_mono inf_le_left)
          by_cases hV2_bot : V₂ A a = ⊥
          · have hKeq : K₀' A a = V₆ A a := by rw [← hsup, hV2_bot, bot_sup_eq]
            let p6 : Fin 3 → ℚ := fun j => if j.1 = 1 then -1 else 1
            have hp6_top : p6 (Fin.last 2) ≠ 0 := by norm_num [p6]
            have hann_p6 : ∀ x ∈ K₀' A a, ∑ j : Fin 3, p6 j • R A (List.replicate j.1 a) x = 0 := by
              intro x hx
              have hx6 : x ∈ V₆ A a := hKeq ▸ hx
              have h6 : R A (List.replicate 2 a) x - R A [a] x + x = 0 := hx6.2
              have hp0 : p6 0 = 1 := rfl
              have hp1 : p6 1 = -1 := rfl
              have hp2 : p6 2 = 1 := rfl
              rw [Fin.sum_univ_three, hp0, hp1, hp2]
              change (1 : ℚ) • R A [] x + (-1 : ℚ) • R A [a] x +
                (1 : ℚ) • R A (List.replicate 2 a) x = 0
              rw [R_nil, LinearMap.id_apply, one_smul, neg_one_smul]
              have hrew : x + -(R A [a] x) + R A (List.replicate 2 a) x =
                  R A (List.replicate 2 a) x - R A [a] x + x := by abel
              rw [one_smul, hrew, h6]
            have hspan1 := K₀'_span_of_annihilator A a hbij 2 (by decide) p6 hp6_top hann_p6
            exact master_balanced_version_B_excess A hsync a hbij 1 3 2 (by decide)
              (by simpa using hspan1) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by omega)
          · have hV2_pos : 1 ≤ Module.finrank ℚ (V₂ A a) := by
              have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hV2_bot)
              rw [finrank_bot] at hlt; omega
            have hinf26 : V₂ A a ⊓ V₆ A a = ⊥ := by
              obtain ⟨_, _, hinf⟩ := order_two_prime_decomp A a 3 Nat.prime_three (by decide) hord hbal
              rw [← V3_eq_Vp3 A a, ← V6_eq_V2p3 A a, hV3, bot_sup_eq] at hinf
              exact hinf
            have hd3 : 3 ≤ Module.finrank ℚ (K₀' A a) := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq (V₂ A a) (V₆ A a)
              rw [hsup, hinf26, finrank_bot, add_zero] at h; omega
            have hspan2 := K₀'_span_of_annihilator A a hbij 3 (by decide) c
              (by norm_num [c]) hann_c
            exact master_balanced_version_B_excess A hsync a hbij 2 3 2 (by decide)
              (by simpa using hspan2) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by omega)

end OrderSixClosure

end Cerny.BalancedFamilies
