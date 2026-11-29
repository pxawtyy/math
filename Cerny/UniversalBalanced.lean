import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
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
import Cerny.AmortizedBalanced

/-!
# Universal Amortized Balanced Permutations (Arbitrary Excess & All Composite Orders)

This module establishes:
1. `card_01_in_subspace_le_two_pow` and `card_noncomp_01_le_pow` (`2^(d - 1) - 1` bound for all `d`),
   together with `card_01_pairs_bound` (`3 * 2^(d - 2) - 2` for Version A).
2. `cyclotomic_orbit_linearIndependent` and `totient_le_finrank_cyclotomic_ker` for arbitrary `d ≥ 1`.
3. `cerny_of_bounded_excess_extensible`, `master_balanced_version_B_excess` (`n ≥ 2^(e + 2) - e - 1`),
   and `master_balanced_version_A_excess` (`n ≥ 3 * 2^(e + 1) - 2 * e - 3`) for arbitrary excess `e ≥ 1`.
4. `any_order_balanced_cerny_large_n`: Černý's exact bound `(n - 1)^2` for EVERY composite order `m ≥ 2`
   on all `n ≥ max (m + 1) (3 * 2^(m - 2) - 2 * m + 3)` states.
-/

namespace Cerny.UniversalBalanced

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced

/-! ### 1. Universal `2^d` Coordinate-Projection Bounds -/

section SubspaceBounds

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private lemma card_sdiff_univ_add (S : Finset Q) :
    (Finset.univ \ S).card + S.card = Fintype.card Q := by
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em' (q ∈ S)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma finrank_perpSubspace_le (U : Submodule ℚ (Q → ℚ)) :
    Module.finrank ℚ (perpSubspace U) + Module.finrank ℚ U ≤ Fintype.card Q := by
  have hinf : U ⊓ perpSubspace U = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxP⟩
    have hsum : ∑ q : Q, (x q) ^ 2 = 0 := by
      simpa [sq] using hxP x hxU
    rw [Submodule.mem_bot]
    ext q
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (x p))).mp hsum q
      (Finset.mem_univ q)
    exact sq_eq_zero_iff.mp h0
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (perpSubspace U)
  rw [hinf, finrank_bot, add_zero] at h
  have hle := Submodule.finrank_le (U ⊔ perpSubspace U)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  omega

lemma exists_injective_coords :
    ∀ (d : ℕ) (W : Submodule ℚ (Q → ℚ)), Module.finrank ℚ W ≤ d →
      ∃ I : Finset Q, I.card ≤ d ∧ ∀ f ∈ W, (∀ q ∈ I, f q = 0) → f = 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro W hdim
    refine ⟨∅, by simp, fun f hf _ => ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    rwa [hbot, Submodule.mem_bot] at hf
  | succ d ih =>
    intro W hdim
    by_cases hW : W = ⊥
    · refine ⟨∅, by simp, fun f hf _ => ?_⟩
      rwa [hW, Submodule.mem_bot] at hf
    · have hex : ∃ v ∈ W, v ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hW (eq_bot_iff.mpr hall)
      obtain ⟨v, hvW, hv0⟩ := hex
      have hq : ∃ q₀ : Q, v q₀ ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv0 (funext hall)
      obtain ⟨q₀, hq₀⟩ := hq
      let W' : Submodule ℚ (Q → ℚ) :=
        { carrier := {f | f ∈ W ∧ f q₀ = 0}
          zero_mem' := ⟨W.zero_mem, rfl⟩
          add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
          smul_mem' := fun c _ ha => ⟨W.smul_mem c ha.1, by simp [ha.2]⟩ }
      have hlt : W' < W := lt_of_le_of_ne (fun _ hf => hf.1) (fun hEq => hq₀ ((hEq ▸ hvW).2))
      have hdim' : Module.finrank ℚ W' ≤ d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt; omega
      obtain ⟨I', hI'card, hI'inj⟩ := ih W' hdim'
      refine ⟨insert q₀ I', le_trans (Finset.card_insert_le q₀ I') (by omega), fun f hfW hfI => ?_⟩
      have hfW' : f ∈ W' := ⟨hfW, hfI q₀ (Finset.mem_insert_self q₀ I')⟩
      exact hI'inj f hfW' (fun q hq => hfI q (Finset.mem_insert_of_mem hq))

/-- Any `d`-dimensional subspace `W ≤ (Q → ℚ)` contains at most `2^d` indicator vectors. -/
theorem card_01_in_subspace_le_two_pow
    (W : Submodule ℚ (Q → ℚ)) {d : ℕ} (hdim : Module.finrank ℚ W ≤ d)
    (G : Finset (Finset Q)) (hmem : ∀ S ∈ G, indQ S ∈ W) :
    G.card ≤ 2 ^ d := by
  classical
  obtain ⟨I, hIcard, hIinj⟩ := exists_injective_coords d W hdim
  have hinj : Set.InjOn (fun S : Finset Q => S ∩ I) (G : Set (Finset Q)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hdiff : indQ S₁ - indQ S₂ = 0 := by
      apply hIinj _ (W.sub_mem (hmem S₁ hS₁) (hmem S₂ hS₂))
      intro q hqI
      have hiff : q ∈ S₁ ↔ q ∈ S₂ := by
        have := Finset.ext_iff.mp hEq q
        simpa [Finset.mem_inter, hqI] using this
      simp [indQ, hiff]
    ext q
    have hq := congrFun hdiff q
    by_cases h1 : q ∈ S₁ <;> by_cases h2 : q ∈ S₂ <;> simp [indQ, h1, h2] at hq ⊢
  have hmaps : ∀ S ∈ G, S ∩ I ∈ I.powerset := fun S _ =>
    Finset.mem_powerset.mpr Finset.inter_subset_right
  calc G.card ≤ I.powerset.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ I.card := Finset.card_powerset I
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hIcard

/-- Complement-free `0/1` bound: `F.card ≤ 2^(d - 1) - 1` for every `d ≥ 1`. -/
theorem card_noncomp_01_le_pow [Nonempty Q]
    (W : Submodule ℚ (Q → ℚ)) {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℚ W ≤ d)
    (h1 : (fun _ : Q => (1 : ℚ)) ∈ W)
    (F : Finset (Finset Q))
    (hproper : ∀ S ∈ F, 1 ≤ S.card ∧ S.card < Fintype.card Q)
    (hmem : ∀ S ∈ F, indQ S ∈ W)
    (hncomp : ∀ S ∈ F, Finset.univ \ S ∉ F) :
    F.card ≤ 2 ^ (d - 1) - 1 := by
  classical
  let Fc := F.image (fun S => Finset.univ \ S)
  let T : Finset (Finset Q) := {∅, Finset.univ}
  let G := (F ∪ Fc) ∪ T
  have hG_mem : ∀ S ∈ G, indQ S ∈ W := by
    intro S hS
    simp only [G, Fc, T, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hS
    rcases hS with (hS | ⟨S', hS', rfl⟩) | (rfl | rfl)
    · exact hmem S hS
    · rw [indQ_compl]; exact W.sub_mem h1 (hmem S' hS')
    · have heq : indQ (∅ : Finset Q) = (0 : Q → ℚ) := by ext q; simp [indQ]
      rw [heq]; exact W.zero_mem
    · have heq : indQ (Finset.univ : Finset Q) = (fun _ => (1 : ℚ)) := by ext q; simp [indQ]
      rw [heq]; exact h1
  have hFc_card : Fc.card = F.card := Finset.card_image_of_injective F (fun S₁ S₂ h => by
    have := congrArg (fun X => Finset.univ \ X) h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
  have hdisj1 : Disjoint F Fc := by
    rw [Finset.disjoint_left]; intro S hSF hSFc
    rcases Finset.mem_image.mp hSFc with ⟨S', hS'F, rfl⟩
    exact hncomp S' hS'F hSF
  have hdisj2 : Disjoint (F ∪ Fc) T := by
    rw [Finset.disjoint_left]; intro S hS hST
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hST
    have hpropS : 1 ≤ S.card ∧ S.card < Fintype.card Q := by
      rcases Finset.mem_union.mp hS with h | h
      · exact hproper S h
      · rcases Finset.mem_image.mp h with ⟨S', hS', rfl⟩
        have h' := hproper S' hS'
        have hadd := card_sdiff_univ_add S'
        omega
    rcases hST with rfl | rfl
    · simp at hpropS
    · simp at hpropS
  have hT_card : T.card = 2 := by
    refine Finset.card_pair ?_
    intro hEq
    have := congrArg Finset.card hEq
    have hpos : 0 < Fintype.card Q := Fintype.card_pos
    simp at this; omega
  have hG_card : G.card = 2 * F.card + 2 := by
    dsimp only [G]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hFc_card, hT_card]
    omega
  have hle := card_01_in_subspace_le_two_pow W hdim G hG_mem
  rw [hG_card] at hle
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Sharp bound when complementary pairs inside `F` lie in a codimension-1 subspace `W'`:
`F.card ≤ (2^(d - 1) - 1) + (2^(d - 2) - 1)`. -/
theorem card_01_pairs_bound [Nonempty Q]
    (W W' : Submodule ℚ (Q → ℚ)) {d : ℕ} (hd : 2 ≤ d)
    (hdimW : Module.finrank ℚ W ≤ d) (hdimW' : Module.finrank ℚ W' ≤ d - 1)
    (h1W : (fun _ : Q => (1 : ℚ)) ∈ W) (h1W' : (fun _ : Q => (1 : ℚ)) ∈ W')
    (F : Finset (Finset Q))
    (hproper : ∀ S ∈ F, 1 ≤ S.card ∧ S.card < Fintype.card Q)
    (hmemW : ∀ S ∈ F, indQ S ∈ W)
    (hpairW' : ∀ S ∈ F, Finset.univ \ S ∈ F → indQ S ∈ W') :
    F.card ≤ (2 ^ (d - 1) - 1) + (2 ^ (d - 2) - 1) := by
  classical
  let Both := F.filter (fun S => Finset.univ \ S ∈ F)
  let Single := F.filter (fun S => Finset.univ \ S ∉ F)
  let SingleC := Single.image (fun S => Finset.univ \ S)
  let T : Finset (Finset Q) := {∅, Finset.univ}
  have hT_card : T.card = 2 := by
    refine Finset.card_pair ?_
    intro hEq
    have := congrArg Finset.card hEq
    have hpos : 0 < Fintype.card Q := Fintype.card_pos
    simp at this; omega
  have hF_split : Single.card + Both.card = F.card := by
    have := Finset.card_filter_add_card_filter_not (s := F) (p := fun S => Finset.univ \ S ∈ F)
    dsimp only [Single, Both]; omega
  have hSC_card : SingleC.card = Single.card := Finset.card_image_of_injective Single (fun S₁ S₂ h => by
    have := congrArg (fun X => Finset.univ \ X) h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
  have hcompl_invol : ∀ S : Finset Q, Finset.univ \ (Finset.univ \ S) = S :=
    fun S => Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  have hd_S_B : Disjoint Single Both := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd_SB_SC : Disjoint (Single ∪ Both) SingleC := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h2 with ⟨S', hS', rfl⟩
    have hS'n : Finset.univ \ S' ∉ F := (Finset.mem_filter.mp hS').2
    rcases Finset.mem_union.mp h1 with h | h
    · exact hS'n (Finset.mem_filter.mp h).1
    · exact hS'n (Finset.mem_filter.mp h).1
  have hprop_all : ∀ S ∈ (Single ∪ Both) ∪ SingleC, 1 ≤ S.card ∧ S.card < Fintype.card Q := by
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h
      · exact hproper S (Finset.mem_filter.mp h).1
      · exact hproper S (Finset.mem_filter.mp h).1
    · rcases Finset.mem_image.mp h2 with ⟨S', hS', rfl⟩
      have h' := hproper S' (Finset.mem_filter.mp hS').1
      have hadd := card_sdiff_univ_add S'
      omega
  have hd_G_T : Disjoint ((Single ∪ Both) ∪ SingleC) T := by
    rw [Finset.disjoint_left]; intro S hS hST
    have hp := hprop_all S hS
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hST
    rcases hST with rfl | rfl <;> simp at hp
  have hd_B_T : Disjoint Both T := by
    rw [Finset.disjoint_left]; intro S hS hST
    have hp := hproper S (Finset.mem_filter.mp hS).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hST
    rcases hST with rfl | rfl <;> simp at hp
  have h1_bound : 2 * Single.card + Both.card + 2 ≤ 2 ^ d := by
    have hG_mem : ∀ S ∈ ((Single ∪ Both) ∪ SingleC) ∪ T, indQ S ∈ W := by
      intro S hS
      simp only [Finset.mem_union, Finset.mem_image, T, Finset.mem_insert,
        Finset.mem_singleton, SingleC] at hS
      rcases hS with ((h | h) | ⟨S', hS', rfl⟩) | (rfl | rfl)
      · exact hmemW S (Finset.mem_filter.mp h).1
      · exact hmemW S (Finset.mem_filter.mp h).1
      · rw [indQ_compl]; exact W.sub_mem h1W (hmemW S' (Finset.mem_filter.mp hS').1)
      · have heq : indQ (∅ : Finset Q) = (0 : Q → ℚ) := by ext q; simp [indQ]
        rw [heq]; exact W.zero_mem
      · have heq : indQ (Finset.univ : Finset Q) = (fun _ => (1 : ℚ)) := by ext q; simp [indQ]
        rw [heq]; exact h1W
    have hcard := card_01_in_subspace_le_two_pow W hdimW _ hG_mem
    rw [Finset.card_union_of_disjoint hd_G_T, Finset.card_union_of_disjoint hd_SB_SC,
      Finset.card_union_of_disjoint hd_S_B, hSC_card, hT_card] at hcard
    omega
  have h2_bound : Both.card + 2 ≤ 2 ^ (d - 1) := by
    have hB_mem : ∀ S ∈ Both ∪ T, indQ S ∈ W' := by
      intro S hS
      simp only [Finset.mem_union, T, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with h | (rfl | rfl)
      · have hm := Finset.mem_filter.mp h
        exact hpairW' S hm.1 hm.2
      · have heq : indQ (∅ : Finset Q) = (0 : Q → ℚ) := by ext q; simp [indQ]
        rw [heq]; exact W'.zero_mem
      · have heq : indQ (Finset.univ : Finset Q) = (fun _ => (1 : ℚ)) := by ext q; simp [indQ]
        rw [heq]; exact h1W'
    have hcard := card_01_in_subspace_le_two_pow W' hdimW' _ hB_mem
    rw [Finset.card_union_of_disjoint hd_B_T, hT_card] at hcard
    exact hcard
  have hp1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hp2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm]
  have hp3 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
  omega

end SubspaceBounds

/-! ### 2. Universal Cyclotomic Independence Lemma -/

section CyclotomicUniversal

/-- If `v ≠ 0` is annihilated by `Φ_d(T)` (`d ≥ 1`) over `ℚ`, then `{T^j v | j < φ(d)}`
is linearly independent over `ℚ`. -/
lemma cyclotomic_orbit_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) {d : ℕ} (hd : 1 ≤ d) {v : V} (hv : v ≠ 0)
    (hann : Polynomial.aeval T (Polynomial.cyclotomic d ℚ) v = 0) :
    LinearIndependent ℚ (fun j : Fin (Nat.totient d) => (T ^ j.1) v) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hcoeff
  let g : Polynomial ℚ := ∑ j : Fin (Nat.totient d), Polynomial.C (coeff j) * Polynomial.X ^ j.1
  have hdeg_g : g.natDegree < (Polynomial.cyclotomic d ℚ).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    have hφ_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]; exact hφ_pos
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      apply (Finset.sup_le fun j _ => ?_).trans_lt (by omega : Nat.totient d - 1 < Nat.totient d)
      calc (Polynomial.C (coeff j) * Polynomial.X ^ j.1).natDegree
          ≤ (Polynomial.C (coeff j)).natDegree + (Polynomial.X ^ j.1).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + j.1 := by simp
        _ ≤ Nat.totient d - 1 := by omega
  have hg_eval : Polynomial.aeval T g v = 0 := by
    simp only [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact hcoeff
  let I : Ideal (Polynomial ℚ) :=
    { carrier := {P | Polynomial.aeval T P v = 0}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at *; rw [h₁, h₂, add_zero]
      smul_mem' := fun P₁ _ h₂ => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        change (Polynomial.aeval T P₁) ((Polynomial.aeval T _) v) = 0; rw [h₂, map_zero] }
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd
  have hdvd : Polynomial.cyclotomic d ℚ ∣ g := by
    by_contra hndvd
    obtain ⟨a₁, b₁, hab⟩ := (hirr.coprime_iff_not_dvd.mpr hndvd).symm
    have h1 : (1 : Polynomial ℚ) ∈ I := by
      rw [← hab]; exact I.add_mem (I.smul_mem a₁ hg_eval) (I.smul_mem b₁ hann)
    simp [I, hv] at h1
  have hg_zero : g = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg_g
  intro j
  have hcj := congrArg (fun P : Polynomial ℚ => P.coeff j.1) hg_zero
  simp [g] at hcj
  rw [Finset.sum_eq_single j] at hcj
  · simpa [Polynomial.coeff_C_mul_X_pow] using hcj
  · intro k _ hkj
    have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hne]
  · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs

/-- Every nontrivial `T`-invariant subspace `W` annihilated by `Φ_d(T)` has `finrank ℚ W ≥ φ(d)`. -/
lemma totient_le_finrank_cyclotomic_ker {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V]
    (T : V →ₗ[ℚ] V) (W : Submodule ℚ V) (hTW : ∀ x ∈ W, T x ∈ W)
    {d : ℕ} (hd : 1 ≤ d) (hW_ne : W ≠ ⊥)
    (hann : ∀ x ∈ W, Polynomial.aeval T (Polynomial.cyclotomic d ℚ) x = 0) :
    Nat.totient d ≤ Module.finrank ℚ W := by
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra hall; push_neg at hall; exact hW_ne (eq_bot_iff.mpr hall)
  obtain ⟨v, hvW, hv0⟩ := hex
  have hli := cyclotomic_orbit_linearIndependent T hd hv0 (hann v hvW)
  have hpow_mem : ∀ k : ℕ, (T ^ k) v ∈ W := by
    intro k
    induction k with
    | zero => simpa using hvW
    | succ k ih =>
      rw [pow_succ']
      exact hTW _ ih
  have hsub : Submodule.span ℚ (Set.range (fun j : Fin (Nat.totient d) => (T ^ j.1) v)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hpow_mem j.1
  calc Nat.totient d = Fintype.card (Fin (Nat.totient d)) := (Fintype.card_fin _).symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin (Nat.totient d) => (T ^ j.1) v))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℚ W := Submodule.finrank_mono hsub

end CyclotomicUniversal

private lemma exp_bound_B (e : ℕ) : e + 3 ≤ 2 ^ (e + 2) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hrewrite : e + 1 + 2 = (e + 2) + 1 := by omega
    rw [hrewrite, pow_succ]
    omega

private lemma exp_bound_B' (e : ℕ) : e + 4 ≤ 2 ^ (e + 2) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hrewrite : e + 1 + 2 = (e + 2) + 1 := by omega
    rw [hrewrite, pow_succ]
    omega

private lemma exp_bound_A (e : ℕ) : 2 * e + 5 ≤ 3 * 2 ^ (e + 1) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    nlinarith

/-! ### 3. Arbitrary-Excess Amortized Assembly & Master Theorems -/

section ArbitraryExcess

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Universal Bounded-Excess Amortized Černý Assembly:**
If `Bad : Fin (e + 1) → Finset (Finset Q)` is a nested hierarchy of bad sets whose cardinalities
sum to at most `n - 2`, and every proper nonempty subset `S` extends in length
`≤ (n - 1) + #{k | S ∈ Bad k}`, then `rt(A) ≤ (n - 1)^2`. -/
theorem cerny_of_bounded_excess_extensible [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hcard : ∑ k : Fin (e + 1), (Bad k).card + 2 ≤ Fintype.card Q)
    (hext : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α,
        w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) ∧
        S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let n := Fintype.card Q
  have hn2 : 2 ≤ n := by omega
  obtain ⟨c₀, b₀, hc₀_card⟩ := A.exists_collision_letter_of_isSync hsync hn2
  let S₁ := A.preimage {c₀} [b₀]
  have hchain : ∀ d : ℕ, ∀ S : Finset Q, S.card + d = n → 2 ≤ S.card →
      ∃ (s : ℕ) (T : Fin (s + 1) → Finset Q) (ws : Fin s → List α),
        T 0 = S ∧ T (Fin.last s) = Finset.univ ∧
        (∀ i : Fin s, T i.succ = A.preimage (T i.castSucc) (ws i)) ∧
        (∀ i : Fin s, (T i.castSucc).card < (T i.succ).card) ∧
        (∀ i : Fin s, (ws i).length ≤
          (n - 1) + ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro S hd hS2
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨0, fun _ => Finset.univ, Fin.elim0,
          (Finset.eq_univ_of_card S (by omega)).symm, rfl,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · obtain ⟨u, hu_len, hu_gt⟩ := hext S (by omega) (by omega)
        let S' := A.preimage S u
        have hd' : S'.card + (n - S'.card) = n := by
          have := Finset.card_le_univ S'; dsimp only [S', n] at *; omega
        obtain ⟨s, T, ws, hT0, hTlast, hTstep, hTinc, hTlen⟩ :=
          ih (n - S'.card) (by dsimp only [S', n] at *; omega) S' hd' (by dsimp only [S'] at *; omega)
        let T' : Fin (s + 2) → Finset Q := fun i =>
          if h : i.1 = 0 then S else T ⟨i.1 - 1, by omega⟩
        let ws' : Fin (s + 1) → List α := fun i =>
          if h : i.1 = 0 then u else ws ⟨i.1 - 1, by omega⟩
        refine ⟨s + 1, T', ws', by simp [T'], ?_, ?_, ?_, ?_⟩
        · dsimp only [T']; rw [dif_neg (by simp)]
          have hlast : (⟨(Fin.last (s + 1)).1 - 1, by simp⟩ : Fin (s + 1)) = Fin.last s :=
            Fin.ext (by simp)
          rw [hlast]; exact hTlast
        · intro i
          by_cases hi : i.1 = 0
          · dsimp only [T', ws']
            rw [dif_neg (by simp), dif_pos (show i.castSucc.1 = 0 from hi), dif_pos hi]
            have h0 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp [hi])
            rw [h0, hT0]
          · dsimp only [T', ws']
            rw [dif_neg (by simp), dif_neg (show i.castSucc.1 ≠ 0 from hi), dif_neg hi]
            have h1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = (⟨i.1 - 1, by omega⟩ : Fin s).succ :=
              Fin.ext (by simp; omega)
            have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            rw [h1, h2]; exact hTstep ⟨i.1 - 1, by omega⟩
        · intro i
          by_cases hi : i.1 = 0
          · dsimp only [T']
            rw [dif_pos (show i.castSucc.1 = 0 from hi), dif_neg (by simp)]
            have h0 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp [hi])
            rw [h0, hT0]; exact hu_gt
          · dsimp only [T']
            rw [dif_neg (show i.castSucc.1 ≠ 0 from hi), dif_neg (by simp)]
            have h1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = (⟨i.1 - 1, by omega⟩ : Fin s).succ :=
              Fin.ext (by simp; omega)
            have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            rw [h1, h2]; exact hTinc ⟨i.1 - 1, by omega⟩
        · intro i
          by_cases hi : i.1 = 0
          · have hi' : i = 0 := Fin.ext hi
            have hcast : i.castSucc = (0 : Fin (s + 2)) := Fin.ext hi
            simp [T', ws', hi', hcast]
            simpa using hu_len
          · have hi0 : i ≠ 0 := fun h => hi (congrArg (fun z : Fin (s + 1) => z.1) h)
            have hcast : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            have hcastT : T' i.castSucc = T ⟨i.1 - 1, by omega⟩ := by
              dsimp only [T']
              rw [dif_neg (show i.castSucc.1 ≠ 0 from hi), hcast]
              rfl
            simp [ws', hi0]
            rw [hcastT, Finset.card_filter]
            exact hTlen ⟨i.1 - 1, by omega⟩
  obtain ⟨s, T, ws, hT0, hTlast, hTstep, hTinc, hTlen⟩ :=
    hchain (n - S₁.card) S₁ (by have := Finset.card_le_univ S₁; omega) hc₀_card
  have hT_mono : ∀ a b : ℕ, (hb : b ≤ s) → (hab : a < b) →
      (T ⟨a, Nat.lt_trans (Nat.lt_of_lt_of_le hab hb) (Nat.lt_succ_self s)⟩).card <
        (T ⟨b, Nat.lt_succ_of_le hb⟩).card := by
    intro a b hb hab
    induction b generalizing a with
    | zero => exact (Nat.not_lt_zero a hab).elim
    | succ b ihb =>
      have hb_lt : b < s := Nat.lt_of_succ_le hb
      have hstep_b : (T ⟨b, Nat.lt_trans hb_lt (Nat.lt_succ_self s)⟩).card <
          (T ⟨b + 1, Nat.lt_succ_of_le hb⟩).card := by simpa using hTinc ⟨b, hb_lt⟩
      by_cases heq : a = b
      · subst a; simpa using hstep_b
      · exact lt_trans (ihb a (Nat.le_trans (Nat.le_succ b) hb)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hab) heq)) hstep_b
  have hT_inj : Function.Injective (fun i : Fin s => T i.castSucc) := by
    intro i j hEq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd (congrArg Finset.card hEq) (ne_of_lt (hT_mono i.1 j.1 (by omega) hlt))
    · exact Fin.ext heq
    · exact absurd (congrArg Finset.card hEq) (ne_of_gt (hT_mono j.1 i.1 (by omega) hgt))
  have hs_le : s ≤ n - 2 := by
    have hgrow : ∀ k (hk : k ≤ s), 2 + k ≤ (T ⟨k, by omega⟩).card := by
      intro k
      induction k with
      | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (s + 1)) = 0 from rfl, hT0]; exact hc₀_card
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 : (T ⟨k, by omega⟩).card < (T ⟨k + 1, by omega⟩).card := hTinc ⟨k, by omega⟩
        omega
    have hlast := hgrow s le_rfl
    rw [show (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s from rfl, hTlast, Finset.card_univ] at hlast
    change 2 + s ≤ n at hlast; omega
  let T_full : Fin (s + 2) → Finset Q := fun i =>
    if h : i.1 = 0 then {c₀} else T ⟨i.1 - 1, by omega⟩
  let ws_full : Fin (s + 1) → List α := fun i =>
    if h : i.1 = 0 then [b₀] else ws ⟨i.1 - 1, by omega⟩
  obtain ⟨u, hu_sync, hu_len⟩ := Aut.isSyncWord_of_chain A (s + 1) T_full ws_full c₀
    (by simp [T_full])
    (by
      dsimp only [T_full]; rw [dif_neg (by simp)]
      have hlast : (⟨(Fin.last (s + 1)).1 - 1, by simp⟩ : Fin (s + 1)) = Fin.last s :=
        Fin.ext (by simp)
      rw [hlast]; exact hTlast)
    (fun i => by
      by_cases hi : i.1 = 0
      · have hi' : i = 0 := Fin.ext hi
        simp [T_full, ws_full, hi', hT0, S₁]
      · let j : Fin s := ⟨i.1 - 1, by omega⟩
        have hi' : i ≠ 0 := fun h => hi (by simpa using congrArg Fin.val h)
        have hsucc : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = j.succ := by
          dsimp only [j]; exact Fin.ext (by simp; omega)
        have hcast : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) = j.castSucc := by
          dsimp only [j]; exact Fin.ext (by simp)
        simp [T_full, ws_full, hi', hsucc, hcast]
        have hi_succ : i = j.succ := by dsimp only [j]; exact Fin.ext (by simp; omega)
        have hsub : T j.succ ⊆ A.preimage (T j.castSucc) (ws j) := by rw [hTstep j]
        have hj_cast : (⟨j.1, by omega⟩ : Fin (s + 1)) = j.castSucc := rfl
        simpa [hi_succ, hj_cast] using hsub)
  refine ⟨u, hu_sync, ?_⟩
  rw [hu_len, Fin.sum_univ_succ]
  have hw0 : ws_full 0 = [b₀] := by simp [ws_full]
  have hws : ∀ i : Fin s, ws_full i.succ = ws i := fun i => by simp [ws_full]
  rw [hw0, List.length_singleton]; simp_rw [hws]
  have hsum_le : ∑ i : Fin s, (ws i).length ≤
      s * (n - 1) + ∑ k : Fin (e + 1), (Bad k).card := by
    calc ∑ i : Fin s, (ws i).length
        ≤ ∑ i : Fin s, ((n - 1) + ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0) :=
          Finset.sum_le_sum fun i _ => hTlen i
      _ = s * (n - 1) + ∑ k : Fin (e + 1),
            (Finset.univ.filter (fun i : Fin s => T i.castSucc ∈ Bad k)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro k _; rw [Finset.card_filter]
      _ ≤ s * (n - 1) + ∑ k : Fin (e + 1), (Bad k).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun k _ => by
            calc (Finset.univ.filter (fun i : Fin s => T i.castSucc ∈ Bad k)).card
                = ((Finset.univ.filter (fun i : Fin s => T i.castSucc ∈ Bad k)).image
                    (fun i : Fin s => T i.castSucc)).card :=
                  (Finset.card_image_of_injective _ hT_inj).symm
              _ ≤ (Bad k).card := Finset.card_le_card fun X hX => by
                  rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
                  exact (Finset.mem_filter.mp hi).2) _
  have hs' : s * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hs_le
  have harith : 1 + (n - 2) * (n - 1) + (n - 2) = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]; ring
  change 1 + ∑ i : Fin s, (ws i).length ≤ (n - 1) ^ 2
  omega

/-- Saturation index `t_sat` of the fixed Krylov chain (replaces `krylovChain_dichotomy`
and works uniformly for every excess `e ≥ 1`). -/
lemma krylovChain_tsat [Nonempty Q] (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) (J : ℕ)
    (hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)})
    (hext_any : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α, S.card < (A.preimage S w).card) :
    ∃ t_sat : ℕ,
      t_sat ≤ Fintype.card Q - 1 - Module.finrank ℚ (K₀' A a) ∧
      (∀ t ≤ t_sat, Module.finrank ℚ (K₀' A a) + t ≤ Module.finrank ℚ (krylovChain A a J t)) ∧
      (∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
        indQ S ∉ perpSubspace (krylovChain A a J t_sat)) := by
  classical
  let n := Fintype.card Q
  let d₀ := Module.finrank ℚ (K₀' A a)
  let sat : ℕ → Prop := fun t =>
    krylovChain A a J t = krylovChain A a J (t + 1) ∨
    Module.finrank ℚ (krylovChain A a J t) = n - 1
  have hd₀_le : d₀ ≤ n - 1 := by
    have h := Submodule.finrank_mono (K₀'_le_K0 A a)
    rwa [finrank_ker_sumLin] at h
  have hex : ∃ t, sat t := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ t, d₀ + t ≤ Module.finrank ℚ (krylovChain A a J t) := by
      intro t
      induction t with
      | zero => rw [add_zero, krylovChain_zero_eq A a J hspan]
      | succ t ih =>
        have hlt : krylovChain A a J t < krylovChain A a J (t + 1) :=
          lt_of_le_of_ne (krylovChain_mono A a J (Nat.le_succ t)) (fun h => (hno t) (Or.inl h))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have htop := hgrow (n - 1 - d₀)
    have hle : Module.finrank ℚ (krylovChain A a J (n - 1 - d₀)) ≤ n - 1 := by
      have := Submodule.finrank_mono (krylovChain_le_K0 A a J (n - 1 - d₀))
      rwa [finrank_ker_sumLin] at this
    exact (hno (n - 1 - d₀)) (Or.inr (by omega))
  let t_sat := Nat.find hex
  have hspec : sat t_sat := Nat.find_spec hex
  have hgrow : ∀ t ≤ t_sat, d₀ + t ≤ Module.finrank ℚ (krylovChain A a J t) := by
    intro t
    induction t with
    | zero => intro _; rw [add_zero, krylovChain_zero_eq A a J hspan]
    | succ t ih =>
      intro ht
      have hmin : ¬ sat t := Nat.find_min hex (by omega)
      have hne : krylovChain A a J t ≠ krylovChain A a J (t + 1) := fun h => hmin (Or.inl h)
      have hlt : krylovChain A a J t < krylovChain A a J (t + 1) :=
        lt_of_le_of_ne (krylovChain_mono A a J (Nat.le_succ t)) hne
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have hle_max : t_sat ≤ n - 1 - d₀ := by
    have h1 := hgrow t_sat le_rfl
    have h2 : Module.finrank ℚ (krylovChain A a J t_sat) ≤ n - 1 := by
      have := Submodule.finrank_mono (krylovChain_le_K0 A a J t_sat)
      rwa [finrank_ker_sumLin] at this
    omega
  refine ⟨t_sat, hle_max, hgrow, fun S hS1 hSlt hmem => ?_⟩
  obtain ⟨w, hw⟩ := hext_any S hS1 hSlt
  have hρw : ρ A w ∈ krylovChain A a J t_sat := by
    rcases hspec with hstab | htop
    · exact ρ_mem_krylovChain_of_stable A hbij J hspan hstab w
    · have hEq : krylovChain A a J t_sat = K₀ Q :=
        Submodule.eq_of_le_of_finrank_eq (krylovChain_le_K0 A a J t_sat)
          (by rw [finrank_ker_sumLin]; exact htop)
      rw [hEq]; exact ρ_mem_K0 A w
  have h0 : ∑ q ∈ S, ρ A w q = 0 := by
    have hdot := hmem (ρ A w) hρw
    have hrew : ∑ q : Q, ρ A w q * indQ S q = ∑ q ∈ S, ρ A w q := by
      calc ∑ q : Q, ρ A w q * indQ S q
          = ∑ q : Q, if q ∈ S then ρ A w q else 0 :=
            Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
        _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), ρ A w q := (Finset.sum_filter _ _).symm
        _ = ∑ q ∈ S, ρ A w q := by congr 1; ext q; simp
    rwa [hrew] at hdot
  rw [sum_ρ_subset] at h0
  have hEq : (A.preimage S w).card = S.card := Nat.cast_injective (sub_eq_zero.mp h0)
  omega

private lemma indQ_mem_perp_iff {U : Submodule ℚ (Q → ℚ)} {S : Finset Q} :
    indQ S ∈ perpSubspace U ↔ ∀ x ∈ U, ∑ q ∈ S, x q = 0 := by
  have hdot : ∀ x : Q → ℚ, ∑ q : Q, x q * indQ S q = ∑ q ∈ S, x q := fun x => by
    calc ∑ q : Q, x q * indQ S q
        = ∑ q : Q, if q ∈ S then x q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), x q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ S, x q := by congr 1; ext q; simp
  exact ⟨fun h x hx => (hdot x) ▸ h x hx, fun h x hx => (hdot x).symm ▸ h x hx⟩

private lemma exists_pos_of_weighted_sum_zero {m : ℕ}
    (c f : Fin m → ℚ) (hc : ∀ j, 0 ≤ c j)
    (hsum : ∑ j : Fin m, c j * f j = 0)
    (j₀ : Fin m) (hneg : c j₀ * f j₀ < 0) :
    ∃ j : Fin m, 0 < f j := by
  by_contra hall; push_neg at hall
  have hle : ∑ j ∈ Finset.univ.erase j₀, c j * f j ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (hall j)
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => c j * f j) (Finset.mem_univ j₀)
  linarith

private lemma sum_versionB_bound (e : ℕ) :
    ∑ k : Fin (e + 1), (2 ^ (1 + e - k.1) - 1) = 2 ^ (e + 2) - e - 3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    have hshift : ∑ k : Fin (e + 1), (2 ^ (1 + (e + 1) - (k.1 + 1)) - 1) =
        ∑ k : Fin (e + 1), (2 ^ (1 + e - k.1) - 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 ≤ e := Nat.le_of_lt_succ k.2
      have he1 : 1 + (e + 1) - (k.1 + 1) = 1 + e - k.1 := by omega
      rw [he1]
    rw [hshift, ih]
    have h1 : 2 ^ (e + 3) = 2 ^ (e + 2) + 2 ^ (e + 2) := by rw [pow_succ]; omega
    have h2 : e + 3 ≤ 2 ^ (e + 2) := exp_bound_B e
    have h3 : 1 + (e + 1) = e + 2 := by omega
    rw [h3]
    have h2' : e + 4 ≤ 2 ^ (e + 2) := exp_bound_B' e
    rw [h1]
    omega

private lemma sum_versionA_bound (e : ℕ) :
    1 + ∑ k : Fin e, ((2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1)) =
      3 * 2 ^ (e + 1) - 2 * e - 5 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    have hshift : ∑ k : Fin e, ((2 ^ (1 + (e + 1) - (k.1 + 1)) - 1) +
          (2 ^ ((e + 1) - (k.1 + 1)) - 1)) =
        ∑ k : Fin e, ((2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 ≤ e := Nat.le_of_lt k.2
      have he1 : 1 + (e + 1) - (k.1 + 1) = 1 + e - k.1 := by omega
      have he2 : (e + 1) - (k.1 + 1) = e - k.1 := by omega
      rw [he1, he2]
    rw [hshift]
    have hp1 : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := by rw [pow_succ, mul_comm]
    have hp2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, mul_comm]
    have hge : 2 * e + 5 ≤ 3 * 2 ^ (e + 1) := exp_bound_A e
    have h1 : 1 + (e + 1) = e + 2 := by omega
    rw [h1]; omega

/-- **Arbitrary-Excess Master Theorem (Version B):**
For any excess `e ≥ 1`, if `D + J ≤ d₀ + e`, `J + 1 ≤ d₀`, `D + J + 2 ≤ n`, and
`2^(e + 2) - e - 1 ≤ n`, then `rt(A) ≤ (n - 1)^2`. -/
theorem master_balanced_version_B_excess [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (J D e : ℕ) (he : 1 ≤ e)
    (hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)})
    (c : Fin (D + 1) → ℚ)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hc0_pos : 0 < c 0) (hc_sum : ∑ j : Fin (D + 1), c j = 1)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    (hJ_lt : J + 1 ≤ Module.finrank ℚ (K₀' A a))
    (hexcess : D + J ≤ Module.finrank ℚ (K₀' A a) + e)
    (hroom : Module.finrank ℚ (K₀' A a) + e + 2 ≤ Fintype.card Q)
    (hn_ge : 2 ^ (e + 2) - e - 1 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let n := Fintype.card Q
  let d₀ := Module.finrank ℚ (K₀' A a)
  have hext_any : ∀ S : Finset Q, 1 ≤ S.card → S.card < n →
      ∃ w : List α, S.card < (A.preimage S w).card := by
    intro S hS1 hSlt
    obtain ⟨w, _, hw⟩ := master_balanced_version_B_span A hsync a hbij J D hspan c
      hc_nonneg hc0_pos hc_sum hann hS1 hSlt
    exact ⟨w, hw⟩
  obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ :=
    krylovChain_tsat A hbij J hspan hext_any
  have hext_from_det : ∀ (S : Finset Q) (b : α) (j_star : ℕ) (u : List α),
      b ≠ a → j_star ≤ J →
      (A.preimage S u).card = S.card →
      (A.preimage S (b :: List.replicate j_star a ++ u)).card ≠ S.card →
      (S.card < (A.preimage S (b :: List.replicate j_star a ++ u)).card) ∨
      ((Finset.univ \ S).card < (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card ∧
       ∃ j : Fin (D + 1),
         S.card < (A.preimage S (b :: List.replicate (j_star + j.1) a ++ u)).card) := by
    intro S b j_star u hb hj hu_eq hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      refine ⟨?_, ?_⟩
      · have h1 : (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card +
            (A.preimage S (b :: List.replicate j_star a ++ u)).card = n := by
          have hEq : A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u) =
              Finset.univ \ A.preimage S (b :: List.replicate j_star a ++ u) := by
            ext p; simp [Aut.preimage]
          rw [hEq]; exact card_sdiff_univ_add _
        have h2 := card_sdiff_univ_add S
        omega
      · have hmem : ρ A (b :: List.replicate j_star a) ∈ K₀' A a :=
          Submodule.subset_span ⟨b, j_star, hb, rfl⟩
        have hann_u : ∑ j : Fin (D + 1),
            c j • R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a))) = 0 := by
          have h0 := congrArg (R A u) (hann _ hmem)
          rw [map_sum, map_zero] at h0; simpa [map_smul] using h0
        have hsum_zero : ∑ j : Fin (D + 1),
            c j * (((A.preimage S (b :: List.replicate (j_star + j.1) a ++ u)).card : ℚ) -
              (S.card : ℚ)) = 0 := by
          have hS0 : ∑ q ∈ S, (∑ j : Fin (D + 1),
              c j • R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a)))) q = 0 := by
            rw [hann_u]; simp
          rw [← hS0]
          calc ∑ j : Fin (D + 1),
                c j * (((A.preimage S (b :: List.replicate (j_star + j.1) a ++ u)).card : ℚ) -
                  (S.card : ℚ))
              = ∑ j : Fin (D + 1), c j * ∑ q ∈ S,
                  R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a))) q := by
                refine Finset.sum_congr rfl fun j _ => ?_
                congr 1
                rw [ρ_append_replicate_a A hbij]
                have hrep : (b :: List.replicate j_star a) ++ List.replicate j.1 a =
                    b :: List.replicate (j_star + j.1) a := by
                  rw [List.cons_append, List.replicate_add]
                rw [hrep, ρ_eq_R_ones_sub A (b :: List.replicate (j_star + j.1) a), map_sub]
                have hRapp : R A u (R A (b :: List.replicate (j_star + j.1) a) (fun _ => 1)) =
                    R A (b :: List.replicate (j_star + j.1) a ++ u) (fun _ => 1) := by
                  rw [R_append]; rfl
                rw [hRapp]
                have hdiff : R A (b :: List.replicate (j_star + j.1) a ++ u) (fun _ => 1) -
                    R A u (fun _ => 1) =
                    ρ A (b :: List.replicate (j_star + j.1) a ++ u) - ρ A u := by
                  rw [ρ_eq_R_ones_sub, ρ_eq_R_ones_sub]; abel
                rw [hdiff]
                simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_ρ_subset, hu_eq, sub_self,
                  sub_zero]
            _ = ∑ j : Fin (D + 1), ∑ q ∈ S,
                  (c j • R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a)))) q := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => rfl
            _ = ∑ q ∈ S, ∑ j : Fin (D + 1),
                  (c j • R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a)))) q :=
                Finset.sum_comm
            _ = ∑ q ∈ S, (∑ j : Fin (D + 1),
                  c j • R A u (R A (List.replicate j.1 a) (ρ A (b :: List.replicate j_star a)))) q := by
                refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_apply]
        have hneg0 : c 0 * (((A.preimage S (b :: List.replicate (j_star + (0 : Fin (D + 1)).1) a ++ u)).card : ℚ) -
            (S.card : ℚ)) < 0 := by
          simpa using mul_neg_of_pos_of_neg hc0_pos (sub_neg.mpr (Nat.cast_lt.mpr hlt))
        obtain ⟨j, hjpos⟩ := exists_pos_of_weighted_sum_zero c
          (fun j => ((A.preimage S (b :: List.replicate (j_star + j.1) a ++ u)).card : ℚ) - (S.card : ℚ))
          hc_nonneg hsum_zero 0 hneg0
        exact ⟨j, Nat.cast_lt.mp (sub_pos.mp hjpos)⟩
    · left; exact hgt
  let Bad : Fin (e + 1) → Finset (Finset Q) := fun k =>
    Finset.univ.filter (fun S =>
      1 ≤ S.card ∧ S.card < n ∧
      ¬ ∃ w : List α, w.length ≤ n + k.1 - 1 ∧ S.card < (A.preimage S w).card)
  have hBad_card : ∀ k : Fin (e + 1), (Bad k).card ≤ 2 ^ (1 + e - k.1) - 1 := by
    intro k
    let m_k := n + k.1 - 2 - (d₀ + e)
    by_cases hts : t_sat ≤ m_k
    · have hemp : Bad k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u, by simp; dsimp only [m_k, d₀, n] at *; omega, hgt⟩
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          exact hm.2.2 ⟨b :: List.replicate (j_star + j.1) a ++ u,
            by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hdim_perp : Module.finrank ℚ (perpSubspace (krylovChain A a J m_k)) ≤ 2 + e - k.1 := by
        have h1 := finrank_perpSubspace_le (krylovChain A a J m_k)
        have h2 := hgrow m_k (by omega)
        dsimp only [m_k, d₀, n] at h1 h2 hroom ⊢; omega
      have hprop : ∀ S ∈ Bad k, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
        have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
      have hmem_and_nc : ∀ S ∈ Bad k,
          indQ S ∈ perpSubspace (krylovChain A a J m_k) ∧ Finset.univ \ S ∉ Bad k := by
        intro S hS
        have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n - 1 := by
          simp; dsimp only [d₀, n] at *; omega
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
        · exact absurd ⟨b :: List.replicate j_star a ++ u, by omega, hgt⟩ hm.2.2
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          have ht'_ge : m_k + 1 ≤ t' := by
            by_contra hlt
            exact hm.2.2 ⟨b :: List.replicate (j_star + j.1) a ++ u,
              by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
          have hperp := ht'_prev (by omega)
          refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
          intro _ _; exact ⟨b :: List.replicate j_star a ++ u, by omega, hcgt⟩
      have hres := card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_k))
        (by omega : 1 ≤ 2 + e - k.1) hdim_perp
        (ones_mem_perpSubspace_krylovChain A a J m_k) (Bad k) hprop
        (fun S hS => (hmem_and_nc S hS).1) (fun S hS => (hmem_and_nc S hS).2)
      have hsub : 2 + e - k.1 - 1 = 1 + e - k.1 := by omega
      rwa [hsub] at hres
  have hsum_card : ∑ k : Fin (e + 1), (Bad k).card + 2 ≤ Fintype.card Q := by
    have h1 : ∑ k : Fin (e + 1), (Bad k).card ≤ ∑ k : Fin (e + 1), (2 ^ (1 + e - k.1) - 1) :=
      Finset.sum_le_sum fun k _ => hBad_card k
    rw [sum_versionB_bound] at h1
    have h2 : e + 3 ≤ 2 ^ (e + 2) := exp_bound_B e
    omega
  refine cerny_of_bounded_excess_extensible A hsync e Bad hsum_card ?_
  intro S hS1 hSlt
  have hbad_mono : ∀ {k₁ k₂ : Fin (e + 1)}, k₁.1 ≤ k₂.1 → S ∈ Bad k₂ → S ∈ Bad k₁ := by
    intro k₁ k₂ hle h2
    have hm := (Finset.mem_filter.mp h2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, hm.1, hm.2.1, fun ⟨w, hl, hg⟩ => hm.2.2 ⟨w, by omega, hg⟩⟩
  by_cases h0 : S ∉ Bad 0
  · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h0
    obtain ⟨w, hl, hg⟩ := h0 hS1 hSlt
    exact ⟨w, by simp at hl; omega, hg⟩
  · push_neg at h0
    by_cases hall : ∀ k : Fin (e + 1), S ∈ Bad k
    · obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
        right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hS1 hSlt)
      have hcnt : ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) = e + 1 := by
        simp [hall]
      rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
      · exact ⟨b :: List.replicate j_star a ++ u, by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hgt⟩
      · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
        exact ⟨b :: List.replicate (j_star + j.1) a ++ u,
          by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hjgt⟩
    · push_neg at hall
      let P : ℕ → Prop := fun m => ∃ hm : m < e + 1, S ∉ Bad ⟨m, hm⟩
      obtain ⟨k₀, hk₀⟩ := hall
      let m := Nat.find (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      have hm_spec := Nat.find_spec (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      obtain ⟨hm_lt, hm_not⟩ := hm_spec
      have hm_pos : 1 ≤ m := by
        by_contra hlt
        have hm0 : m = 0 := by omega
        apply hm_not
        have : (⟨m, hm_lt⟩ : Fin (e + 1)) = 0 := Fin.ext hm0
        rwa [this]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
      obtain ⟨w, hl, hg⟩ := hm_not hS1 hSlt
      have hcnt : m ≤ ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) := by
        have hsub : (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < m)) ⊆
            Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k) := by
          intro k hk
          have hklt : k.1 < m := (Finset.mem_filter.mp hk).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          by_contra hnot
          exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) hklt ⟨k.2, hnot⟩
        have hcard_le : m ≤ (Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k)).card := by
          calc m = (Finset.univ : Finset (Fin m)).card := by simp
            _ ≤ (Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k)).card := by
              refine Finset.card_le_card_of_injOn
                (fun i : Fin m => (⟨i.1, by have := i.2; have := hm_lt; omega⟩ : Fin (e + 1))) ?_ ?_
              · intro i hi
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                by_contra hnot
                exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) i.2 ⟨by have := i.2; have := hm_lt; omega, hnot⟩
              · intro a _ b _ hab
                apply Fin.ext
                exact congrArg (fun z : Fin (e + 1) => z.1) hab
            _ = _ := by rw [Finset.card_filter]
        simpa only [Finset.card_filter] using hcard_le
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

/-- **Arbitrary-Excess Master Theorem (Version A):**
For any excess `e ≥ 1`, if `c₀, ..., c_D > 0` (`D ≥ 1`) annihilates `K₀' A a` with
`D ≤ d₀ + e`, `D + 2 ≤ n`, and `3 * 2^(e + 1) - 2 * e - 3 ≤ n`, then `rt(A) ≤ (n - 1)^2`. -/
theorem master_balanced_version_A_excess [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (D e : ℕ) (hD : 1 ≤ D) (he : 1 ≤ e) (c : Fin (D + 1) → ℚ)
    (hc_pos : ∀ j, 0 < c j) (hc_sum : ∑ j : Fin (D + 1), c j = 1)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    (hexcess : D ≤ Module.finrank ℚ (K₀' A a) + e)
    (hroom : Module.finrank ℚ (K₀' A a) + e + 2 ≤ Fintype.card Q)
    (hn_ge : 3 * 2 ^ (e + 1) - 2 * e - 3 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let n := Fintype.card Q
  let d₀ := Module.finrank ℚ (K₀' A a)
  let J := D - 1
  have hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)} :=
    K₀'_span_of_annihilator A a hbij D hD c (ne_of_gt (hc_pos (Fin.last D))) hann
  have hext_any : ∀ S : Finset Q, 1 ≤ S.card → S.card < n →
      ∃ w : List α, S.card < (A.preimage S w).card := by
    intro S hS1 hSlt
    obtain ⟨w, _, hw⟩ := master_balanced_version_A A hsync a hbij D hD c hc_pos hc_sum hann hS1 hSlt
    exact ⟨w, hw⟩
  obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ :=
    krylovChain_tsat A hbij J hspan hext_any
  have hext_from_det : ∀ (S : Finset Q) (b : α) (j_star : ℕ) (u : List α),
      b ≠ a → j_star ≤ J →
      (A.preimage S u).card = S.card →
      (A.preimage S (b :: List.replicate j_star a ++ u)).card ≠ S.card →
      (S.card < (A.preimage S (b :: List.replicate j_star a ++ u)).card) ∨
      ((Finset.univ \ S).card < (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card ∧
       ∃ j : Fin (D + 1),
         S.card < (A.preimage S (b :: List.replicate j.1 a ++ u)).card) := by
    intro S b j_star u hb hj hu_eq hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      refine ⟨?_, ?_⟩
      · have h1 : (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card +
            (A.preimage S (b :: List.replicate j_star a ++ u)).card = n := by
          have hEq : A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u) =
              Finset.univ \ A.preimage S (b :: List.replicate j_star a ++ u) := by
            ext p; simp [Aut.preimage]
          rw [hEq]; exact card_sdiff_univ_add _
        have h2 := card_sdiff_univ_add S
        omega
      · have hmem : ρ A [b] ∈ K₀' A a := Submodule.subset_span ⟨b, 0, hb, rfl⟩
        have hann_u : ∑ j : Fin (D + 1),
            c j • R A u (R A (List.replicate j.1 a) (ρ A [b])) = 0 := by
          have h0 := congrArg (R A u) (hann _ hmem)
          rw [map_sum, map_zero] at h0; simpa [map_smul] using h0
        have hsum_zero : ∑ j : Fin (D + 1),
            c j * (((A.preimage S (b :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ)) = 0 := by
          have hS0 : ∑ q ∈ S, (∑ j : Fin (D + 1),
              c j • R A u (R A (List.replicate j.1 a) (ρ A [b]))) q = 0 := by
            rw [hann_u]; simp
          rw [← hS0]
          calc ∑ j : Fin (D + 1),
                c j * (((A.preimage S (b :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ))
              = ∑ j : Fin (D + 1), c j * ∑ q ∈ S,
                  R A u (R A (List.replicate j.1 a) (ρ A [b])) q := by
                refine Finset.sum_congr rfl fun j _ => ?_
                congr 1
                rw [ρ_append_replicate_a A hbij]
                have hrep : [b] ++ List.replicate j.1 a = b :: List.replicate j.1 a := rfl
                rw [hrep, ρ_eq_R_ones_sub A (b :: List.replicate j.1 a), map_sub]
                have hRapp : R A u (R A (b :: List.replicate j.1 a) (fun _ => 1)) =
                    R A (b :: List.replicate j.1 a ++ u) (fun _ => 1) := by rw [R_append]; rfl
                rw [hRapp]
                have hdiff : R A (b :: List.replicate j.1 a ++ u) (fun _ => 1) - R A u (fun _ => 1) =
                    ρ A (b :: List.replicate j.1 a ++ u) - ρ A u := by
                  rw [ρ_eq_R_ones_sub, ρ_eq_R_ones_sub]; abel
                rw [hdiff]
                simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_ρ_subset, hu_eq, sub_self,
                  sub_zero]
            _ = ∑ j : Fin (D + 1), ∑ q ∈ S,
                  (c j • R A u (R A (List.replicate j.1 a) (ρ A [b]))) q := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => rfl
            _ = ∑ q ∈ S, ∑ j : Fin (D + 1),
                  (c j • R A u (R A (List.replicate j.1 a) (ρ A [b]))) q := Finset.sum_comm
            _ = ∑ q ∈ S, (∑ j : Fin (D + 1),
                  c j • R A u (R A (List.replicate j.1 a) (ρ A [b]))) q := by
                refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_apply]
        let j0 : Fin (D + 1) := ⟨j_star, by dsimp only [J] at hj; omega⟩
        have hneg0 : c j0 * (((A.preimage S (b :: List.replicate j0.1 a ++ u)).card : ℚ) -
            (S.card : ℚ)) < 0 :=
          mul_neg_of_pos_of_neg (hc_pos j0) (sub_neg.mpr (Nat.cast_lt.mpr hlt))
        obtain ⟨j, hjpos⟩ := exists_pos_of_weighted_sum_zero c
          (fun j => ((A.preimage S (b :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ))
          (fun j => le_of_lt (hc_pos j)) hsum_zero j0 hneg0
        exact ⟨j, Nat.cast_lt.mp (sub_pos.mp hjpos)⟩
    · left; exact hgt
  let Bad : Fin (e + 1) → Finset (Finset Q) := fun k =>
    Finset.univ.filter (fun S =>
      1 ≤ S.card ∧ S.card < n ∧
      ¬ ∃ w : List α, w.length ≤ n + k.1 - 1 ∧ S.card < (A.preimage S w).card)
  have hBad_last : (Bad (Fin.last e)).card ≤ 1 := by
    let m_e := n - 2 - d₀
    by_cases hts : t_sat ≤ m_e
    · have hemp : Bad (Fin.last e) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u,
            by simp; dsimp only [J, m_e, d₀, n] at *; omega, hgt⟩
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
            by simp; dsimp only [m_e, d₀, n] at *; omega, hjgt⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hdim2 : Module.finrank ℚ (perpSubspace (krylovChain A a J m_e)) ≤ 2 := by
        have h1 := finrank_perpSubspace_le (krylovChain A a J m_e)
        have h2 := hgrow m_e (by omega)
        dsimp only [m_e, d₀, n] at h1 h2 hroom ⊢; omega
      have hprop : ∀ S ∈ Bad (Fin.last e), 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
        have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
      have hmem_and_nc : ∀ S ∈ Bad (Fin.last e),
          indQ S ∈ perpSubspace (krylovChain A a J m_e) ∧ Finset.univ \ S ∉ Bad (Fin.last e) := by
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n + e - 1 := by
          simp; dsimp only [J, d₀, n] at *; omega
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
        · exact absurd ⟨b :: List.replicate j_star a ++ u, by simpa using hw0_len, hgt⟩ hm.2.2
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          have ht'_ge : m_e + 1 ≤ t' := by
            by_contra hlt
            exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
              by simp; dsimp only [m_e, d₀, n] at *; omega, hjgt⟩
          have hperp := ht'_prev (by omega)
          refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not, Fin.val_last]
          intro _ _; exact ⟨b :: List.replicate j_star a ++ u, hw0_len, hcgt⟩
      simpa using card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_e))
        (by decide : 1 ≤ 2) hdim2 (ones_mem_perpSubspace_krylovChain A a J m_e)
        (Bad (Fin.last e)) hprop (fun S hS => (hmem_and_nc S hS).1) (fun S hS => (hmem_and_nc S hS).2)
  have hBad_lt : ∀ k : Fin e,
      (Bad k.castSucc).card ≤ (2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1) := by
    intro k
    let m_k := n + k.1 - 2 - (d₀ + e)
    let m_k1 := n + k.1 - 1 - (d₀ + e)
    by_cases hts : t_sat ≤ m_k
    · have hemp : Bad k.castSucc = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u,
            by simp; dsimp only [J, m_k, d₀, n] at *; omega, hgt⟩
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
            by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hts1 : t_sat ≤ m_k1
      · -- Every `S ∈ Bad k` has `compl S ∉ Bad k` because `D + t_sat ≤ n + k - 1`!
        have hdimW : Module.finrank ℚ (perpSubspace (krylovChain A a J m_k)) ≤ 2 + e - k.1 := by
          have h1 := finrank_perpSubspace_le (krylovChain A a J m_k)
          have h2 := hgrow m_k (by omega)
          dsimp only [m_k, d₀, n] at h1 h2 hroom ⊢; omega
        have hprop : ∀ S ∈ Bad k.castSucc, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
          have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
        have hmem_nc : ∀ S ∈ Bad k.castSucc,
            indQ S ∈ perpSubspace (krylovChain A a J m_k) ∧ Finset.univ \ S ∉ Bad k.castSucc := by
          intro S hS; have hm := (Finset.mem_filter.mp hS).2
          obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
            right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
          have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n + k.1 - 1 := by
            simp; dsimp only [J, m_k1, d₀, n] at *; omega
          rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
          · exact absurd ⟨b :: List.replicate j_star a ++ u, by simpa using hw0_len, hgt⟩ hm.2.2
          · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
            have ht'_ge : m_k + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
                by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
            have hperp := ht'_prev (by omega)
            refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not, Fin.val_castSucc]
            intro _ _; exact ⟨b :: List.replicate j_star a ++ u, hw0_len, hcgt⟩
        have h1 := card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_k))
          (by omega : 1 ≤ 2 + e - k.1) hdimW
          (ones_mem_perpSubspace_krylovChain A a J m_k) (Bad k.castSucc) hprop
          (fun S hS => (hmem_nc S hS).1) (fun S hS => (hmem_nc S hS).2)
        have hsub : 2 + e - k.1 - 1 = 1 + e - k.1 := by omega
        rw [hsub] at h1; exact le_trans h1 (Nat.le_add_right _ _)
      · have hdimW : Module.finrank ℚ (perpSubspace (krylovChain A a J m_k)) ≤ 2 + e - k.1 := by
          have h1 := finrank_perpSubspace_le (krylovChain A a J m_k)
          have h2 := hgrow m_k (by omega)
          dsimp only [m_k, d₀, n] at h1 h2 hroom ⊢; omega
        have hdimW' : Module.finrank ℚ (perpSubspace (krylovChain A a J m_k1)) ≤ 2 + e - k.1 - 1 := by
          have h1 := finrank_perpSubspace_le (krylovChain A a J m_k1)
          have h2 := hgrow m_k1 (by omega)
          dsimp only [m_k1, d₀, n] at h1 h2 hroom ⊢; omega
        have hprop : ∀ S ∈ Bad k.castSucc, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
          have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
        have hinfo : ∀ S ∈ Bad k.castSucc,
            indQ S ∈ perpSubspace (krylovChain A a J m_k) ∧
            (Finset.univ \ S ∈ Bad k.castSucc → indQ S ∈ perpSubspace (krylovChain A a J m_k1)) := by
          intro S hS; have hm := (Finset.mem_filter.mp hS).2
          obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
            right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
          rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
          · have ht'_ge : m_k1 + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate j_star a ++ u,
                by simp; dsimp only [J, m_k1, d₀, n] at *; omega, hgt⟩
            have hperp := ht'_prev (by omega)
            exact ⟨fun x hx => hperp x (krylovChain_mono A a J (by dsimp only [m_k, m_k1] at *; omega) hx),
              fun _ x hx => hperp x (krylovChain_mono A a J (by omega) hx)⟩
          · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
            have ht'_ge : m_k + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
                by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
            refine ⟨fun x hx => ht'_prev (by omega) x (krylovChain_mono A a J (by omega) hx),
              fun hSc => ?_⟩
            have hmc := (Finset.mem_filter.mp hSc).2
            have ht'_ge1 : m_k1 + 1 ≤ t' := by
              by_contra hlt
              exact hmc.2.2 ⟨b :: List.replicate j_star a ++ u,
                by simp; dsimp only [J, m_k1, d₀, n] at *; omega, hcgt⟩
            exact fun x hx => ht'_prev (by omega) x (krylovChain_mono A a J (by omega) hx)
        have hres := card_01_pairs_bound (perpSubspace (krylovChain A a J m_k))
          (perpSubspace (krylovChain A a J m_k1)) (by omega : 2 ≤ 2 + e - k.1)
          hdimW hdimW' (ones_mem_perpSubspace_krylovChain A a J m_k)
          (ones_mem_perpSubspace_krylovChain A a J m_k1) (Bad k.castSucc) hprop
          (fun S hS => (hinfo S hS).1) (fun S hS => (hinfo S hS).2)
        have hs1 : 2 + e - k.1 - 1 = 1 + e - k.1 := by omega
        have hs2 : 2 + e - k.1 - 2 = e - k.1 := by omega
        rwa [hs1, hs2] at hres
  have hsum_card : ∑ k : Fin (e + 1), (Bad k).card + 2 ≤ Fintype.card Q := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ k : Fin e, (Bad k.castSucc).card ≤
        ∑ k : Fin e, ((2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1)) :=
      Finset.sum_le_sum fun k _ => hBad_lt k
    have h2 := sum_versionA_bound e
    have hge : 2 * e + 5 ≤ 3 * 2 ^ (e + 1) := exp_bound_A e
    omega
  refine cerny_of_bounded_excess_extensible A hsync e Bad hsum_card ?_
  intro S hS1 hSlt
  by_cases h0 : S ∉ Bad 0
  · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h0
    obtain ⟨w, hl, hg⟩ := h0 hS1 hSlt
    exact ⟨w, by simp at hl; omega, hg⟩
  · push_neg at h0
    by_cases hall : ∀ k : Fin (e + 1), S ∈ Bad k
    · obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
        right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hS1 hSlt)
      have hcnt : ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) = e + 1 := by simp [hall]
      rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
      · exact ⟨b :: List.replicate j_star a ++ u,
          by rw [hcnt]; simp; dsimp only [J, d₀, n] at *; omega, hgt⟩
      · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
        exact ⟨b :: List.replicate j.1 a ++ u,
          by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hjgt⟩
    · push_neg at hall
      let P : ℕ → Prop := fun m => ∃ hm : m < e + 1, S ∉ Bad ⟨m, hm⟩
      obtain ⟨k₀, hk₀⟩ := hall
      let m := Nat.find (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      obtain ⟨hm_lt, hm_not⟩ := Nat.find_spec (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      have hm_pos : 1 ≤ m := by
        by_contra hlt
        have hm0 : m = 0 := by omega
        apply hm_not
        have : (⟨m, hm_lt⟩ : Fin (e + 1)) = 0 := Fin.ext hm0
        rwa [this]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
      obtain ⟨w, hl, hg⟩ := hm_not hS1 hSlt
      have hcnt : m ≤ ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) := by
        have hsub : (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < m)) ⊆
            Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k) := by
          intro k hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          by_contra hnot
          exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) (Finset.mem_filter.mp hk).2 ⟨k.2, hnot⟩
        have hcard_le : m ≤ (Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k)).card := by
          calc m = (Finset.univ : Finset (Fin m)).card := by simp
            _ ≤ (Finset.univ.filter (fun k : Fin (e + 1) => S ∈ Bad k)).card := by
              refine Finset.card_le_card_of_injOn
                (fun i : Fin m => (⟨i.1, by have := i.2; have := hm_lt; omega⟩ : Fin (e + 1))) ?_ ?_
              · intro i hi
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                by_contra hnot
                exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) i.2 ⟨by have := i.2; have := hm_lt; omega, hnot⟩
              · intro a _ b _ hab
                apply Fin.ext
                exact congrArg (fun z : Fin (e + 1) => z.1) hab
            _ = _ := by rw [Finset.card_filter]
        simpa only [Finset.card_filter] using hcard_le
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

end ArbitraryExcess

private lemma two_mul_le_three_pow (k : ℕ) : 2 * (k + 4) ≤ 3 * 2 ^ (k + 4 - 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrewrite : k + 1 + 4 - 2 = (k + 4 - 2) + 1 := by omega
    rw [hrewrite, pow_succ]
    have hp : 1 ≤ 2 ^ (k + 4 - 2) := Nat.one_le_two_pow
    nlinarith

/-! ### 4. Asymptotic Černý Theorem for EVERY Composite Balanced Permutation Order `m` -/

section AnyOrderAsymptotic

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma rat_pow_eq_one_imp (c : ℚ) {m : ℕ} (hm : 1 ≤ m) (h : c ^ m = 1) :
    c = 1 ∨ c = -1 := by
  have habs : |c| ^ m = 1 := by rw [← abs_pow, h, abs_one]
  have h1 : |c| = 1 := by
    rcases lt_trichotomy |c| 1 with hlt | heq | hgt
    · have : |c| ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (abs_nonneg c) (by omega)
      rw [one_pow, habs] at this; exact absurd this (lt_irrefl 1)
    · exact heq
    · have : 1 ^ m < |c| ^ m := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow, habs] at this; exact absurd this (lt_irrefl 1)
  exact eq_or_eq_neg_of_abs_eq h1

private lemma versionA_thresh_mono {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    3 * 2 ^ (e₁ + 1) - 2 * e₁ - 3 ≤ 3 * 2 ^ (e₂ + 1) - 2 * e₂ - 3 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hp : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

/-- **Asymptotic Černý Bound for EVERY Composite Balanced Permutation Order `m ≥ 2`:**
For any integer `m ≥ 2` and any synchronizing automaton `A` on `n` states that is
cycle-balanced for a permutation `a` of order `m` (`∀ q, eval q (replicate m a) = q`),
if `m + 1 ≤ n` and `3 * 2^(m - 2) - 2 * m + 3 ≤ n`, then `rt(A) ≤ (n - 1)^2`. -/
theorem any_order_balanced_cerny_large_n [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (m : ℕ) (hm : 2 ≤ m)
    (hord : ∀ q : Q, A.eval q (List.replicate m a) = q)
    (hbal : IsCycleBalanced A a)
    (hn_room : m + 1 ≤ Fintype.card Q)
    (hn_thresh : 3 * 2 ^ (m - 2) - 2 * m + 3 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let d₀ := Module.finrank ℚ (K₀' A a)
  have hd₀_pos : 1 ≤ d₀ := one_le_finrank_K₀'_of_isSync A hsync a hbij (by omega)
  by_cases hd1 : d₀ = 1
  · -- `dim K₀' = 1` forces `R A [a] x = -x` on `K₀'` (eigenvalue `+1` contradicts orbit-sum `= 0`)
    apply antisymmetric_balanced_cerny A hsync a hbij
    have hK_ne : K₀' A a ≠ ⊥ := K₀'_ne_bot_of_isSync A hsync a hbij (by omega)
    have hex : ∃ v ∈ K₀' A a, v ≠ 0 := by
      by_contra hall; push_neg at hall; exact hK_ne (eq_bot_iff.mpr hall)
    obtain ⟨v, hvK, hv0⟩ := hex
    have hspan_v : Submodule.span ℚ {v} = K₀' A a := by
      apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))
      rw [finrank_span_singleton hv0]; exact hd1.symm
    have hRv_mem : R A [a] v ∈ Submodule.span ℚ {v} := by
      rw [hspan_v]; exact K₀'_R_a_inv A hbij hvK
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hRv_mem
    have hpow : ∀ k : ℕ, R A (List.replicate k a) v = c ^ k • v := by
      intro k
      induction k with
      | zero => simp [R_nil]
      | succ k ih =>
        rw [List.replicate_succ, R_cons]
        change R A (List.replicate k a) (R A [a] v) = c ^ (k + 1) • v
        rw [← hc, map_smul, ih, smul_smul, pow_succ']
    have hRm : R A (List.replicate m a) v = v := by
      ext q
      change (∑ p : Q, if A.eval p (List.replicate m a) = q then v p else 0) = v q
      simp only [hord]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hcm : c ^ m = 1 := by
      have h1 : (c ^ m - 1) • v = 0 := by
        rw [sub_smul, one_smul, ← hpow m, hRm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv0)
    have hc_neg : c = -1 := by
      rcases rat_pow_eq_one_imp c (by omega) hcm with rfl | rfl
      · exfalso
        have h0 := sum_orbit_annihilates_K₀' A a m (by omega) hord hbal v hvK
        have h1 : ∑ j : Fin m, ((1 : ℚ) / (m : ℚ)) • R A (List.replicate j.1 a) v = v := by
          have hterm : ∀ j : Fin m, ((1 : ℚ) / (m : ℚ)) • R A (List.replicate j.1 a) v =
              ((1 : ℚ) / (m : ℚ)) • v := fun j => by rw [hpow j.1, one_pow, one_smul]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcoef : (m : ℚ) * ((1 : ℚ) / (m : ℚ)) = 1 := by
            field_simp [hm0]
          ext q
          change (m : ℚ) * (((1 : ℚ) / (m : ℚ)) * v q) = v q
          rw [← mul_assoc, hcoef, one_mul]
        exact hv0 (h1.symm.trans h0)
      · rfl
    intro b hba
    have hb_mem : ρ A [b] ∈ Submodule.span ℚ {v} := by
      rw [hspan_v]; exact Submodule.subset_span ⟨b, 0, hba, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb_mem
    rw [← hr, map_smul, ← hc, hc_neg, neg_one_smul, smul_neg]
  · -- `d₀ ≥ 2`: use uniform orbit annihilator `c = 1 / m` of degree `D = m - 1`
    let c : Fin ((m - 1) + 1) → ℚ := fun _ => (1 : ℚ) / (m : ℚ)
    have hc_pos : ∀ j, 0 < c j := fun _ => div_pos one_pos (Nat.cast_pos.mpr (by omega))
    have hc_sum : ∑ j : Fin ((m - 1) + 1), c j = 1 := by
      simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (m - 1) + 1 = m by omega]
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hann : ∀ x ∈ K₀' A a,
        ∑ j : Fin ((m - 1) + 1), c j • R A (List.replicate j.1 a) x = 0 := by
      intro x hx
      have h0 := sum_orbit_annihilates_K₀' A a m (by omega) hord hbal x hx
      exact (Fintype.sum_equiv (finCongr (by omega : (m - 1) + 1 = m)) _ _ fun _ => rfl).trans h0
    by_cases hbig : m - 1 ≤ d₀
    · apply BalancedPermutations.cerny_of_n_extensible A hsync
      intro S hS1 hSlt
      obtain ⟨w, hl, hg⟩ :=
        master_balanced_version_A A hsync a hbij (m - 1) (by omega) c hc_pos hc_sum hann hS1 hSlt
      exact ⟨w, by dsimp only [d₀] at hbig; omega, hg⟩
    · let e := m - 1 - d₀
      have he1 : 1 ≤ e := by dsimp only [e]; omega
      have he_le : e ≤ m - 3 := by dsimp only [e]; omega
      have hmono := versionA_thresh_mono he_le
      have hrew : 3 * 2 ^ (m - 3 + 1) - 2 * (m - 3) - 3 = 3 * 2 ^ (m - 2) - 2 * m + 3 := by
        have hm4 : 4 ≤ m := by omega
        have h1 : m - 3 + 1 = m - 2 := by omega
        have hge : 2 * m ≤ 3 * 2 ^ (m - 2) := by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
          exact two_mul_le_three_pow k
        rw [h1]; omega
      exact master_balanced_version_A_excess A hsync a hbij (m - 1) e (by omega) he1 c hc_pos hc_sum
        hann (by dsimp only [e, d₀]; omega) (by dsimp only [e, d₀]; omega) (by omega)

end AnyOrderAsymptotic

end Cerny.UniversalBalanced
