import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Cerny.Defs
import Cerny.BalancedPermutations
import Cerny.AmortizedBalanced
import Cerny.UniversalBalanced
import Cerny.BalancedFamilies
import Cerny.PreimageBlocking
import Cerny.PreimageOrbitGrowth
import Cerny.OrderSixCore
import Cerny.OrderSixN8Parts

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

/-!
# Complete Unconditional Order-6 Balanced Černý Theorem (All `n`)

This module closes the final remaining case `n = 8` (`order_six_n8_complete`) by
classifying the 4-atom Boolean algebra `W₄ = perpSubspace M₀ ⊆ V₆^perp` into the four
exhaustive partition types handled in `Cerny.OrderSixN8Parts`, and assembles:

  `order_six_balanced_cerny_all_n`:
    For EVERY finite nonempty state space `Q` (all `n ≥ 1`) and EVERY alphabet `α`,
    every synchronizing automaton cycle-balanced for a permutation `a` of order `6`
    admits a synchronizing word of length `≤ (|Q| - 1)^2`.
-/

namespace Cerny.OrderSixAllN

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies
open Cerny.PreimageBlocking Cerny.PreimageOrbitGrowth
open Cerny.OrderSixCore Cerny.OrderSixN8Parts

section LengthSpanHelpers

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma card_sdiff_univ_add (S : Finset Q) :
    (Finset.univ \ S).card + S.card = Fintype.card Q := by
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em' (q ∈ S)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

private lemma lengthSpan_mono (A : Aut Q α) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    lengthSpan A l₁ ≤ lengthSpan A l₂ := by
  rw [lengthSpan, lengthSpan, Submodule.span_le]
  rintro x ⟨w, hw, hx⟩
  exact Submodule.subset_span ⟨w, le_trans hw h, hx⟩

private lemma lengthSpan_le_K0 (A : Aut Q α) (l : ℕ) : lengthSpan A l ≤ K₀ Q := by
  rw [lengthSpan, Submodule.span_le]
  rintro _ ⟨w, _, rfl⟩; exact ρ_mem_K0 A w

private lemma ρ_mem_lengthSpan_of_stable (A : Aut Q α) {l : ℕ} (hl : 1 ≤ l)
    (hstab : lengthSpan A l = lengthSpan A (l + 1)) (w : List α) :
    ρ A w ∈ lengthSpan A l := by
  have hstep : ∀ (σ : α) (x : Q → ℚ), x ∈ lengthSpan A l → R A [σ] x ∈ lengthSpan A l := by
    intro σ x hx
    have hρσ : ρ A [σ] ∈ lengthSpan A l := Submodule.subset_span ⟨[σ], by simp; omega, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨u, hu, rfl⟩
      rw [ρ_append_single]
      refine Submodule.sub_mem _ ?_ hρσ
      rw [hstab]; exact Submodule.subset_span ⟨u ++ [σ], by simp; omega, rfl⟩
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : ρ A ([] : List α) = 0 := by ext q; simp [ρ, Aut.preimage_nil]
    rw [h0]; exact Submodule.zero_mem _
  | append_singleton u σ ih =>
    have hρσ : ρ A [σ] ∈ lengthSpan A l := Submodule.subset_span ⟨[σ], by simp; omega, rfl⟩
    have hEq : ρ A (u ++ [σ]) = R A [σ] (ρ A u) + ρ A [σ] := by rw [ρ_append_single]; abel
    rw [hEq]; exact Submodule.add_mem _ (hstep σ _ ih) hρσ

/-- For a synchronizing automaton with a bijective letter `a` (`n ≥ 2`), either `lengthSpan A k`
contains ALL `ρ A w` (hence equals `K₀ Q` if `dim = n - 1`, or is closed under all words),
or `k ≤ Module.finrank ℚ (lengthSpan A k)`. -/
private lemma finrank_lengthSpan_ge_or_all [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) (hn2 : 2 ≤ Fintype.card Q) (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Module.finrank ℚ (lengthSpan A k) ∨ (∀ w : List α, ρ A w ∈ lengthSpan A k) := by
  by_cases hstab : ∃ l, 1 ≤ l ∧ l < k ∧ lengthSpan A l = lengthSpan A (l + 1)
  · right
    obtain ⟨l, hl1, hlk, heq⟩ := hstab
    intro w; exact lengthSpan_mono A (le_of_lt hlk) (ρ_mem_lengthSpan_of_stable A hl1 heq w)
  · left; push_neg at hstab
    have h1 : 1 ≤ Module.finrank ℚ (lengthSpan A 1) := by
      obtain ⟨b, _, hρ⟩ := exists_defect_letter_of_isSync A hsync a hbij hn2
      have hne : lengthSpan A 1 ≠ ⊥ := fun hbot =>
        hρ (by have hm : ρ A [b] ∈ lengthSpan A 1 := Submodule.subset_span ⟨[b], le_rfl, rfl⟩
               rwa [hbot, Submodule.mem_bot] at hm)
      have := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
      rw [finrank_bot] at this; omega
    have hrec : ∀ m, 1 ≤ m → m ≤ k → m ≤ Module.finrank ℚ (lengthSpan A m) := by
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; exact h1
        · have hih := ih (by omega) (by omega)
          have hlt : lengthSpan A m < lengthSpan A (m + 1) :=
            lt_of_le_of_ne (lengthSpan_mono A (Nat.le_succ m)) (hstab m (by omega) (by omega))
          have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    exact hrec k hk le_rfl

private lemma not_all_ρ_in_of_nonempty_Bad0 [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (U : Submodule ℚ (Q → ℚ)) {S : Finset Q} (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (hSU : indQ S ∈ perpSubspace U) : ¬ (∀ w : List α, ρ A w ∈ U) := by
  intro hall
  obtain ⟨w₀, hw₀⟩ := hsync
  rw [Aut.isSyncWord_iff_exists_eval_eq] at hw₀
  obtain ⟨c₀, hc₀⟩ := hw₀
  have hdot := hSU (ρ A w₀) (hall w₀)
  have hrew : ∑ q : Q, ρ A w₀ q * indQ S q = ∑ q ∈ S, ρ A w₀ q := by
    calc ∑ q : Q, ρ A w₀ q * indQ S q
        = ∑ q : Q, if q ∈ S then ρ A w₀ q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), ρ A w₀ q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ S, ρ A w₀ q := by congr 1; ext q; simp
  rw [hrew, sum_ρ_subset] at hdot
  have hcard : (A.preimage S w₀).card = S.card := Nat.cast_injective (sub_eq_zero.mp hdot)
  by_cases hc : c₀ ∈ S
  · have : A.preimage S w₀ = Finset.univ := by ext q; simp [hc₀ q, hc]
    rw [this, Finset.card_univ] at hcard; omega
  · have : A.preimage S w₀ = ∅ := by ext q; simp [hc₀ q, hc]
    rw [this, Finset.card_empty] at hcard; omega

private lemma ones_mem_perpSubspace_lengthSpan (A : Aut Q α) (l : ℕ) :
    (fun _ : Q => (1 : ℚ)) ∈ perpSubspace (lengthSpan A l) := by
  intro x hx
  simp only [mul_one]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨w, _, rfl⟩
    have := sum_ρ_subset A w Finset.univ
    rw [Aut.preimage_univ, sub_self] at this
    exact this
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [Pi.add_apply, Finset.sum_add_distrib, ih1, ih2, add_zero]
  | smul r y _ ih => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ih, mul_zero]

end LengthSpanHelpers

/-! ### Complete Proof of Order 6 at `n = 8` -/

section OrderSixN8

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Complete Unconditional Order-6 Theorem for `n = 8`:** -/
theorem order_six_n8_complete [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hn8 : Fintype.card Q = 8) :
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
      · -- Setup: `V₃ = ⊥`, `V₆ ≠ ⊥`, `2 ≤ d₀ ≤ 3`, `n = 8`.
        have hV3_eq : V₃ A a = Vp A a 3 := by
          ext x
          have h3 : polyPhip 3 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
            simp only [polyPhip, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              pow_zero, pow_one]; ring
          change (x ∈ K₀' A a ∧ R A (List.replicate 2 a) x + R A [a] x + x = 0) ↔
            (x ∈ K₀' A a ∧ Polynomial.aeval (R A [a]) (polyPhip 3) x = 0)
          rw [h3, map_add, map_add, map_pow, map_one, Polynomial.aeval_X,
            LinearMap.add_apply, LinearMap.add_apply, R_replicate_eq_pow]; rfl
        have hV6_eq : V₆ A a = V2p A a 3 := by
          ext x
          have h3 : polyPhi2p 3 = Polynomial.X ^ 2 - Polynomial.X + 1 := by
            simp only [polyPhi2p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              pow_zero, pow_one]; norm_num; ring
          change (x ∈ K₀' A a ∧ R A (List.replicate 2 a) x - R A [a] x + x = 0) ↔
            (x ∈ K₀' A a ∧ Polynomial.aeval (R A [a]) (polyPhi2p 3) x = 0)
          rw [h3, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
            LinearMap.add_apply, LinearMap.sub_apply, R_replicate_eq_pow]; rfl
        obtain ⟨hsup, _, hinf⟩ := order_two_prime_decomp A a 3 Nat.prime_three (by decide) hord hbal
        rw [← hV3_eq, ← hV6_eq, hV3, bot_sup_eq] at hsup hinf
        have hR_a_rep : ∀ (k : ℕ) (x : Q → ℚ),
            R A [a] (R A (List.replicate k a) x) = R A (List.replicate (k + 1) a) x := fun k x => by
          rw [← LinearMap.comp_apply, ← R_append, ← List.replicate_succ']
        have hR_a_a : ∀ x : Q → ℚ, R A [a] (R A [a] x) = R A (List.replicate 2 a) x :=
          fun x => hR_a_rep 1 x
        have hcube : ∀ x ∈ K₀' A a, R A (List.replicate 3 a) x + x = 0 := by
          intro x hx
          rcases Submodule.mem_sup.mp (hsup.symm ▸ hx) with ⟨v₂, hv₂, v₆, hv₆, rfl⟩
          have h2_0 : R A [a] v₂ + v₂ = 0 := hv₂.2
          have h2_1 : R A (List.replicate 2 a) v₂ + R A [a] v₂ = 0 := by
            have h := congrArg (R A [a]) h2_0; rw [map_add, map_zero, hR_a_a v₂] at h; exact h
          have h2_2 : R A (List.replicate 3 a) v₂ + R A (List.replicate 2 a) v₂ = 0 := by
            have h := congrArg (R A [a]) h2_1
            rw [map_add, map_zero, hR_a_rep 2 v₂, hR_a_a v₂] at h; exact h
          have h2_3 : R A (List.replicate 3 a) v₂ + v₂ = 0 := by
            ext q; have e0 := congrFun h2_0 q; have e1 := congrFun h2_1 q; have e2 := congrFun h2_2 q
            simp only [Pi.add_apply, Pi.zero_apply] at e0 e1 e2 ⊢; linarith
          have h6_0 : R A (List.replicate 2 a) v₆ - R A [a] v₆ + v₆ = 0 := hv₆.2
          have h6_1 : R A (List.replicate 3 a) v₆ - R A (List.replicate 2 a) v₆ + R A [a] v₆ = 0 := by
            have h := congrArg (R A [a]) h6_0
            rw [map_add, map_sub, map_zero, hR_a_rep 2 v₆, hR_a_a v₆] at h; exact h
          have h6_3 : R A (List.replicate 3 a) v₆ + v₆ = 0 := by
            ext q; have e0 := congrFun h6_0 q; have e1 := congrFun h6_1 q
            simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e0 e1 ⊢; linarith
          rw [map_add]
          calc R A (List.replicate 3 a) v₂ + R A (List.replicate 3 a) v₆ + (v₂ + v₆)
              = (R A (List.replicate 3 a) v₂ + v₂) + (R A (List.replicate 3 a) v₆ + v₆) := by abel
            _ = 0 := by rw [h2_3, h6_3, add_zero]
        -- Extract 6-cycle `cyc : Fin 6 → Q` and residual pair `{q₆, q₇}`!
        have hV2p3 : V2p A a 3 ≠ ⊥ := by rwa [← hV6_eq]
        obtain ⟨c₀_st, hc_inj⟩ :=
          exists_two_prime_cycle_of_V2p_ne_bot A a 3 Nat.prime_three (by decide) hbij hord hV2p3
        let cyc : Fin 6 → Q := fun i => A.eval c₀_st (List.replicate i.1 a)
        have hcyc_eq : ∀ i j : Fin 6, cyc i = cyc j ↔ i = j :=
          fun i j => ⟨fun h => hc_inj h, fun h => congrArg cyc h⟩
        let Cset : Finset Q := Finset.univ.image cyc
        have hcyc_mem : ∀ i : Fin 6, cyc i ∈ Cset := fun i =>
          Finset.mem_image_of_mem cyc (Finset.mem_univ i)
        have hC_card : Cset.card = 6 := by
          rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
        have hcompl2 : (Finset.univ \ Cset).card = 2 := by
          have := card_sdiff_univ_add Cset; omega
        obtain ⟨q₆, q₇, hq_ne, hq67_eq⟩ := Finset.card_eq_two.mp hcompl2
        have hq6_notC : q₆ ∉ Cset := (Finset.mem_sdiff.mp (hq67_eq.symm ▸ Finset.mem_insert_self q₆ {q₇})).2
        have hq7_notC : q₇ ∉ Cset :=
          (Finset.mem_sdiff.mp (hq67_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₇))).2
        have hcov8 : ∀ q : Q, q = q₆ ∨ q = q₇ ∨ ∃ i : Fin 6, q = cyc i := by
          intro q
          by_cases hqC : q ∈ Cset
          · rcases Finset.mem_image.mp hqC with ⟨i, _, rfl⟩; exact Or.inr (Or.inr ⟨i, rfl⟩)
          · have hm : q ∈ ({q₆, q₇} : Finset Q) := hq67_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqC⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        have hcyc_step : ∀ i : Fin 6, A.step (cyc i) a = cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by
          intro i
          have h1 : A.step (cyc i) a = A.eval c₀_st (List.replicate (i.1 + 1) a) := by
            dsimp only [cyc]; rw [List.replicate_succ', Aut.eval_append]; rfl
          rw [h1]; dsimp only [cyc]
          by_cases hi : i.1 + 1 = 6
          · rw [hi, Nat.mod_self, hord c₀_st]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
        have ha_q67 : (A.step q₆ a = q₆ ∧ A.step q₇ a = q₇) ∨ (A.step q₆ a = q₇ ∧ A.step q₇ a = q₆) := by
          have hnotC : ∀ q ∈ ({q₆, q₇} : Finset Q), A.step q a ∈ ({q₆, q₇} : Finset Q) := by
            intro q hq
            have hqnC : q ∉ Cset := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> assumption
            rcases hcov8 (A.step q a) with h | h | ⟨i, hi⟩
            · simp [h]
            · simp [h]
            · exfalso
              let j : Fin 6 := ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
              have hj : A.step (cyc j) a = cyc i := by
                rw [hcyc_step j]; congr 1; apply Fin.ext; dsimp only [j]; omega
              exact hqnC (hbij.1 (hi.trans hj.symm) ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ j))
          have h6 := hnotC q₆ (by simp); have h7 := hnotC q₇ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h6 h7
          rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7
          · exact absurd (hbij.1 (h6.trans h7.symm)) hq_ne
          · exact Or.inl ⟨h6, h7⟩
          · exact Or.inr ⟨h6, h7⟩
          · exact absurd (hbij.1 (h6.trans h7.symm)) hq_ne
        have ha_q67_pre : A.preimage {q₆, q₇} [a] = {q₆, q₇} := by
          ext q; simp only [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_insert, Finset.mem_singleton]
          rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
          · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
          · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;> simp [h7]
          · rw [hcyc_step]
            have hne1 : cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ ≠ q₆ := fun h =>
              hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
            have hne2 : cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ ≠ q₇ := fun h =>
              hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
            have hne3 : cyc i ≠ q₆ := fun h => hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
            have hne4 : cyc i ≠ q₇ := fun h => hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
            simp [hne1, hne2, hne3, hne4]
        -- Dimension of `V₆ A a` and `K₀' A a`, span bound `J = d₀ - 1`, `Bad`, `M₀`:
        have hfr6 : 2 ≤ Module.finrank ℚ (V₆ A a) := by
          have hTW : ∀ x ∈ V₆ A a, R A [a] x ∈ V₆ A a := by
            rw [hV6_eq]; exact K₀'_inf_ker_aeval_inv A hbij (polyPhi2p 3)
          have hann6 : ∀ x ∈ V₆ A a, Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) x = 0 := by
            intro x hx
            rw [Polynomial.cyclotomic_six, map_add, map_sub, map_pow, map_one,
              Polynomial.aeval_X, LinearMap.add_apply, LinearMap.sub_apply, R_replicate_eq_pow]
            exact hx.2
          have h := natDegree_le_finrank_irred_ker (R A [a]) (V₆ A a) hTW
            (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 6))
            (by rw [Polynomial.natDegree_cyclotomic]; decide) hV6 hann6
          have hdeg6 : (Polynomial.cyclotomic 6 ℚ).natDegree = 2 := by
            rw [Polynomial.natDegree_cyclotomic]; decide
          rwa [hdeg6] at h
        have hd2 : 2 ≤ Module.finrank ℚ (K₀' A a) :=
          le_trans hfr6 (Submodule.finrank_mono inf_le_left)
        let d₀ := Module.finrank ℚ (K₀' A a)
        let J := d₀ - 1
        let c : Fin 4 → ℚ := fun j => if j.1 = 0 ∨ j.1 = 3 then (1 : ℚ) / 2 else 0
        have hc_nonneg : ∀ j : Fin 4, 0 ≤ c j := by intro j; fin_cases j <;> norm_num [c]
        have hc0_pos : 0 < c 0 := by norm_num [c]
        have hc_sum : ∑ j : Fin 4, c j = 1 := by rw [Fin.sum_univ_four]; norm_num [c]
        have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 4, c j • R A (List.replicate j.1 a) x = 0 := by
          intro x hx; rw [Fin.sum_univ_four]
          simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            List.replicate_zero, R_nil, LinearMap.id_apply]; norm_num
          have hc : x + R A (List.replicate 3 a) x = 0 := by rw [add_comm]; exact hcube x hx
          rw [← smul_add]; change (1 / 2 : ℚ) • (x + R A (List.replicate 3 a) x) = 0; rw [hc, smul_zero]
        have hspan : K₀' A a ≤ Submodule.span ℚ
            {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)} := by
          by_cases hV2_bot : V₂ A a = ⊥
          · have hKeq : K₀' A a = V₆ A a := by rw [← hsup, hV2_bot, bot_sup_eq]
            let p6 : Fin 3 → ℚ := fun j => if j.1 = 1 then -1 else 1
            have hp6_top : p6 (Fin.last 2) ≠ 0 := by norm_num [p6]
            have hann_p6 : ∀ x ∈ K₀' A a, ∑ j : Fin 3, p6 j • R A (List.replicate j.1 a) x = 0 := by
              intro x hx; have hx6 : x ∈ V₆ A a := hKeq ▸ hx
              have h6 : R A (List.replicate 2 a) x - R A [a] x + x = 0 := hx6.2
              have hp0 : p6 0 = 1 := rfl; have hp1 : p6 1 = -1 := rfl; have hp2 : p6 2 = 1 := rfl
              rw [Fin.sum_univ_three, hp0, hp1, hp2]
              change (1 : ℚ) • R A [] x + (-1 : ℚ) • R A [a] x +
                (1 : ℚ) • R A (List.replicate 2 a) x = 0
              rw [R_nil, LinearMap.id_apply, one_smul, neg_one_smul]
              have hrew : x + -(R A [a] x) + R A (List.replicate 2 a) x =
                  R A (List.replicate 2 a) x - R A [a] x + x := by abel
              rw [one_smul, hrew, h6]
            have h1 := K₀'_span_of_annihilator A a hbij 2 (by decide) p6 hp6_top hann_p6
            refine h1.trans (Submodule.span_mono ?_)
            rintro _ ⟨b, j, hb, hj, rfl⟩; exact ⟨b, j, hb, by dsimp only [J, d₀]; omega, rfl⟩
          · have hV2_pos : 1 ≤ Module.finrank ℚ (V₂ A a) := by
              have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hV2_bot)
              rw [finrank_bot] at hlt; omega
            have hd3 : 3 ≤ d₀ := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq (V₂ A a) (V₆ A a)
              rw [hsup, hinf, finrank_bot, add_zero] at h; dsimp only [d₀]; omega
            have h2 := K₀'_span_of_annihilator A a hbij 3 (by decide) c (by norm_num [c]) hann_c
            refine h2.trans (Submodule.span_mono ?_)
            rintro _ ⟨b, j, hb, hj, rfl⟩; exact ⟨b, j, hb, by dsimp only [J, d₀]; omega, rfl⟩
        have hext_any : ∀ S : Finset Q, 1 ≤ S.card → S.card < 8 →
            ∃ w : List α, S.card < (A.preimage S w).card := fun S hS1 hSlt => by
          obtain ⟨w, _, hw⟩ := master_balanced_version_B_span A hsync a hbij J 3 hspan c
            hc_nonneg hc0_pos hc_sum hann_c hS1 (by omega)
          exact ⟨w, hw⟩
        obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ :=
          krylovChain_tsat A hbij J hspan (fun S hS1 hSlt => hext_any S hS1 (by omega))
        have hext_from_det : ∀ (S : Finset Q) (b : α) (j_star : ℕ) (u : List α),
            b ≠ a → j_star ≤ J →
            (A.preimage S u).card = S.card →
            (A.preimage S (b :: List.replicate j_star a ++ u)).card ≠ S.card →
            (S.card < (A.preimage S (b :: List.replicate j_star a ++ u)).card) ∨
            ((Finset.univ \ S).card < (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card ∧
             S.card < (A.preimage S (b :: List.replicate (j_star + 3) a ++ u)).card) := by
          intro S b j_star u hb hj hu_eq hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; refine ⟨?_, ?_⟩
            · have h1 : (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card +
                  (A.preimage S (b :: List.replicate j_star a ++ u)).card = 8 := by
                have hEq : A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u) =
                    Finset.univ \ A.preimage S (b :: List.replicate j_star a ++ u) := by
                  ext p; simp [Aut.preimage]
                rw [hEq, ← hn8]; exact card_sdiff_univ_add _
              have h2 := card_sdiff_univ_add S; omega
            · have hmem : ρ A (b :: List.replicate j_star a) ∈ K₀' A a :=
                Submodule.subset_span ⟨b, j_star, hb, rfl⟩
              have h0 := congrArg (R A u) (hcube _ hmem)
              rw [map_add, map_zero, ρ_append_replicate_a A hbij] at h0
              have hrep : (b :: List.replicate j_star a) ++ List.replicate 3 a =
                  b :: List.replicate (j_star + 3) a := by rw [List.cons_append, List.replicate_add]
              rw [hrep] at h0
              have hS0 : ∑ q ∈ S, (R A u (ρ A (b :: List.replicate (j_star + 3) a)) +
                  R A u (ρ A (b :: List.replicate j_star a))) q = 0 := by rw [h0]; simp
              have hRe : ∀ v : List α, ∑ q ∈ S, R A u (ρ A v) q =
                  ((A.preimage S (v ++ u)).card : ℚ) - (S.card : ℚ) := fun v => by
                rw [ρ_eq_R_ones_sub A v, map_sub]
                have hRa : R A u (R A v (fun _ => 1)) = R A (v ++ u) (fun _ => 1) := by rw [R_append]; rfl
                rw [hRa]
                have hd : R A (v ++ u) (fun _ => 1) - R A u (fun _ => 1) = ρ A (v ++ u) - ρ A u := by
                  rw [ρ_eq_R_ones_sub, ρ_eq_R_ones_sub]; abel
                rw [hd]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_ρ_subset, hu_eq, sub_self, sub_zero]
              simp only [Pi.add_apply, Finset.sum_add_distrib, hRe] at hS0
              have hltq : ((A.preimage S (b :: List.replicate j_star a ++ u)).card : ℚ) < (S.card : ℚ) :=
                Nat.cast_lt.mpr hlt
              exact Nat.cast_lt.mp (by linarith : (S.card : ℚ) < _)
          · left; exact hgt
        let Bad : Fin 3 → Finset (Finset Q) := fun k =>
          Finset.univ.filter (fun S =>
            1 ≤ S.card ∧ S.card < 8 ∧
            ¬ ∃ w : List α, w.length ≤ 8 + k.1 - 1 ∧ S.card < (A.preimage S w).card)
        have hBad_perp : ∀ k : Fin 3, ∀ S ∈ Bad k,
            indQ S ∈ perpSubspace (krylovChain A a J (4 + k.1 - d₀)) ∧
            indQ S ∈ perpSubspace (lengthSpan A (4 + k.1)) ∧
            Finset.univ \ S ∉ Bad k := by
          intro k S hS
          have hm := (Finset.mem_filter.mp hS).2
          obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
            right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 (by omega))
          have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ 7 := by
            simp; dsimp only [J, d₀] at *; omega
          rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, hgt3⟩
          · exact absurd ⟨b :: List.replicate j_star a ++ u, by omega, hgt⟩ hm.2.2
          · have ht'_ge : (4 + k.1 - d₀) + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate (j_star + 3) a ++ u,
                by simp; dsimp only [J, d₀] at *; omega, hgt3⟩
            have hperpK := ht'_prev (by omega)
            have hperpL := mem_perp_lengthSpan_of_cube_neg A hbij hcube (L := 4 + k.1)
              (by simpa [show (4 + k.1) + 3 = 8 + k.1 - 1 by omega] using hm.2.2)
            refine ⟨fun x hx => hperpK x (krylovChain_mono A a J (by omega) hx), hperpL, ?_⟩
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
            intro _ _; exact ⟨b :: List.replicate j_star a ++ u, by omega, hcgt⟩
        have hmono : ∀ k₁ k₂ : Fin 3, k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁ := by
          intro k₁ k₂ hle S hS; have hm := (Finset.mem_filter.mp hS).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hm.1, hm.2.1, fun ⟨w, hl, hg⟩ => hm.2.2 ⟨w, by omega, hg⟩⟩
        have horbit : ∀ k : Fin 3, ∀ S ∈ Bad k,
            (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0) := by
          intro k S hS w hw
          have hm := (Finset.mem_filter.mp hS).2
          have hperp := (hBad_perp k S hS).1
          have hρw : ρ A w ∈ krylovChain A a J (4 + k.1 - d₀) :=
            krylovChain_mono A a J (by dsimp only [d₀] at *; omega)
              (ρ_mem_krylovChain_of_len A hbij J hspan w)
          have hdot := hperp (ρ A w) hρw
          have hrew : ∑ q : Q, ρ A w q * indQ S q = ∑ q ∈ S, ρ A w q := by
            calc ∑ q : Q, ρ A w q * indQ S q
                = ∑ q : Q, if q ∈ S then ρ A w q else 0 :=
                  Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
              _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), ρ A w q := (Finset.sum_filter _ _).symm
              _ = ∑ q ∈ S, ρ A w q := by congr 1; ext q; simp
          rw [hrew, sum_ρ_subset] at hdot
          have hcard_eq : (A.preimage S w).card = S.card := Nat.cast_injective (sub_eq_zero.mp hdot)
          refine ⟨hcard_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, ?_⟩⟩
          rintro ⟨u, hul, hug⟩; apply hm.2.2
          refine ⟨u ++ w, by simp; omega, ?_⟩; rw [← Aut.preimage_append]; omega
        have hext_bad : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
            ∃ w : List α,
              w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin 3, (if S ∈ Bad k then 1 else 0) ∧
              S.card < (A.preimage S w).card := by
          intro S hS1 hSlt
          by_cases h0 : S ∉ Bad 0
          · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h0
            obtain ⟨w, hl, hg⟩ := h0 hS1 (by omega); exact ⟨w, by simp at hl; omega, hg⟩
          · have h0mem : S ∈ Bad 0 := not_not.mp h0
            push_neg at h0
            by_cases h1 : S ∉ Bad 1
            · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h1
              obtain ⟨w, hl, hg⟩ := h1 hS1 (by omega)
              have hge1 : 1 ≤ ∑ k : Fin 3, if S ∈ Bad k then 1 else 0 := by
                rw [Fin.sum_univ_three]; simp [h0mem]; omega
              exact ⟨w, by omega, hg⟩
            · push_neg at h1
              have h1mem : S ∈ Bad 1 := by simpa [Bad] using h1
              by_cases h2 : S ∉ Bad 2
              · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h2
                obtain ⟨w, hl, hg⟩ := h2 hS1 (by omega)
                have hge2 : 2 ≤ ∑ k : Fin 3, if S ∈ Bad k then 1 else 0 := by rw [Fin.sum_univ_three]; simp [h0mem, h1mem]
                exact ⟨w, by omega, hg⟩
              · push_neg at h2
                have h2mem : S ∈ Bad 2 := by simpa [Bad] using h2
                obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
                  right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hS1 hSlt)
                have h3 : ∑ k : Fin 3, (if S ∈ Bad k then 1 else 0) = 3 := by rw [Fin.sum_univ_three]; simp [h0mem, h1mem, h2mem]
                rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, hgt3⟩
                · exact ⟨b :: List.replicate j_star a ++ u, by rw [h3]; simp; dsimp only [J, d₀] at *; omega, hgt⟩
                · exact ⟨b :: List.replicate (j_star + 3) a ++ u, by rw [h3]; simp; dsimp only [J, d₀] at *; omega, hgt3⟩
        -- Short-circuit if `((Bad 0).filter (2 ≤ ·.card)).card ≤ 6`!
        by_cases hle6 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card ≤ 6
        · exact cerny_of_bounded_excess_orbit A hsync 2 Bad hmono horbit (by omega) hext_bad
        · -- Otherwise `|Bad 0| = 7`, ALL elements of `Bad 0` have `card ≥ 2`, `dim M₀ = 4`, `M₀ = lengthSpan A 4`!
          let M₀ := krylovChain A a J (4 - d₀) ⊔ lengthSpan A 4
          have hBad0_M₀ : ∀ S ∈ Bad 0, indQ S ∈ perpSubspace M₀ := by
            intro S hS x hx; rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
            have h1 := (hBad_perp 0 S hS).1 x₁ hx₁; have h2 := (hBad_perp 0 S hS).2.1 x₂ hx₂
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
          have h1_M₀ : (fun _ : Q => (1 : ℚ)) ∈ perpSubspace M₀ := by
            intro x hx; rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
            have h1 := ones_mem_perpSubspace_krylovChain A a J (4 - d₀) x₁ hx₁
            have h2 := ones_mem_perpSubspace_lengthSpan A 4 x₂ hx₂
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
          have hBad0_ne : (Bad 0).Nonempty := by
            have hpos : 0 < ((Bad 0).filter (fun X => 2 ≤ X.card)).card := by omega
            obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos; exact ⟨S, (Finset.mem_filter.mp hS).1⟩
          obtain ⟨S_wit, hS_wit⟩ := hBad0_ne
          have hL4_dim_ge4 : 4 ≤ Module.finrank ℚ (lengthSpan A 4) := by
            rcases finrank_lengthSpan_ge_or_all A hsync hbij (by omega) 4 (by decide) with h | hall
            · exact h
            · exfalso
              have hm := (Finset.mem_filter.mp hS_wit).2
              exact not_all_ρ_in_of_nonempty_Bad0 A hsync (lengthSpan A 4) hm.1 (by omega)
                (hBad_perp 0 S_wit hS_wit).2.1 hall
          have hM₀_le4 : Module.finrank ℚ M₀ ≤ 4 := by
            by_contra hge5
            have hdp3 : Module.finrank ℚ (perpSubspace M₀) ≤ 3 := by
              have hdim := finrank_perpSubspace_le M₀
              rw [hn8] at hdim
              have hge5' : 5 ≤ Module.finrank ℚ M₀ := by omega
              omega
            have h3 := card_noncomp_01_le_pow (perpSubspace M₀) (by decide : 1 ≤ 3) hdp3 h1_M₀ (Bad 0)
              (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
              hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
            have hfle := Finset.card_le_card (Finset.filter_subset (fun X : Finset Q => 2 ≤ X.card) (Bad 0))
            omega
          have hmono4 : Module.finrank ℚ (lengthSpan A 4) ≤ Module.finrank ℚ M₀ :=
            Submodule.finrank_mono le_sup_right
          have hM₀_dim4 : Module.finrank ℚ M₀ = 4 := by omega
          have hL4_eq_M₀ : lengthSpan A 4 = M₀ :=
            Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)
          have hdp4 : Module.finrank ℚ (perpSubspace M₀) ≤ 4 := by
            have := finrank_perpSubspace_le M₀; omega
          have hBad0_le7 : (Bad 0).card ≤ 7 := by
            have h7 := card_noncomp_01_le_pow (perpSubspace M₀) (by decide : 1 ≤ 4) hdp4 h1_M₀ (Bad 0)
              (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
              hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
            simpa using h7
          have hBad0_7 : (Bad 0).card = 7 := by
            have hfle := Finset.card_le_card (Finset.filter_subset (fun X : Finset Q => 2 ≤ X.card) (Bad 0))
            omega
          have hBad0_ge2 : ∀ S ∈ Bad 0, 2 ≤ S.card := by
            have hEq : (Bad 0).filter (fun X => 2 ≤ X.card) = Bad 0 :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            intro S hS; rw [← hEq] at hS; exact (Finset.mem_filter.mp hS).2
          -- Apply `four_atoms_of_card_seven`!
          obtain ⟨A_at, hA_ne, hA_W4, hA_disj, hA_cov, hBad0_bi⟩ :=
            four_atoms_of_card_seven (perpSubspace M₀) hdp4 h1_M₀ (Bad 0) hBad0_7
              (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
              hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
          -- Exact characterization of `V₆ A a` on `n = 8`: `x q₆ = 0`, `x q₇ = 0`, and `Φ₆` on `cyc`!
          have hV6_eq_exact : ∀ x : Q → ℚ,
              (x q₆ = 0 ∧ x q₇ = 0 ∧ x (cyc 0) + x (cyc 3) = 0 ∧ x (cyc 1) + x (cyc 4) = 0 ∧
                x (cyc 2) + x (cyc 5) = 0 ∧ x (cyc 0) - x (cyc 1) + x (cyc 2) = 0) →
              x ∈ V₆ A a := by
            let V6_amb : Submodule ℚ (Q → ℚ) :=
              { carrier := {x | x q₆ = 0 ∧ x q₇ = 0 ∧ x (cyc 0) + x (cyc 3) = 0 ∧ x (cyc 1) + x (cyc 4) = 0 ∧
                  x (cyc 2) + x (cyc 5) = 0 ∧ x (cyc 0) - x (cyc 1) + x (cyc 2) = 0}
                zero_mem' := by simp
                add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
                  by simp; linarith [hx.2.2.1, hy.2.2.1], by simp; linarith [hx.2.2.2.1, hy.2.2.2.1],
                  by simp; linarith [hx.2.2.2.2.1, hy.2.2.2.2.1], by simp; linarith [hx.2.2.2.2.2, hy.2.2.2.2.2]⟩
                smul_mem' := fun r _ hx => ⟨by simp [hx.1], by simp [hx.2.1],
                  by simp; linear_combination r * hx.2.2.1, by simp; linear_combination r * hx.2.2.2.1,
                  by simp; linear_combination r * hx.2.2.2.2.1, by simp; linear_combination r * hx.2.2.2.2.2⟩ }
            have hV6_le : V₆ A a ≤ V6_amb := by
              intro x hx
              have h6 : R A (List.replicate 2 a) x - R A [a] x + x = 0 := hx.2
              have h3 : R A (List.replicate 3 a) x + x = 0 := hcube x hx.1
              have hR1 : ∀ q, R A [a] x (A.step q a) = x q := fun q => by
                simpa [Aut.eval] using R_bij_eval_n8 A hbij 1 x q
              have hR2 : ∀ q, R A (List.replicate 2 a) x (A.step (A.step q a) a) = x q := fun q => by
                simpa [Aut.eval] using R_bij_eval_n8 A hbij 2 x q
              have hR3 : ∀ q, R A (List.replicate 3 a) x (A.eval q (List.replicate 3 a)) = x q :=
                fun q => R_bij_eval_n8 A hbij 3 x q
              have hxq67 : x q₆ = 0 ∧ x q₇ = 0 := by
                rcases ha_q67 with ⟨h6f, h7f⟩ | ⟨h6s, h7s⟩
                · have r16 := hR1 q₆; rw [h6f] at r16; have r26 := hR2 q₆; rw [h6f, h6f] at r26
                  have r17 := hR1 q₇; rw [h7f] at r17; have r27 := hR2 q₇; rw [h7f, h7f] at r27
                  have e6 := congrFun h6 q₆; have e7 := congrFun h6 q₇
                  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, r16, r26, r17, r27] at e6 e7
                  exact ⟨by linarith, by linarith⟩
                · have r16 := hR1 q₆; rw [h6s] at r16; have r26 := hR2 q₆; rw [h6s, h7s] at r26
                  have r17 := hR1 q₇; rw [h7s] at r17; have r27 := hR2 q₇; rw [h7s, h6s] at r27
                  have e6 := congrFun h6 q₆; have e7 := congrFun h6 q₇
                  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, r16, r26, r17, r27] at e6 e7
                  exact ⟨by linarith, by linarith⟩
              have hanti_i : ∀ i : Fin 3, x (cyc ⟨i.1, by omega⟩) + x (cyc ⟨i.1 + 3, by omega⟩) = 0 := by
                intro i
                have hev : A.eval (cyc ⟨i.1, by omega⟩) (List.replicate 3 a) = cyc ⟨i.1 + 3, by omega⟩ := by
                  dsimp only [cyc]; rw [← Aut.eval_append, ← List.replicate_add]
                have hr := hR3 (cyc ⟨i.1, by omega⟩); rw [hev] at hr
                have e := congrFun h3 (cyc ⟨i.1 + 3, by omega⟩)
                simp only [Pi.add_apply, Pi.zero_apply, hr] at e; exact e
              have hrel : x (cyc 0) - x (cyc 1) + x (cyc 2) = 0 := by
                have hs01 : A.step (cyc 0) a = cyc 1 := by simpa using hcyc_step 0
                have hs12 : A.step (cyc 1) a = cyc 2 := by simpa using hcyc_step 1
                have hr1 := hR1 (cyc 1); rw [hs12] at hr1
                have hr2 := hR2 (cyc 0); rw [hs01, hs12] at hr2
                have e := congrFun h6 (cyc 2)
                simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hr2, hr1] at e; exact e
              exact ⟨hxq67.1, hxq67.2, hanti_i 0, hanti_i 1, hanti_i 2, hrel⟩
            have hV6_amb_le2 : Module.finrank ℚ V6_amb ≤ 2 := by
              let φ : V6_amb →ₗ[ℚ] (Fin 2 → ℚ) :=
                { toFun := fun x i => if i.1 = 0 then x.1 (cyc 0) else x.1 (cyc 2)
                  map_add' := fun _ _ => by ext i; fin_cases i <;> simp
                  map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
              have hinj : Function.Injective φ := by
                intro ⟨x, hx⟩ ⟨y, hy⟩ hEq; apply Subtype.ext; ext q; dsimp only
                have h0 : x (cyc 0) = y (cyc 0) := by
                  have h := congrFun hEq 0; simpa [φ] using h
                have h2 : x (cyc 2) = y (cyc 2) := by
                  have h := congrFun hEq 1; simpa [φ] using h
                rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · rw [hx.1, hy.1]
                · rw [hx.2.1, hy.2.1]
                · fin_cases i
                  · exact h0
                  · change x (cyc 1) = y (cyc 1); linarith [hx.2.2.2.2.2, hy.2.2.2.2.2]
                  · exact h2
                  · change x (cyc 3) = y (cyc 3); linarith [hx.2.2.1, hy.2.2.1]
                  · change x (cyc 4) = y (cyc 4); linarith [hx.2.2.2.1, hy.2.2.2.1, hx.2.2.2.2.2, hy.2.2.2.2.2]
                  · change x (cyc 5) = y (cyc 5); linarith [hx.2.2.2.2.1, hy.2.2.2.2.1]
              calc Module.finrank ℚ V6_amb = Module.finrank ℚ (LinearMap.range φ) :=
                    (LinearMap.finrank_range_of_inj hinj).symm
                _ ≤ Module.finrank ℚ (Fin 2 → ℚ) := Submodule.finrank_le _
                _ = 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
            have hle_dim := Submodule.finrank_mono hV6_le
            have hEqV6 : V₆ A a = V6_amb := Submodule.eq_of_le_of_finrank_eq hV6_le (by omega)
            intro x hx; rw [hEqV6]; exact hx
          -- Deduce `v6_perp_cycle_cases` for every `X` with `indQ X ∈ perpSubspace M₀`!
          have hW4_v6 : ∀ X : Finset Q, indQ X ∈ perpSubspace M₀ →
              ((cyc 0 ∈ X ↔ cyc 3 ∈ X) ∧ (cyc 1 ∈ X ↔ cyc 4 ∈ X) ∧ (cyc 2 ∈ X ↔ cyc 5 ∈ X)) ∨
              (cyc 0 ∈ X ∧ cyc 1 ∉ X ∧ cyc 2 ∈ X ∧ cyc 3 ∉ X ∧ cyc 4 ∈ X ∧ cyc 5 ∉ X) ∨
              (cyc 0 ∉ X ∧ cyc 1 ∈ X ∧ cyc 2 ∉ X ∧ cyc 3 ∈ X ∧ cyc 4 ∉ X ∧ cyc 5 ∈ X) := by
            intro X hX
            have hperp : ∀ x ∈ V₆ A a, ∑ q : Q, x q * indQ X q = 0 := fun x hx => by
              apply hX x
              have hxK0 : x ∈ krylovChain A a J 0 := by rw [krylovChain_zero_eq A a J hspan]; exact hx.1
              exact Submodule.mem_sup_left (krylovChain_mono A a J (Nat.zero_le _) hxK0)
            let b1 : Q → ℚ := fun q =>
              if q = cyc 0 ∨ q = cyc 1 then 1 else if q = cyc 3 ∨ q = cyc 4 then -1 else 0
            let b2 : Q → ℚ := fun q =>
              if q = cyc 1 ∨ q = cyc 2 then 1 else if q = cyc 4 ∨ q = cyc 5 then -1 else 0
            have hc_ne : ∀ i j : Fin 6, i ≠ j → cyc i ≠ cyc j := fun i j h hEq => h (hc_inj hEq)
            have hq6_ne : ∀ i : Fin 6, q₆ ≠ cyc i := fun i h => hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ i))
            have hq7_ne : ∀ i : Fin 6, q₇ ≠ cyc i := fun i h => hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ i))
            have hb1_mem : b1 ∈ V₆ A a := hV6_eq_exact b1 ⟨by simp [b1, hq6_ne], by simp [b1, hq7_ne],
              by simp [b1, hc_ne], by simp [b1, hc_ne], by simp [b1, hc_ne], by simp [b1, hc_ne]⟩
            have hb2_mem : b2 ∈ V₆ A a := hV6_eq_exact b2 ⟨by simp [b2, hq6_ne], by simp [b2, hq7_ne],
              by simp [b2, hc_ne], by simp [b2, hc_ne], by simp [b2, hc_ne], by simp [b2, hc_ne]⟩
            have hsum_all : ∀ f : Q → ℚ, ∑ q : Q, f q = f q₆ + f q₇ + ∑ i : Fin 6, f (cyc i) := by
              intro f
              have hdisj : Disjoint ({q₆, q₇} : Finset Q) Cset := by simp [Finset.disjoint_left, hq6_notC, hq7_notC]
              have hunion : ({q₆, q₇} : Finset Q) ∪ Cset = Finset.univ := by
                ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
                rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr (Finset.mem_image_of_mem cyc (Finset.mem_univ i))
              rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hq_ne,
                Finset.sum_image (fun i _ j _ h => hc_inj h)]
            have e1 := hperp b1 hb1_mem; have e2 := hperp b2 hb2_mem
            rw [hsum_all, Fin.sum_univ_six] at e1 e2
            simp [b1, b2, hq6_ne, hq7_ne, hcyc_eq, indQ] at e1 e2
            exact v6_perp_cycle_cases cyc X (by split_ifs at e1 ⊢ <;> linarith)
              (by split_ifs at e2 ⊢ <;> linarith)
          -- Helper: `Finset.univ \ {c} ∉ Bad 0` for any `c ∈ Cset` (its complement `{c}` is not in `V₆^perp`!).
          have hnot_single_C : ∀ c ∈ Cset, Finset.univ \ {c} ∉ Bad 0 := by
            intro c hc hmem
            have hW := hW4_v6 (Finset.univ \ {c}) (hBad0_M₀ _ hmem)
            rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
            fin_cases k <;> simp [Finset.mem_sdiff, Finset.mem_singleton, hcyc_eq, Fin.ext_iff] at hW
          -- Define the 3 antipodal pairs `P₀, P₁, P₂` and the 2 alternating sets `E₀, E₁`!
          let P₀ : Finset Q := {cyc 0, cyc 3}
          let P₁ : Finset Q := {cyc 1, cyc 4}
          let P₂ : Finset Q := {cyc 2, cyc 5}
          let E₀ : Finset Q := {cyc 0, cyc 2, cyc 4}
          let E₁ : Finset Q := {cyc 1, cyc 3, cyc 5}
          have hP0_c : P₀.card = 2 := Finset.card_pair (fun h => by have := congrArg Fin.val (hc_inj h); simp at this)
          have hP1_c : P₁.card = 2 := Finset.card_pair (fun h => by have := congrArg Fin.val (hc_inj h); simp at this)
          have hP2_c : P₂.card = 2 := Finset.card_pair (fun h => by have := congrArg Fin.val (hc_inj h); simp at this)
          have hE0_c : E₀.card = 3 := by
            dsimp only [E₀]
            rw [Finset.card_insert_of_notMem (by simp [hcyc_eq]),
              Finset.card_pair (by simp [hcyc_eq])]
          have hE1_c : E₁.card = 3 := by
            dsimp only [E₁]
            rw [Finset.card_insert_of_notMem (by simp [hcyc_eq]),
              Finset.card_pair (by simp [hcyc_eq])]
          -- Preimages of `P₀, P₁, P₂, E₀, E₁` under `[a]`:
          have hcyc_ne_q6 : ∀ k : Fin 6, cyc k ≠ q₆ := fun k h =>
            hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ k))
          have hcyc_ne_q7 : ∀ k : Fin 6, cyc k ≠ q₇ := fun k h =>
            hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ k))
          have hq6_ne_cyc : ∀ k : Fin 6, q₆ ≠ cyc k := fun k h =>
            hq6_notC (h.symm ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ k))
          have hq7_ne_cyc : ∀ k : Fin 6, q₇ ≠ cyc k := fun k h =>
            hq7_notC (h.symm ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ k))
          have haP0 : A.preimage P₀ [a] = P₂ := by
            ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h6, P₀, P₂, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h7, P₀, P₂, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]; fin_cases i <;> simp [P₀, P₂, hcyc_eq, Fin.ext_iff]
          have haP1 : A.preimage P₁ [a] = P₀ := by
            ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h6, P₁, P₀, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h7, P₁, P₀, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]; fin_cases i <;> simp [P₁, P₀, hcyc_eq, Fin.ext_iff]
          have haP2 : A.preimage P₂ [a] = P₁ := by
            ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h6, P₂, P₁, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h7, P₂, P₁, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]; fin_cases i <;> simp [P₂, P₁, hcyc_eq, Fin.ext_iff]
          have haE0 : A.preimage E₀ [a] = E₁ := by
            ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h6, E₀, E₁, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h7, E₀, E₁, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]; fin_cases i <;> simp [E₀, E₁, hcyc_eq, Fin.ext_iff]
          have haE1 : A.preimage E₁ [a] = E₀ := by
            ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · rcases ha_q67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h6, E₁, E₀, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rcases ha_q67 with ⟨_, h7⟩ | ⟨_, h7⟩ <;>
                simp [Aut.mem_preimage, Aut.eval_singleton, h7, E₁, E₀, hcyc_ne_q6, hcyc_ne_q7, hq6_ne_cyc, hq7_ne_cyc]
            · rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]; fin_cases i <;> simp [E₁, E₀, hcyc_eq, Fin.ext_iff]
          -- Helper: existence of `w5` (`w5.length ≤ 5`, `ρ A w5 ∉ M₀`) and `hL6_sep` (from `dim L(6) ≥ 6`)!
          have hex_w5 : ∃ w5 : List α, w5.length ≤ 5 ∧ ρ A w5 ∉ M₀ := by
            have hL5_gt : M₀ < lengthSpan A 5 := by
              rw [← hL4_eq_M₀]
              refine lt_of_le_of_ne (lengthSpan_mono A (by decide)) (fun hEq => ?_)
              have hm := (Finset.mem_filter.mp hS_wit).2
              exact not_all_ρ_in_of_nonempty_Bad0 A hsync (lengthSpan A 4) hm.1 (by omega)
                (hBad_perp 0 S_wit hS_wit).2.1 (ρ_mem_lengthSpan_of_stable A (by decide) hEq)
            by_contra hall; push_neg at hall
            exact (ne_of_lt hL5_gt) (le_antisymm (hL4_eq_M₀ ▸ lengthSpan_mono A (by decide))
              (Submodule.span_le.mpr (by rintro _ ⟨w, hw, rfl⟩; exact hall w hw)))
          have hL6_sep : ∀ S₁ S₂ : Finset Q, S₁ ≠ S₂ → S₁ ≠ Finset.univ \ S₂ →
              1 ≤ S₁.card → S₁.card < 8 → 1 ≤ S₂.card → S₂.card < 8 →
              ∃ w : List α, w.length ≤ 6 ∧ (∑ q ∈ S₁, ρ A w q ≠ 0 ∨ ∑ q ∈ S₂, ρ A w q ≠ 0) := by
            intro S₁ S₂ hne hnc h1a h1b h2a h2b
            by_contra hall; push_neg at hall
            have hmemL6 : ∀ S : Finset Q, (∀ w : List α, w.length ≤ 6 → ∑ q ∈ S, ρ A w q = 0) →
                indQ S ∈ perpSubspace (lengthSpan A 6) := by
              intro S hS x hx
              have hrew : ∑ q : Q, x q * indQ S q = ∑ q ∈ S, x q := by
                calc ∑ q : Q, x q * indQ S q
                    = ∑ q : Q, if q ∈ S then x q else 0 :=
                      Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
                  _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), x q := (Finset.sum_filter _ _).symm
                  _ = ∑ q ∈ S, x q := by congr 1; ext q; simp
              rw [hrew]; clear hrew
              induction hx using Submodule.span_induction with
              | mem y hy => rcases hy with ⟨w, hw, rfl⟩; exact hS w hw
              | zero => simp
              | add _ _ _ _ ih1 ih2 => simp [Finset.sum_add_distrib, ih1, ih2]
              | smul r y _ ih =>
                calc ∑ q ∈ S, (r • y) q = r * ∑ q ∈ S, y q := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => rfl
                  _ = 0 := by rw [ih, mul_zero]
            have hS1_L6 := hmemL6 S₁ (fun w hw => (hall w hw).1)
            have hS2_L6 := hmemL6 S₂ (fun w hw => (hall w hw).2)
            rcases finrank_lengthSpan_ge_or_all A hsync hbij (by omega) 6 (by decide) with h6 | hall6
            · have hdp2 : Module.finrank ℚ (perpSubspace (lengthSpan A 6)) ≤ 2 := by
                have := finrank_perpSubspace_le (lengthSpan A 6); omega
              have h1L6 := ones_mem_perpSubspace_lengthSpan A 6
              have hle1 := card_noncomp_01_le_pow (perpSubspace (lengthSpan A 6)) (by decide : 1 ≤ 2) hdp2
                h1L6 {S₁, S₂}
                (fun X hX => by simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                                rcases hX with rfl | rfl <;> exact ⟨by omega, by omega⟩)
                (fun X hX => by simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                                rcases hX with rfl | rfl <;> assumption)
                (fun X hX hXc => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hX hXc
                  rcases hX with rfl | rfl <;> rcases hXc with h | h
                  · obtain ⟨q, hq⟩ := Finset.card_pos.mp h1a
                    exact (Finset.mem_sdiff.mp (h ▸ hq)).2 hq
                  · exact hnc (by have := congrArg (fun Z => Finset.univ \ Z) h
                                  simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
                  · exact hnc h.symm
                  · obtain ⟨q, hq⟩ := Finset.card_pos.mp h2a
                    exact (Finset.mem_sdiff.mp (h ▸ hq)).2 hq)
              rw [Finset.card_pair hne] at hle1; simp at hle1
            · exact not_all_ρ_in_of_nonempty_Bad0 A hsync (lengthSpan A 6) h1a (by omega) hS1_L6 hall6
          -- Also `|Bad 2| ≤ 1`:
          have hBad2_le1 : (Bad 2).card ≤ 1 := by
            let m_2 := 6 - d₀
            by_cases hts2 : t_sat ≤ m_2
            · have hemp : Bad 2 = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro S hS; have hm := (Finset.mem_filter.mp hS).2
                obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
                  right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 (by omega))
                rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, hgt3⟩
                · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u, by simp; dsimp only [J, m_2, d₀] at *; omega, hgt⟩
                · exact hm.2.2 ⟨b :: List.replicate (j_star + 3) a ++ u, by simp; dsimp only [J, m_2, d₀] at *; omega, hgt3⟩
              rw [hemp]; simp
            · have hdim2 : Module.finrank ℚ (perpSubspace (krylovChain A a J m_2)) ≤ 2 := by
                have h1 := finrank_perpSubspace_le (krylovChain A a J m_2)
                have h2 := hgrow m_2 (by omega); dsimp only [m_2, d₀] at h1 h2 ⊢; omega
              simpa using card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_2))
                (by decide : 1 ≤ 2) hdim2 (ones_mem_perpSubspace_krylovChain A a J m_2) (Bad 2)
                (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
                (fun S hS => (hBad_perp 2 S hS).1) (fun S hS => (hBad_perp 2 S hS).2.2)
          -- Helper: `perpSubspace (perpSubspace M₀) = M₀` (so any vector orthogonal to all 4 atoms `A_at r` lies in `M₀ = lengthSpan A 4`!):
          have hmem_M₀_of_atoms : ∀ v : Q → ℚ, (∀ r : Fin 4, ∑ q ∈ A_at r, v q = 0) → v ∈ M₀ := by
            have hpp : perpSubspace (perpSubspace M₀) = M₀ := by
              have hle : M₀ ≤ perpSubspace (perpSubspace M₀) := fun x hx f hf => by
                have h0 := hf x hx
                calc ∑ q : Q, f q * x q = ∑ q : Q, x q * f q := Finset.sum_congr rfl fun q _ => mul_comm _ _
                  _ = 0 := h0
              apply (Submodule.eq_of_le_of_finrank_eq hle _).symm
              have h1 := finrank_perpSubspace_le (perpSubspace M₀)
              have h2 := Submodule.finrank_mono hle
              -- Also `dim (perpSubspace M₀) = 4` (since `|Bad 0| = 7` needs dim ≥ 4)!
              have hdp_eq4 : Module.finrank ℚ (perpSubspace M₀) = 4 := by
                by_contra hne4; have h3 := card_noncomp_01_le_pow (perpSubspace M₀) (by decide : 1 ≤ 3)
                  (by omega) h1_M₀ (Bad 0)
                  (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
                  hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
                omega
              omega
            have hspan_eq : Submodule.span ℚ (Set.range (fun r : Fin 4 => indQ (A_at r))) = perpSubspace M₀ := by
              have hle : Submodule.span ℚ (Set.range (fun r : Fin 4 => indQ (A_at r))) ≤ perpSubspace M₀ := by
                rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hA_W4 r
              have hli : LinearIndependent ℚ (fun r : Fin 4 => indQ (A_at r)) := by
                rw [Fintype.linearIndependent_iff]; intro coeff hcoeff r
                obtain ⟨qr, hqr⟩ := hA_ne r
                have e := congrFun hcoeff qr; rw [Finset.sum_apply] at e
                rw [Finset.sum_eq_single r] at e
                · simpa [indQ, hqr] using e
                · intro r' _ hr'
                  have hnq : qr ∉ A_at r' := fun hm => Finset.disjoint_left.mp (hA_disj r r' hr'.symm) hqr hm
                  simp [indQ, hnq]
                · intro h; exact absurd (Finset.mem_univ r) h
              apply Submodule.eq_of_le_of_finrank_eq hle
              have h1 := finrank_span_eq_card hli; rw [Fintype.card_fin] at h1
              have h2 := Submodule.finrank_mono hle; omega
            intro v hv; rw [← hpp]; intro f hf; rw [← hspan_eq] at hf
            induction hf using Submodule.span_induction with
            | mem g hg =>
              rcases hg with ⟨r, rfl⟩
              calc ∑ q : Q, indQ (A_at r) q * v q
                  = ∑ q : Q, if q ∈ A_at r then v q else 0 :=
                    Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ A_at r <;> simp [indQ, hq]
                _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ A_at r), v q := (Finset.sum_filter _ _).symm
                _ = ∑ q ∈ A_at r, v q := by congr 1; ext q; simp
                _ = 0 := hv r
            | zero => simp
            | add _ _ _ _ ih1 ih2 => simp [add_mul, Finset.sum_add_distrib, ih1, ih2]
            | smul c g _ ih =>
              calc ∑ q : Q, (c • g) q * v q = c * ∑ q : Q, g q * v q := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp; ring
                _ = 0 := by rw [ih, mul_zero]
          -- **Classify the 4 atoms `{A_at 0, A_at 1, A_at 2, A_at 3}`!**
          -- For every `r : Fin 4`, `A_at r ∩ Cset` is one of `∅, P₀, P₁, P₂, E₀, E₁, P₀∪P₁, P₁∪P₂, P₀∪P₂, Cset`!
          have hA_inter : ∀ r : Fin 4,
              A_at r ∩ Cset = ∅ ∨ A_at r ∩ Cset = P₀ ∨ A_at r ∩ Cset = P₁ ∨ A_at r ∩ Cset = P₂ ∨
              A_at r ∩ Cset = E₀ ∨ A_at r ∩ Cset = E₁ ∨
              A_at r ∩ Cset = P₁ ∪ P₂ ∨ A_at r ∩ Cset = P₀ ∪ P₂ ∨ A_at r ∩ Cset = P₀ ∪ P₁ ∨
              A_at r ∩ Cset = Cset := by
            intro r
            rcases hW4_v6 (A_at r) (hA_W4 r) with ⟨h03, h14, h25⟩ | ha0 | ha1
            · by_cases b0 : cyc 0 ∈ A_at r <;> by_cases b1 : cyc 1 ∈ A_at r <;> by_cases b2 : cyc 2 ∈ A_at r
              · right; right; right; right; right; right; right; right; right
                ext q; simp only [Finset.mem_inter, Cset, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · exact fun h => h.2
                · rintro ⟨i, rfl⟩; refine ⟨?_, i, rfl⟩
                  fin_cases i
                  · exact b0
                  · exact b1
                  · exact b2
                  · exact h03.mp b0
                  · exact h14.mp b1
                  · exact h25.mp b2
              · right; right; right; right; right; right; right; right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₀, P₁, hq6_ne_cyc]
                · simp [hq7_notC, P₀, P₁, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₀, P₁, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · right; right; right; right; right; right; right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₀, P₂, hq6_ne_cyc]
                · simp [hq7_notC, P₀, P₂, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₀, P₂, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₀, hq6_ne_cyc]
                · simp [hq7_notC, P₀, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₀, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · right; right; right; right; right; right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₁, P₂, hq6_ne_cyc]
                · simp [hq7_notC, P₁, P₂, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₁, P₂, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · right; right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₁, hq6_ne_cyc]
                · simp [hq7_notC, P₁, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₁, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · right; right; right; left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC, P₂, hq6_ne_cyc]
                · simp [hq7_notC, P₂, hq7_ne_cyc]
                · fin_cases i <;> simp [Cset, P₂, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
              · left
                ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                · simp [hq6_notC]
                · simp [hq7_notC]
                · fin_cases i <;> simp [Cset, hcyc_eq, b0, b1, b2, ← h03, ← h14, ← h25]
            · right; right; right; right; left
              ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
              · simp [hq6_notC, E₀, hq6_ne_cyc]
              · simp [hq7_notC, E₀, hq7_ne_cyc]
              · fin_cases i <;> simp [Cset, E₀, hcyc_eq, ha0]
            · right; right; right; right; right; left
              ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
              · simp [hq6_notC, E₁, hq6_ne_cyc]
              · simp [hq7_notC, E₁, hq7_ne_cyc]
              · fin_cases i <;> simp [Cset, E₁, hcyc_eq, ha1]
          -- Common disjointness/membership facts for `P₀, P₁, P₂, E₀, E₁, q₆, q₇`:
          have hP01 : Disjoint P₀ P₁ := by
            rw [Finset.disjoint_left]; intro q h1 h2
            simp only [P₀, P₁, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (by decide : (0 : Fin 6) ≠ 1) ((hcyc_eq 0 1).mp (h1.symm.trans h2))
            · exact (by decide : (0 : Fin 6) ≠ 4) ((hcyc_eq 0 4).mp (h1.symm.trans h2))
            · exact (by decide : (3 : Fin 6) ≠ 1) ((hcyc_eq 3 1).mp (h1.symm.trans h2))
            · exact (by decide : (3 : Fin 6) ≠ 4) ((hcyc_eq 3 4).mp (h1.symm.trans h2))
          have hP02 : Disjoint P₀ P₂ := by
            rw [Finset.disjoint_left]; intro q h1 h2
            simp only [P₀, P₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (by decide : (0 : Fin 6) ≠ 2) ((hcyc_eq 0 2).mp (h1.symm.trans h2))
            · exact (by decide : (0 : Fin 6) ≠ 5) ((hcyc_eq 0 5).mp (h1.symm.trans h2))
            · exact (by decide : (3 : Fin 6) ≠ 2) ((hcyc_eq 3 2).mp (h1.symm.trans h2))
            · exact (by decide : (3 : Fin 6) ≠ 5) ((hcyc_eq 3 5).mp (h1.symm.trans h2))
          have hP12 : Disjoint P₁ P₂ := by
            rw [Finset.disjoint_left]; intro q h1 h2
            simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (by decide : (1 : Fin 6) ≠ 2) ((hcyc_eq 1 2).mp (h1.symm.trans h2))
            · exact (by decide : (1 : Fin 6) ≠ 5) ((hcyc_eq 1 5).mp (h1.symm.trans h2))
            · exact (by decide : (4 : Fin 6) ≠ 2) ((hcyc_eq 4 2).mp (h1.symm.trans h2))
            · exact (by decide : (4 : Fin 6) ≠ 5) ((hcyc_eq 4 5).mp (h1.symm.trans h2))
          have hE01 : Disjoint E₀ E₁ := by
            rw [Finset.disjoint_left]; intro q h1 h2
            simp only [E₀, E₁, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (by decide : (0 : Fin 6) ≠ 1) ((hcyc_eq 0 1).mp (h1.symm.trans h2))
            · exact (by decide : (0 : Fin 6) ≠ 3) ((hcyc_eq 0 3).mp (h1.symm.trans h2))
            · exact (by decide : (0 : Fin 6) ≠ 5) ((hcyc_eq 0 5).mp (h1.symm.trans h2))
            · exact (by decide : (2 : Fin 6) ≠ 1) ((hcyc_eq 2 1).mp (h1.symm.trans h2))
            · exact (by decide : (2 : Fin 6) ≠ 3) ((hcyc_eq 2 3).mp (h1.symm.trans h2))
            · exact (by decide : (2 : Fin 6) ≠ 5) ((hcyc_eq 2 5).mp (h1.symm.trans h2))
            · exact (by decide : (4 : Fin 6) ≠ 1) ((hcyc_eq 4 1).mp (h1.symm.trans h2))
            · exact (by decide : (4 : Fin 6) ≠ 3) ((hcyc_eq 4 3).mp (h1.symm.trans h2))
            · exact (by decide : (4 : Fin 6) ≠ 5) ((hcyc_eq 4 5).mp (h1.symm.trans h2))
          have hq6_P0 : q₆ ∉ P₀ := by simp [P₀]; constructor <;> intro h <;> exact hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq6_P1 : q₆ ∉ P₁ := by simp [P₁]; constructor <;> intro h <;> exact hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq6_P2 : q₆ ∉ P₂ := by simp [P₂]; constructor <;> intro h <;> exact hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq7_P0 : q₇ ∉ P₀ := by simp [P₀]; constructor <;> intro h <;> exact hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq7_P1 : q₇ ∉ P₁ := by simp [P₁]; constructor <;> intro h <;> exact hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq7_P2 : q₇ ∉ P₂ := by simp [P₂]; constructor <;> intro h <;> exact hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq6_E0 : q₆ ∉ E₀ := by simp [E₀]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq6_E1 : q₆ ∉ E₁ := by simp [E₁]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hq6_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq7_E0 : q₇ ∉ E₀ := by simp [E₀]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hq7_E1 : q₇ ∉ E₁ := by simp [E₁]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hq7_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
          have hcov_P : ({q₆, q₇} : Finset Q) ∪ P₀ ∪ P₁ ∪ P₂ = Finset.univ := by
            ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P₀, P₁, P₂,
              Finset.mem_univ, iff_true]
            rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · simp
            · simp
            · fin_cases i <;> simp
          have hcov_E : ({q₆, q₇} : Finset Q) ∪ E₀ ∪ E₁ = Finset.univ := by
            ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, E₀, E₁,
              Finset.mem_univ, iff_true]
            rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · simp
            · simp
            · fin_cases i <;> simp
          -- Locate the atom indices of `q₆` and `q₇`:
          obtain ⟨r₆, hr₆⟩ := hA_cov q₆
          obtain ⟨r₇, hr₇⟩ := hA_cov q₇
          -- Helper to rewrite `S = mask.biUnion A_at` into 4-Bool form once the 4 atoms are identified!
          have hbi_4 : ∀ (B₀ B₁ B₂ B₃ : Finset Q),
              (∀ r : Fin 4, A_at r = B₀ ∨ A_at r = B₁ ∨ A_at r = B₂ ∨ A_at r = B₃) →
              ∀ S ∈ Bad 0, ∃ b0 b1 b2 b3 : Bool,
                S = (if b0 then B₀ else ∅) ∪ (if b1 then B₁ else ∅) ∪
                    (if b2 then B₂ else ∅) ∪ (if b3 then B₃ else ∅) := by
            intro B₀ B₁ B₂ B₃ hset S hS
            obtain ⟨mask, _, _, rfl⟩ := hBad0_bi S hS
            let b0 := decide (∃ r ∈ mask, A_at r = B₀)
            let b1 := decide (∃ r ∈ mask, A_at r = B₁)
            let b2 := decide (∃ r ∈ mask, A_at r = B₂)
            let b3 := decide (∃ r ∈ mask, A_at r = B₃)
            refine ⟨b0, b1, b2, b3, ?_⟩
            ext q; simp only [Finset.mem_biUnion, Finset.mem_union]
            constructor
            · rintro ⟨r, hr, hqr⟩
              rcases hset r with h | h | h | h
              · have hb : b0 = true := decide_eq_true ⟨r, hr, h⟩; rw [h] at hqr; simp [hb, hqr]
              · have hb : b1 = true := decide_eq_true ⟨r, hr, h⟩; rw [h] at hqr; simp [hb, hqr]
              · have hb : b2 = true := decide_eq_true ⟨r, hr, h⟩; rw [h] at hqr; simp [hb, hqr]
              · have hb : b3 = true := decide_eq_true ⟨r, hr, h⟩; rw [h] at hqr; simp [hb, hqr]
            · intro hq
              by_cases hb0 : b0 = true
              · simp only [hb0, ↓reduceIte] at hq
                rcases hq with ((hq | hq) | hq) | hq
                · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb0; exact ⟨r, hr, hEq.symm ▸ hq⟩
                · by_cases hb1 : b1 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb1; rw [if_pos hb1] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb1] at hq
                · by_cases hb2 : b2 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb2; rw [if_pos hb2] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb2] at hq
                · by_cases hb3 : b3 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb3; rw [if_pos hb3] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb3] at hq
              · simp only [hb0, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_or] at hq
                rcases hq with (hq | hq) | hq
                · by_cases hb1 : b1 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb1; rw [if_pos hb1] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb1] at hq
                · by_cases hb2 : b2 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb2; rw [if_pos hb2] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb2] at hq
                · by_cases hb3 : b3 = true
                  · obtain ⟨r, hr, hEq⟩ := of_decide_eq_true hb3; rw [if_pos hb3] at hq; exact ⟨r, hr, hEq.symm ▸ hq⟩
                  · simp [hb3] at hq
          -- Helper for dispatching Partition III (symmetric in `(q₆, q₇)` and cyclic in `(P₀, P₁, P₂)`):
          have hdispatch_III : ∀ (x₆ x₇ : Q) (Q₀ Q₁ Q₂ : Finset Q),
              x₆ ≠ x₇ → Q₀.card = 2 → Q₁.card = 2 → Q₂.card = 2 →
              x₆ ∉ Q₀ → x₆ ∉ Q₁ → x₆ ∉ Q₂ → x₇ ∉ Q₀ → x₇ ∉ Q₁ → x₇ ∉ Q₂ →
              Disjoint Q₀ Q₁ → Disjoint Q₀ Q₂ → Disjoint Q₁ Q₂ →
              ({x₆, x₇} : Finset Q) ∪ Q₀ ∪ Q₁ ∪ Q₂ = Finset.univ →
              A.preimage Q₀ [a] = Q₂ → A.preimage Q₁ [a] = Q₀ → A.preimage Q₂ [a] = Q₁ →
              ((A.step x₆ a = x₆ ∧ A.step x₇ a = x₇) ∨ (A.step x₆ a = x₇ ∧ A.step x₇ a = x₆)) →
              (∀ r : Fin 4, A_at r = {x₆} ∨ A_at r = insert x₇ Q₀ ∨ A_at r = Q₁ ∨ A_at r = Q₂) →
              ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
            intro x₆ x₇ Q₀ Q₁ Q₂ hx_ne hQ0c hQ1c hQ2c hx60 hx61 hx62 hx70 hx71 hx72
              hQ01 hQ02 hQ12 hQcov haQ0 haQ1 haQ2 ha_x hA_eq
            have hA_in : indQ {x₆} ∈ perpSubspace M₀ ∧ indQ (insert x₇ Q₀) ∈ perpSubspace M₀ ∧
                indQ Q₁ ∈ perpSubspace M₀ ∧ indQ Q₂ ∈ perpSubspace M₀ := by
              -- Every one of `{x₆}, insert x₇ Q₀, Q₁, Q₂` appears as some `A_at r` (since all 4 are nonempty and pairwise disjoint!)
              have hhit : ∀ (X : Finset Q), X.Nonempty →
                  (∀ Y : Finset Q, (Y = {x₆} ∨ Y = insert x₇ Q₀ ∨ Y = Q₁ ∨ Y = Q₂) → Y ≠ X → Disjoint Y X) →
                  ∃ r : Fin 4, A_at r = X := by
                intro X ⟨p, hp⟩ hd
                obtain ⟨r, hr⟩ := hA_cov p
                refine ⟨r, ?_⟩
                by_contra hne
                exact Finset.disjoint_left.mp (hd (A_at r) (hA_eq r) hne) hr hp
              have hd01 : Disjoint ({x₆} : Finset Q) (insert x₇ Q₀) := by simp [hx_ne, hx60]
              have hd02 : Disjoint ({x₆} : Finset Q) Q₁ := Finset.disjoint_singleton_left.mpr hx61
              have hd03 : Disjoint ({x₆} : Finset Q) Q₂ := Finset.disjoint_singleton_left.mpr hx62
              have hd12 : Disjoint (insert x₇ Q₀) Q₁ := Finset.disjoint_insert_left.mpr ⟨hx71, hQ01⟩
              have hd13 : Disjoint (insert x₇ Q₀) Q₂ := Finset.disjoint_insert_left.mpr ⟨hx72, hQ02⟩
              obtain ⟨r0, hr0⟩ := hhit {x₆} ⟨x₆, by simp⟩ (fun Y hY hne => by
                rcases hY with rfl | rfl | rfl | rfl
                · exact absurd rfl hne
                · exact hd01.symm
                · exact hd02.symm
                · exact hd03.symm)
              obtain ⟨r1, hr1⟩ := hhit (insert x₇ Q₀) ⟨x₇, by simp⟩ (fun Y hY hne => by
                rcases hY with rfl | rfl | rfl | rfl
                · exact hd01
                · exact absurd rfl hne
                · exact hd12.symm
                · exact hd13.symm)
              obtain ⟨r2, hr2⟩ := hhit Q₁ (Finset.card_pos.mp (by omega)) (fun Y hY hne => by
                rcases hY with rfl | rfl | rfl | rfl
                · exact hd02
                · exact hd12
                · exact absurd rfl hne
                · exact hQ12.symm)
              obtain ⟨r3, hr3⟩ := hhit Q₂ (Finset.card_pos.mp (by omega)) (fun Y hY hne => by
                rcases hY with rfl | rfl | rfl | rfl
                · exact hd03
                · exact hd13
                · exact hQ12
                · exact absurd rfl hne)
              exact ⟨hr0 ▸ hA_W4 r0, hr1 ▸ hA_W4 r1, hr2 ▸ hA_W4 r2, hr3 ▸ hA_W4 r3⟩
            -- Build `v_test = 2 e_{x₇} - 1_{Q₀} ∈ M₀ = lengthSpan A 4`, extract generator `ρ A w` with `ρ A w x₇ ≠ 0`!
            let v_t : Q → ℚ := fun q => if q = x₇ then 2 else if q ∈ Q₀ then -1 else 0
            have hv_t_M0 : v_t ∈ M₀ := hmem_M₀_of_atoms v_t fun r => by
              rcases hA_eq r with h | h | h | h <;> rw [h]
              · simp [v_t, hx_ne, hx60]
              · rw [Finset.sum_insert hx70]; simp only [v_t, ↓reduceIte]
                have hQ0sum : ∑ q ∈ Q₀, (if q = x₇ then (2 : ℚ) else if q ∈ Q₀ then -1 else 0) = -2 := by
                  have hterm : ∀ q ∈ Q₀, (if q = x₇ then (2 : ℚ) else if q ∈ Q₀ then -1 else 0) = -1 :=
                    fun q hq => by simp [hq, show q ≠ x₇ from fun h => hx70 (h ▸ hq)]
                  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQ0c]; norm_num
                rw [hQ0sum]; norm_num
              · refine Finset.sum_eq_zero fun q hq => by
                  simp [v_t, show q ≠ x₇ from fun h => hx71 (h ▸ hq), Finset.disjoint_left.mp hQ01.symm hq]
              · refine Finset.sum_eq_zero fun q hq => by
                  simp [v_t, show q ≠ x₇ from fun h => hx72 (h ▸ hq), Finset.disjoint_left.mp hQ02.symm hq]
            have hex_w : ∃ w : List α, w.length ≤ 4 ∧ ρ A w x₇ ≠ 0 := by
              by_contra hall; push_neg at hall
              have hzero : ∀ x : Q → ℚ, x ∈ lengthSpan A 4 → x x₇ = 0 := by
                intro x hx
                induction hx using Submodule.span_induction with
                | mem y hy => rcases hy with ⟨w, hw, rfl⟩; exact hall w hw
                | zero => rfl
                | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
                | smul _ _ _ ih => simp [ih]
              have hv0 : v_t x₇ = 0 := by
                rw [← hL4_eq_M₀] at hv_t_M0
                exact hzero v_t hv_t_M0
              simp [v_t] at hv0
            obtain ⟨w, hw_len, hβ_ne⟩ := hex_w
            refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
            intro s T hT_rng hT_inj hT_same
            rw [hn8]
            exact n8_partition_III_cap A hsync hbal hn8 M₀ Bad hmono horbit
              (fun S hS => (Finset.mem_filter.mp hS).2.2.2) (fun S hS => (hBad_perp 0 S hS).2.2)
              hBad0_7 hBad0_ge2 (fun S hS => (Finset.mem_filter.mp hS).2.2.1)
              x₆ x₇ Q₀ Q₁ Q₂ hx_ne hQ0c hQ1c hQ2c hx60 hx61 hx62 hx70 hx71 hx72
              hQ01 hQ02 hQ12 hQcov haQ0 haQ1 haQ2 ha_x hA_in (hbi_4 _ _ _ _ hA_eq)
              w hw_len (hL4_eq_M₀ ▸ Submodule.subset_span ⟨w, hw_len, rfl⟩) hβ_ne
              s T (fun i => ⟨(hT_rng i).1, by rw [← hn8]; exact (hT_rng i).2⟩) hT_inj hT_same
          -- Helper for dispatching Partition IIb (symmetric in `P₀, P₁, P₂`):
          have hdispatch_IIb : ∀ (Q₀ Q₁ Q₂ : Finset Q),
              Q₀.card = 2 → Q₁.card = 2 → Q₂.card = 2 →
              q₆ ∉ Q₀ → q₆ ∉ Q₁ → q₆ ∉ Q₂ → q₇ ∉ Q₀ → q₇ ∉ Q₁ → q₇ ∉ Q₂ →
              Disjoint Q₀ Q₁ → Disjoint Q₀ Q₂ → Disjoint Q₁ Q₂ →
              ({q₆, q₇} : Finset Q) ∪ Q₀ ∪ Q₁ ∪ Q₂ = Finset.univ →
              A.preimage Q₀ [a] = Q₂ → A.preimage Q₁ [a] = Q₀ → A.preimage Q₂ [a] = Q₁ →
              (∀ r : Fin 4, A_at r = {q₆} ∨ A_at r = {q₇} ∨ A_at r = Q₀ ∨ A_at r = Q₁ ∪ Q₂) → False := by
            intro Q₀ Q₁ Q₂ hQ0c hQ1c hQ2c h60 h61 h62 h70 h71 h72 hQ01 hQ02 hQ12 hQcov haQ0 haQ1 haQ2 hA_eq
            have hA_in : indQ {q₆} ∈ perpSubspace M₀ ∧ indQ {q₇} ∈ perpSubspace M₀ ∧
                indQ Q₀ ∈ perpSubspace M₀ ∧ indQ (Q₁ ∪ Q₂) ∈ perpSubspace M₀ := by
              have hhit : ∀ (X : Finset Q), X.Nonempty →
                  (∀ Y : Finset Q, (Y = {q₆} ∨ Y = {q₇} ∨ Y = Q₀ ∨ Y = Q₁ ∪ Q₂) → Y ≠ X → Disjoint Y X) →
                  ∃ r : Fin 4, A_at r = X := by
                intro X ⟨p, hp⟩ hd; obtain ⟨r, hr⟩ := hA_cov p; refine ⟨r, ?_⟩
                by_contra hne; exact Finset.disjoint_left.mp (hd (A_at r) (hA_eq r) hne) hr hp
              have hd01 : Disjoint ({q₆} : Finset Q) {q₇} := Finset.disjoint_singleton.mpr hq_ne
              have hd02 : Disjoint ({q₆} : Finset Q) Q₀ := Finset.disjoint_singleton_left.mpr h60
              have hd03 : Disjoint ({q₆} : Finset Q) (Q₁ ∪ Q₂) := Finset.disjoint_singleton_left.mpr (by simp [h61, h62])
              have hd12 : Disjoint ({q₇} : Finset Q) Q₀ := Finset.disjoint_singleton_left.mpr h70
              have hd13 : Disjoint ({q₇} : Finset Q) (Q₁ ∪ Q₂) := Finset.disjoint_singleton_left.mpr (by simp [h71, h72])
              have hd23 : Disjoint Q₀ (Q₁ ∪ Q₂) := Finset.disjoint_union_right.mpr ⟨hQ01, hQ02⟩
              obtain ⟨r0, hr0⟩ := hhit {q₆} ⟨q₆, by simp⟩ (fun Y hY hne => by rcases hY with rfl | rfl | rfl | rfl; exact absurd rfl hne; exact hd01.symm; exact hd02.symm; exact hd03.symm)
              obtain ⟨r1, hr1⟩ := hhit {q₇} ⟨q₇, by simp⟩ (fun Y hY hne => by rcases hY with rfl | rfl | rfl | rfl; exact hd01; exact absurd rfl hne; exact hd12.symm; exact hd13.symm)
              obtain ⟨r2, hr2⟩ := hhit Q₀ (Finset.card_pos.mp (by omega)) (fun Y hY hne => by rcases hY with rfl | rfl | rfl | rfl; exact hd02; exact hd12; exact absurd rfl hne; exact hd23.symm)
              obtain ⟨r3, hr3⟩ := hhit (Q₁ ∪ Q₂) (Finset.Nonempty.inl (Finset.card_pos.mp (by omega))) (fun Y hY hne => by rcases hY with rfl | rfl | rfl | rfl; exact hd03; exact hd13; exact hd23; exact absurd rfl hne)
              exact ⟨hr0 ▸ hA_W4 r0, hr1 ▸ hA_W4 r1, hr2 ▸ hA_W4 r2, hr3 ▸ hA_W4 r3⟩
            let v_t : Q → ℚ := fun q => if q ∈ Q₁ then 1 else if q ∈ Q₂ then -1 else 0
            have hv_t_M0 : v_t ∈ M₀ := hmem_M₀_of_atoms v_t fun r => by
              rcases hA_eq r with h | h | h | h <;> rw [h]
              · simp [v_t, h61, h62]
              · simp [v_t, h71, h72]
              · refine Finset.sum_eq_zero fun q hq => by
                  simp [v_t, Finset.disjoint_left.mp hQ01 hq, Finset.disjoint_left.mp hQ02 hq]
              · rw [Finset.sum_union hQ12]
                have s1 : ∑ q ∈ Q₁, v_t q = 2 := by
                  have ht : ∀ q ∈ Q₁, v_t q = 1 := fun q hq => by simp [v_t, hq]
                  rw [Finset.sum_congr rfl ht, Finset.sum_const, hQ1c]; norm_num
                have s2 : ∑ q ∈ Q₂, v_t q = -2 := by
                  have ht : ∀ q ∈ Q₂, v_t q = -1 := fun q hq => by
                    simp [v_t, hq, Finset.disjoint_left.mp hQ12.symm hq]
                  rw [Finset.sum_congr rfl ht, Finset.sum_const, hQ2c]; norm_num
                rw [s1, s2]; norm_num
            have hRa_vt_not : R A [a] v_t ∉ M₀ := by
              intro hmem
              have h0 := hA_in.2.2.1 (R A [a] v_t) hmem
              have hdot : ∑ q : Q, R A [a] v_t q * indQ Q₀ q = ∑ q ∈ Q₀, R A [a] v_t q := by
                calc ∑ q : Q, R A [a] v_t q * indQ Q₀ q
                    = ∑ q : Q, if q ∈ Q₀ then R A [a] v_t q else 0 :=
                      Finset.sum_congr rfl fun q _ => by by_cases h : q ∈ Q₀ <;> simp [indQ, h]
                  _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ Q₀), R A [a] v_t q := (Finset.sum_filter _ _).symm
                  _ = ∑ q ∈ Q₀, R A [a] v_t q := by congr 1; ext q; simp
              have hsum_Ra : ∑ q ∈ Q₀, R A [a] v_t q = ∑ q ∈ Q₂, v_t q := by
                rw [sum_R_preimage, haQ0]
              have s2 : ∑ q ∈ Q₂, v_t q = -2 := by
                have ht : ∀ q ∈ Q₂, v_t q = -1 := fun q hq => by
                  simp [v_t, hq, Finset.disjoint_left.mp hQ12.symm hq]
                rw [Finset.sum_congr rfl ht, Finset.sum_const, hQ2c]; norm_num
              rw [hdot, hsum_Ra, s2] at h0; norm_num at h0
            have hex_w : ∃ w : List α, w.length ≤ 4 ∧ R A [a] (ρ A w) ∉ M₀ := by
              by_contra hall; push_neg at hall
              apply hRa_vt_not
              have hstable : ∀ x : Q → ℚ, x ∈ lengthSpan A 4 → R A [a] x ∈ M₀ := by
                intro x hx
                induction hx using Submodule.span_induction with
                | mem y hy => rcases hy with ⟨w, hw, rfl⟩; exact hall w hw
                | zero => simp
                | add _ _ _ _ ih1 ih2 => rw [map_add]; exact M₀.add_mem ih1 ih2
                | smul _ _ _ ih => rw [map_smul]; exact M₀.smul_mem _ ih
              rw [← hL4_eq_M₀] at hv_t_M0
              exact hstable v_t hv_t_M0
            obtain ⟨w, hw_len, hRa_not⟩ := hex_w
            exact n8_partition_IIb_contra A hbij hn8 M₀ hM₀_dim4 (Bad 0) hBad0_7
              (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩)
              hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
              (fun S hS => (Finset.mem_filter.mp hS).2.2.2) h1_M₀
              q₆ q₇ Q₀ Q₁ Q₂ hq_ne h60 h61 h62 h70 h71 h72 hQ01 hQ02 hQ12 hQcov ha_q67_pre haQ0 haQ1 haQ2
              hA_in w hw_len (hL4_eq_M₀ ▸ Submodule.subset_span ⟨w, hw_len, rfl⟩) hRa_not
          -- **NOW CLASSIFY THE 4 ATOMS INTO PARTITIONS I, IIa, IIb, III!**
          -- Count how many `r : Fin 4` have `A_at r ∩ Cset = ∅`:
          have hA_card_C : ∀ r : Fin 4,
              (A_at r ∩ Cset).card ∈ ({0, 2, 3, 4, 6} : Finset ℕ) := by
            intro r
            rcases hA_inter r with h | h | h | h | h | h | h | h | h | h <;> rw [h]
            · simp
            · simp [hP0_c]
            · simp [hP1_c]
            · simp [hP2_c]
            · simp [hE0_c]
            · simp [hE1_c]
            · rw [Finset.card_union_of_disjoint hP12, hP1_c, hP2_c]; simp
            · rw [Finset.card_union_of_disjoint hP02, hP0_c, hP2_c]; simp
            · rw [Finset.card_union_of_disjoint hP01, hP0_c, hP1_c]; simp
            · simp [hC_card]
          have hsum_C : ∑ r : Fin 4, (A_at r ∩ Cset).card = 6 := by
            rw [← Finset.card_biUnion]
            · have hun : (Finset.univ : Finset (Fin 4)).biUnion (fun r => A_at r ∩ Cset) = Cset := by
                ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
                exact ⟨fun ⟨_, _, hC⟩ => hC, fun hC => by obtain ⟨r, hr⟩ := hA_cov q; exact ⟨r, hr, hC⟩⟩
              rw [hun, hC_card]
            · intro r₁ _ r₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
              exact Finset.disjoint_left.mp (hA_disj r₁ r₂ hne) (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
          -- Any atom with `A_at r ∩ Cset = ∅` must contain `q₆` or `q₇`, so `r = r₆ ∨ r = r₇`!
          have hemp_is_r67 : ∀ r : Fin 4, A_at r ∩ Cset = ∅ → r = r₆ ∨ r = r₇ := by
            intro r hemp
            obtain ⟨q, hq⟩ := hA_ne r
            rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · left; by_contra hne; exact Finset.disjoint_left.mp (hA_disj r r₆ hne) hq hr₆
            · right; by_contra hne; exact Finset.disjoint_left.mp (hA_disj r r₇ hne) hq hr₇
            · exfalso
              have hm : cyc i ∈ A_at r ∩ Cset := Finset.mem_inter.mpr ⟨hq, Finset.mem_image_of_mem cyc (Finset.mem_univ i)⟩
              rw [hemp] at hm; simp at hm
          -- Every atom `r` is completely determined by `A_at r ∩ Cset`, `r = r₆`, and `r = r₇`:
          have hA_recon : ∀ r : Fin 4,
              A_at r = (if r = r₆ then ({q₆} : Finset Q) else ∅) ∪
                (if r = r₇ then {q₇} else ∅) ∪ (A_at r ∩ Cset) := by
            intro r; ext q; simp only [Finset.mem_union, Finset.mem_inter]
            rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
            · constructor
              · intro hq; have hr : r = r₆ := by by_contra hne; exact Finset.disjoint_left.mp (hA_disj r r₆ hne) hq hr₆
                left; left; simp [hr]
              · rintro ((h | h) | h)
                · by_cases hr : r = r₆
                  · rw [hr]
                    exact hr₆
                  · simp [hr] at h
                · by_cases hr : r = r₇
                  · rw [if_pos hr, Finset.mem_singleton] at h; exact absurd h hq_ne
                  · simp [hr] at h
                · exact absurd h.2 hq6_notC
            · constructor
              · intro hq; have hr : r = r₇ := by by_contra hne; exact Finset.disjoint_left.mp (hA_disj r r₇ hne) hq hr₇
                left; right; simp [hr]
              · rintro ((h | h) | h)
                · by_cases hr : r = r₆
                  · rw [if_pos hr, Finset.mem_singleton] at h; exact absurd h.symm hq_ne
                  · simp [hr] at h
                · by_cases hr : r = r₇
                  · rw [hr]
                    exact hr₇
                  · simp [hr] at h
                · exact absurd h.2 hq7_notC
            · have hc_mem : cyc i ∈ Cset := Finset.mem_image_of_mem cyc (Finset.mem_univ i)
              have hne6 : cyc i ≠ q₆ := fun h => hq6_notC (h ▸ hc_mem)
              have hne7 : cyc i ≠ q₇ := fun h => hq7_notC (h ▸ hc_mem)
              constructor
              · intro hq; right; exact ⟨hq, hc_mem⟩
              · rintro ((h | h) | h)
                · by_cases hr : r = r₆ <;> simp [hr, hne6] at h
                · by_cases hr : r = r₇ <;> simp [hr, hne7] at h
                · exact h.1
          -- Case split on how many of `r₆, r₇` have `A_at r ∩ Cset = ∅`:
          by_cases h6e : A_at r₆ ∩ Cset = ∅
          · by_cases h7e : A_at r₇ ∩ Cset = ∅
            · by_cases hr67 : r₆ = r₇
              · -- **PARTITION I:** `r₆ = r₇`, `A_at r₆ = {q₆, q₇}`, and the other 3 atoms are `P₀, P₁, P₂`!
                have hA6_eq : A_at r₆ = {q₆, q₇} := by rw [hA_recon r₆, h6e, hr67]; ext q; simp [or_comm]
                have hother_2 : ∀ r : Fin 4, r ≠ r₆ → (A_at r ∩ Cset).card = 2 := by
                  have hall_ge2 : ∀ r : Fin 4, r ≠ r₆ → 2 ≤ (A_at r ∩ Cset).card := by
                    intro r hr
                    have hne0 : A_at r ∩ Cset ≠ ∅ := fun he => by
                      rcases hemp_is_r67 r he with rfl | rfl
                      · exact hr rfl
                      · exact hr hr67.symm
                    have hm := hA_card_C r; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    have hpos : 0 < (A_at r ∩ Cset).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                    rcases hm with h | h | h | h | h <;> omega
                  have hsum_er : ∑ r ∈ (Finset.univ : Finset (Fin 4)).erase r₆, (A_at r ∩ Cset).card = 6 := by
                    have hsp := Finset.add_sum_erase Finset.univ (fun r : Fin 4 => (A_at r ∩ Cset).card) (Finset.mem_univ r₆)
                    rw [h6e, Finset.card_empty, zero_add] at hsp; omega
                  intro r hr
                  have hmem : r ∈ (Finset.univ : Finset (Fin 4)).erase r₆ := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
                  have hsp := Finset.add_sum_erase _ (fun x : Fin 4 => (A_at x ∩ Cset).card) hmem
                  have hrest : 4 ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, (A_at x ∩ Cset).card := by
                    have h2s : ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, 2 = 4 := by
                      rw [Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ r₆)]
                      simp
                    calc 4 = ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, 2 := h2s.symm
                      _ ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, (A_at x ∩ Cset).card :=
                        Finset.sum_le_sum fun x hx =>
                          hall_ge2 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
                  have hge := hall_ge2 r hr; omega
                have hA_set : ∀ r : Fin 4, A_at r = {q₆, q₇} ∨ A_at r = P₀ ∨ A_at r = P₁ ∨ A_at r = P₂ := by
                  intro r; by_cases hr : r = r₆
                  · left; rw [hr, hA6_eq]
                  · have h2 := hother_2 r hr
                    have hrec : A_at r = A_at r ∩ Cset := by
                      have hne7 : r ≠ r₇ := hr67 ▸ hr
                      rw [hA_recon r]; simp [hr, hne7]
                    rcases hA_inter r with h | h | h | h | h | h | h | h | h | h
                    · rw [h] at h2; simp at h2
                    · right; left; rw [hrec, h]
                    · right; right; left; rw [hrec, h]
                    · right; right; right; rw [hrec, h]
                    · rw [h, hE0_c] at h2; omega
                    · rw [h, hE1_c] at h2; omega
                    · rw [h, Finset.card_union_of_disjoint hP12, hP1_c, hP2_c] at h2; omega
                    · rw [h, Finset.card_union_of_disjoint hP02, hP0_c, hP2_c] at h2; omega
                    · rw [h, Finset.card_union_of_disjoint hP01, hP0_c, hP1_c] at h2; omega
                    · rw [h, hC_card] at h2; omega
                obtain ⟨w5, hw5_len, hw5_not⟩ := hex_w5
                have hw5_ne : (∑ q ∈ ({q₆, q₇} : Finset Q), ρ A w5 q) ≠ 0 ∨ (∑ q ∈ P₀, ρ A w5 q) ≠ 0 ∨
                    (∑ q ∈ P₁, ρ A w5 q) ≠ 0 ∨ (∑ q ∈ P₂, ρ A w5 q) ≠ 0 := by
                  by_contra h0; push_neg at h0
                  apply hw5_not; apply hmem_M₀_of_atoms; intro r
                  rcases hA_set r with h | h | h | h <;> rw [h]
                  · exact h0.1
                  · exact h0.2.1
                  · exact h0.2.2.1
                  · exact h0.2.2.2
                refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
                intro s T hT_rng hT_inj hT_same; rw [hn8]
                exact n8_partition_I_cap A hbij Bad hmono
                  (fun S hS => (Finset.mem_filter.mp hS).2.2.2) hBad2_le1
                  {q₆, q₇} P₀ P₁ P₂ (Finset.card_pair hq_ne) hP0_c hP1_c hP2_c
                  (by simp [Finset.disjoint_left, hq6_P0, hq7_P0])
                  (by simp [Finset.disjoint_left, hq6_P1, hq7_P1])
                  (by simp [Finset.disjoint_left, hq6_P2, hq7_P2])
                  hP01 hP02 hP12 hcov_P ha_q67_pre haP0 haP1 haP2
                  (hbi_4 _ _ _ _ hA_set) hBad0_7 hBad0_ge2
                  (fun S hS => (Finset.mem_filter.mp hS).2.2.1) w5 hw5_len hw5_ne
                  s T (fun i => ⟨(hT_rng i).1, by rw [← hn8]; exact (hT_rng i).2⟩) hT_inj hT_same
              · -- **PARTITIONS IIa OR IIb:** `r₆ ≠ r₇`, `A_at r₆ = {q₆}`, `A_at r₇ = {q₇}`,
                -- and the other 2 atoms partition `Cset` into `(E₀, E₁)` OR `(P_i, Cset \ P_i)`!
                have hA6_eq : A_at r₆ = {q₆} := by rw [hA_recon r₆, h6e]; simp [hr67]
                have hA7_eq : A_at r₇ = {q₇} := by rw [hA_recon r₇, h7e]; simp [Ne.symm hr67]
                -- Pick one of the two remaining indices `r_a ≠ r₆, r₇`:
                have hex_ra : ∃ r_a : Fin 4, r_a ≠ r₆ ∧ r_a ≠ r₇ := by
                  have hc2 : (((Finset.univ : Finset (Fin 4)).erase r₆).erase r₇).card = 2 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hr67, Finset.mem_univ r₇⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ r₆)]; simp
                  obtain ⟨r_a, hra⟩ := Finset.card_pos.mp (by rw [hc2]; decide)
                  exact ⟨r_a, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hra), Finset.ne_of_mem_erase hra⟩
                obtain ⟨r_a, hra6, hra7⟩ := hex_ra
                have hra_subC : A_at r_a = A_at r_a ∩ Cset := by rw [hA_recon r_a]; simp [hra6, hra7]
                have hother_compl : ∀ r : Fin 4, r ≠ r₆ → r ≠ r₇ → r ≠ r_a → A_at r = Cset \ A_at r_a := by
                  intro r hr6 hr7 hra
                  have hr_subC : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [hr6, hr7]
                  ext q; simp only [Finset.mem_sdiff]
                  constructor
                  · intro hqr
                    refine ⟨(Finset.mem_inter.mp (hr_subC ▸ hqr)).2,
                      fun hqa => Finset.disjoint_left.mp (hA_disj r r_a hra) hqr hqa⟩
                  · rintro ⟨hqC, hna⟩
                    obtain ⟨r', hr'⟩ := hA_cov q
                    have hne6 : r' ≠ r₆ := fun h => by
                      rw [h, hA6_eq, Finset.mem_singleton] at hr'; exact hq6_notC (hr' ▸ hqC)
                    have hne7 : r' ≠ r₇ := fun h => by
                      rw [h, hA7_eq, Finset.mem_singleton] at hr'; exact hq7_notC (hr' ▸ hqC)
                    have hnea : r' ≠ r_a := fun h => hna (h ▸ hr')
                    have hrr' : r' = r := by
                      have hc1 : ((((Finset.univ : Finset (Fin 4)).erase r₆).erase r₇).erase r_a).card = 1 := by
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hra7, Finset.mem_erase.mpr ⟨hra6, Finset.mem_univ r_a⟩⟩),
                          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hr67, Finset.mem_univ r₇⟩),
                          Finset.card_erase_of_mem (Finset.mem_univ r₆)]; simp
                      have hm1 : r' ∈ (((Finset.univ : Finset (Fin 4)).erase r₆).erase r₇).erase r_a :=
                        Finset.mem_erase.mpr ⟨hnea, Finset.mem_erase.mpr ⟨hne7, Finset.mem_erase.mpr ⟨hne6, Finset.mem_univ r'⟩⟩⟩
                      have hm2 : r ∈ (((Finset.univ : Finset (Fin 4)).erase r₆).erase r₇).erase r_a :=
                        Finset.mem_erase.mpr ⟨hra, Finset.mem_erase.mpr ⟨hr7, Finset.mem_erase.mpr ⟨hr6, Finset.mem_univ r⟩⟩⟩
                      exact Finset.card_le_one.mp (le_of_eq hc1) r' hm1 r hm2
                    exact hrr' ▸ hr'
                have hC_sdiff_P0 : Cset \ P₀ = P₁ ∪ P₂ := by
                  ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                  · simp [hq6_notC, hq6_P1, hq6_P2]
                  · simp [hq7_notC, hq7_P1, hq7_P2]
                  · fin_cases i <;> simp [Cset, P₀, P₁, P₂, hcyc_eq]
                have hC_sdiff_P1 : Cset \ P₁ = P₂ ∪ P₀ := by
                  ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                  · simp [hq6_notC, hq6_P0, hq6_P2]
                  · simp [hq7_notC, hq7_P0, hq7_P2]
                  · fin_cases i <;> simp [Cset, P₀, P₁, P₂, hcyc_eq]
                have hC_sdiff_P2 : Cset \ P₂ = P₀ ∪ P₁ := by
                  ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                  · simp [hq6_notC, hq6_P0, hq6_P1]
                  · simp [hq7_notC, hq7_P0, hq7_P1]
                  · fin_cases i <;> simp [Cset, P₀, P₁, P₂, hcyc_eq]
                have hC_sdiff_E0 : Cset \ E₀ = E₁ := by
                  ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                  · simp [hq6_notC, hq6_E1]
                  · simp [hq7_notC, hq7_E1]
                  · fin_cases i <;> simp [Cset, E₀, E₁, hcyc_eq]
                have hC_sdiff_E1 : Cset \ E₁ = E₀ := by
                  ext q; rcases hcov8 q with rfl | rfl | ⟨i, rfl⟩
                  · simp [hq6_notC, hq6_E0]
                  · simp [hq7_notC, hq7_E0]
                  · fin_cases i <;> simp [Cset, E₀, E₁, hcyc_eq]
                have hP0_subC : P₀ ⊆ Cset := by
                  intro q hq
                  simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact hcyc_mem 0
                  · exact hcyc_mem 3
                have hP1_subC : P₁ ⊆ Cset := by
                  intro q hq
                  simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact hcyc_mem 1
                  · exact hcyc_mem 4
                have hP2_subC : P₂ ⊆ Cset := by
                  intro q hq
                  simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact hcyc_mem 2
                  · exact hcyc_mem 5
                have hC_sdiff_P12 : Cset \ (P₁ ∪ P₂) = P₀ := by
                  rw [← hC_sdiff_P0, Finset.sdiff_sdiff_eq_self hP0_subC]
                have hC_sdiff_P02 : Cset \ (P₀ ∪ P₂) = P₁ := by
                  rw [Finset.union_comm, ← hC_sdiff_P1, Finset.sdiff_sdiff_eq_self hP1_subC]
                have hC_sdiff_P01 : Cset \ (P₀ ∪ P₁) = P₂ := by
                  rw [← hC_sdiff_P2, Finset.sdiff_sdiff_eq_self hP2_subC]
                -- Check all 10 cases of `hA_inter r_a`:
                rcases hA_inter r_a with h | h | h | h | h | h | h | h | h | h
                · exfalso; rcases hemp_is_r67 r_a h with rfl | rfl; exact hra6 rfl; exact hra7 rfl
                · exfalso; apply hdispatch_IIb P₀ P₁ P₂ hP0_c hP1_c hP2_c hq6_P0 hq6_P1 hq6_P2 hq7_P0 hq7_P1 hq7_P2 hP01 hP02 hP12 hcov_P haP0 haP1 haP2
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; left; rw [h3, hra_subC, h]
                  right; right; right; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P0]
                · exfalso; apply hdispatch_IIb P₁ P₂ P₀ hP1_c hP2_c hP0_c hq6_P1 hq6_P2 hq6_P0 hq7_P1 hq7_P2 hq7_P0 hP12 hP01.symm hP02.symm (by rw [← hcov_P]; ac_rfl) haP1 haP2 haP0
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; left; rw [h3, hra_subC, h]
                  right; right; right; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P1]
                · exfalso; apply hdispatch_IIb P₂ P₀ P₁ hP2_c hP0_c hP1_c hq6_P2 hq6_P0 hq6_P1 hq7_P2 hq7_P0 hq7_P1 hP02.symm hP12.symm hP01 (by rw [← hcov_P]; ac_rfl) haP2 haP0 haP1
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; left; rw [h3, hra_subC, h]
                  right; right; right; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P2]
                · -- **Partition IIa (`A_at r_a = E₀`):**
                  have hA_set : ∀ r : Fin 4, A_at r = {q₆} ∨ A_at r = {q₇} ∨ A_at r = E₀ ∨ A_at r = E₁ := by
                    intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                    by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                    by_cases h3 : r = r_a; · right; right; left; rw [h3, hra_subC, h]
                    right; right; right; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_E0]
                  obtain ⟨w5, hw5_len, hw5_not⟩ := hex_w5
                  have hw5_ne : ρ A w5 q₆ ≠ 0 ∨ ρ A w5 q₇ ≠ 0 ∨ (∑ q ∈ E₀, ρ A w5 q) ≠ 0 ∨ (∑ q ∈ E₁, ρ A w5 q) ≠ 0 := by
                    by_contra h0; push_neg at h0; apply hw5_not; apply hmem_M₀_of_atoms; intro r
                    rcases hA_set r with h' | h' | h' | h' <;> rw [h']
                    · simpa using h0.1
                    · simpa using h0.2.1
                    · exact h0.2.2.1
                    · exact h0.2.2.2
                  refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
                  intro s T hT_rng hT_inj hT_same; rw [hn8]
                  exact n8_partition_IIa_cap A hsync hbal hn8 Bad hmono horbit
                    (fun S hS => (Finset.mem_filter.mp hS).2.2.2) (fun S hS => (hBad_perp 0 S hS).2.2)
                    hBad0_7 hBad0_ge2 (fun S hS => (Finset.mem_filter.mp hS).2.2.1)
                    q₆ q₇ E₀ E₁ hq_ne hE0_c hE1_c hq6_E0 hq6_E1 hq7_E0 hq7_E1 hE01 hcov_E haE0 haE1
                    ha_q67 (hbi_4 _ _ _ _ hA_set) hL6_sep
                    (fun c hc => hnot_single_C c (by
                      rcases Finset.mem_union.mp hc with h0 | h1
                      · simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at h0
                        rcases h0 with rfl | rfl | rfl
                        · exact hcyc_mem 0
                        · exact hcyc_mem 2
                        · exact hcyc_mem 4
                      · simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at h1
                        rcases h1 with rfl | rfl | rfl
                        · exact hcyc_mem 1
                        · exact hcyc_mem 3
                        · exact hcyc_mem 5))
                    w5 hw5_len hw5_ne
                    s T (fun i => ⟨(hT_rng i).1, by rw [← hn8]; exact (hT_rng i).2⟩) hT_inj hT_same
                · -- **Partition IIa (`A_at r_a = E₁`):**
                  have hA_set : ∀ r : Fin 4, A_at r = {q₆} ∨ A_at r = {q₇} ∨ A_at r = E₀ ∨ A_at r = E₁ := by
                    intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                    by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                    by_cases h3 : r = r_a; · right; right; right; rw [h3, hra_subC, h]
                    right; right; left; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_E1]
                  obtain ⟨w5, hw5_len, hw5_not⟩ := hex_w5
                  have hw5_ne : ρ A w5 q₆ ≠ 0 ∨ ρ A w5 q₇ ≠ 0 ∨ (∑ q ∈ E₀, ρ A w5 q) ≠ 0 ∨ (∑ q ∈ E₁, ρ A w5 q) ≠ 0 := by
                    by_contra h0; push_neg at h0; apply hw5_not; apply hmem_M₀_of_atoms; intro r
                    rcases hA_set r with h' | h' | h' | h' <;> rw [h']
                    · simpa using h0.1
                    · simpa using h0.2.1
                    · exact h0.2.2.1
                    · exact h0.2.2.2
                  refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
                  intro s T hT_rng hT_inj hT_same; rw [hn8]
                  exact n8_partition_IIa_cap A hsync hbal hn8 Bad hmono horbit
                    (fun S hS => (Finset.mem_filter.mp hS).2.2.2) (fun S hS => (hBad_perp 0 S hS).2.2)
                    hBad0_7 hBad0_ge2 (fun S hS => (Finset.mem_filter.mp hS).2.2.1)
                    q₆ q₇ E₀ E₁ hq_ne hE0_c hE1_c hq6_E0 hq6_E1 hq7_E0 hq7_E1 hE01 hcov_E haE0 haE1
                    ha_q67 (hbi_4 _ _ _ _ hA_set) hL6_sep
                    (fun c hc => hnot_single_C c (by
                      rcases Finset.mem_union.mp hc with h0 | h1
                      · simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at h0
                        rcases h0 with rfl | rfl | rfl
                        · exact hcyc_mem 0
                        · exact hcyc_mem 2
                        · exact hcyc_mem 4
                      · simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at h1
                        rcases h1 with rfl | rfl | rfl
                        · exact hcyc_mem 1
                        · exact hcyc_mem 3
                        · exact hcyc_mem 5))
                    w5 hw5_len hw5_ne
                    s T (fun i => ⟨(hT_rng i).1, by rw [← hn8]; exact (hT_rng i).2⟩) hT_inj hT_same
                · exfalso; apply hdispatch_IIb P₀ P₁ P₂ hP0_c hP1_c hP2_c hq6_P0 hq6_P1 hq6_P2 hq7_P0 hq7_P1 hq7_P2 hP01 hP02 hP12 hcov_P haP0 haP1 haP2
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; right; rw [h3, hra_subC, h]
                  right; right; left; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P12]
                · exfalso; apply hdispatch_IIb P₁ P₂ P₀ hP1_c hP2_c hP0_c hq6_P1 hq6_P2 hq6_P0 hq7_P1 hq7_P2 hq7_P0 hP12 hP01.symm hP02.symm (by rw [← hcov_P]; ac_rfl) haP1 haP2 haP0
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; right; rw [h3, hra_subC, h, Finset.union_comm]
                  right; right; left; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P02]
                · exfalso; apply hdispatch_IIb P₂ P₀ P₁ hP2_c hP0_c hP1_c hq6_P2 hq6_P0 hq6_P1 hq7_P2 hq7_P0 hq7_P1 hP02.symm hP12.symm hP01 (by rw [← hcov_P]; ac_rfl) haP2 haP0 haP1
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA7_eq]
                  by_cases h3 : r = r_a; · right; right; right; rw [h3, hra_subC, h]
                  right; right; left; rw [hother_compl r h1 h2 h3, hra_subC, h, hC_sdiff_P01]
                · -- `A_at r_a = Cset` forces the 4th atom to be `∅`, contradicting `hA_ne`!
                  exfalso
                  have hc1 : ((((Finset.univ : Finset (Fin 4)).erase r₆).erase r₇).erase r_a).card = 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hra7, Finset.mem_erase.mpr ⟨hra6, Finset.mem_univ r_a⟩⟩),
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hr67, Finset.mem_univ r₇⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ r₆)]; simp
                  obtain ⟨r_b, hrb⟩ := Finset.card_pos.mp (by rw [hc1]; decide)
                  have hrb_a := Finset.ne_of_mem_erase hrb
                  have hrb_7 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hrb)
                  have hrb_6 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrb))
                  have hemp : A_at r_b = ∅ := by rw [hother_compl r_b hrb_6 hrb_7 hrb_a, hra_subC, h, Finset.sdiff_self]
                  exact (hA_ne r_b).ne_empty hemp
            · -- **PARTITION III (`A_at r₆ = {q₆}`, `A_at r₇ = insert q₇ P_i`, others `P_{i+1}, P_{i+2}`):**
              have hr67 : r₆ ≠ r₇ := fun h => h7e (h ▸ h6e)
              have hA6_eq : A_at r₆ = {q₆} := by rw [hA_recon r₆, h6e]; simp [hr67]
              have hall_2 : ∀ r : Fin 4, r ≠ r₆ → (A_at r ∩ Cset).card = 2 := by
                have hall_ge2 : ∀ r : Fin 4, r ≠ r₆ → 2 ≤ (A_at r ∩ Cset).card := by
                  intro r hr
                  have hne0 : A_at r ∩ Cset ≠ ∅ := fun he => by
                    rcases hemp_is_r67 r he with h | h
                    · exact hr h
                    · exact h7e (h ▸ he)
                  have hm := hA_card_C r; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  have hpos : 0 < (A_at r ∩ Cset).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                  rcases hm with h | h | h | h | h <;> omega
                have hsum_er : ∑ r ∈ (Finset.univ : Finset (Fin 4)).erase r₆, (A_at r ∩ Cset).card = 6 := by
                  have hsp := Finset.add_sum_erase Finset.univ (fun r : Fin 4 => (A_at r ∩ Cset).card) (Finset.mem_univ r₆)
                  rw [h6e, Finset.card_empty, zero_add] at hsp; omega
                intro r hr
                have hmem : r ∈ (Finset.univ : Finset (Fin 4)).erase r₆ := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
                have hsp := Finset.add_sum_erase _ (fun x : Fin 4 => (A_at x ∩ Cset).card) hmem
                have hrest : 4 ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, (A_at x ∩ Cset).card := by
                  have h2s : ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, 2 = 4 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ r₆)]; simp
                  calc 4 = ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, 2 := h2s.symm
                    _ ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₆).erase r, (A_at x ∩ Cset).card :=
                      Finset.sum_le_sum fun x hx => hall_ge2 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
                have hge := hall_ge2 r hr; omega
              have hP_of_c2 : ∀ r : Fin 4, r ≠ r₆ → A_at r ∩ Cset = P₀ ∨ A_at r ∩ Cset = P₁ ∨ A_at r ∩ Cset = P₂ := by
                intro r hr; have h2 := hall_2 r hr
                rcases hA_inter r with h | h | h | h | h | h | h | h | h | h
                · rw [h] at h2; simp at h2
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · rw [h, hE0_c] at h2; omega
                · rw [h, hE1_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP12, hP1_c, hP2_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP02, hP0_c, hP2_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP01, hP0_c, hP1_c] at h2; omega
                · rw [h, hC_card] at h2; omega
              rcases hP_of_c2 r₇ hr67.symm with h7P | h7P | h7P
              · exact hdispatch_III q₆ q₇ P₀ P₁ P₂ hq_ne hP0_c hP1_c hP2_c hq6_P0 hq6_P1 hq6_P2 hq7_P0 hq7_P1 hq7_P2 hP01 hP02 hP12 hcov_P haP0 haP1 haP2 ha_q67 (by
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA_recon r₇, h7P]; simp [Ne.symm hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · exfalso; obtain ⟨p, hp0⟩ := Finset.card_pos.mp (by omega : 0 < P₀.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₇ h2) (hrec.symm ▸ hp.symm ▸ hp0) (by rw [hA_recon r₇, h7P]; simp [hp0])
                  · right; right; left; rw [hrec, hp]
                  · right; right; right; rw [hrec, hp])
              · exact hdispatch_III q₆ q₇ P₁ P₂ P₀ hq_ne hP1_c hP2_c hP0_c hq6_P1 hq6_P2 hq6_P0 hq7_P1 hq7_P2 hq7_P0 hP12 hP01.symm hP02.symm (by rw [← hcov_P]; ac_rfl) haP1 haP2 haP0 ha_q67 (by
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA_recon r₇, h7P]; simp [Ne.symm hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · right; right; right; rw [hrec, hp]
                  · exfalso; obtain ⟨p, hp1⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₇ h2) (hrec.symm ▸ hp.symm ▸ hp1) (by rw [hA_recon r₇, h7P]; simp [hp1])
                  · right; right; left; rw [hrec, hp])
              · exact hdispatch_III q₆ q₇ P₂ P₀ P₁ hq_ne hP2_c hP0_c hP1_c hq6_P2 hq6_P0 hq6_P1 hq7_P2 hq7_P0 hq7_P1 hP02.symm hP12.symm hP01 (by rw [← hcov_P]; ac_rfl) haP2 haP0 haP1 ha_q67 (by
                  intro r; by_cases h1 : r = r₆; · left; rw [h1, hA6_eq]
                  by_cases h2 : r = r₇; · right; left; rw [h2, hA_recon r₇, h7P]; simp [Ne.symm hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · right; right; left; rw [hrec, hp]
                  · right; right; right; rw [hrec, hp]
                  · exfalso; obtain ⟨p, hp2⟩ := Finset.card_pos.mp (by omega : 0 < P₂.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₇ h2) (hrec.symm ▸ hp.symm ▸ hp2) (by rw [hA_recon r₇, h7P]; simp [hp2]))
          · by_cases h7e : A_at r₇ ∩ Cset = ∅
            · -- **PARTITION III (symmetric: `A_at r₇ = {q₇}`, `A_at r₆ = insert q₆ P_i`):**
              have hr67 : r₆ ≠ r₇ := fun h => h6e (h ▸ h7e)
              have hA7_eq : A_at r₇ = {q₇} := by rw [hA_recon r₇, h7e]; simp [Ne.symm hr67]
              have ha_q76 : (A.step q₇ a = q₇ ∧ A.step q₆ a = q₆) ∨ (A.step q₇ a = q₆ ∧ A.step q₆ a = q₇) := by
                rcases ha_q67 with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩
              have hall_2 : ∀ r : Fin 4, r ≠ r₇ → (A_at r ∩ Cset).card = 2 := by
                have hall_ge2 : ∀ r : Fin 4, r ≠ r₇ → 2 ≤ (A_at r ∩ Cset).card := by
                  intro r hr
                  have hne0 : A_at r ∩ Cset ≠ ∅ := fun he => by
                    rcases hemp_is_r67 r he with h | h
                    · exact h6e (h ▸ he)
                    · exact hr h
                  have hm := hA_card_C r; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  have hpos : 0 < (A_at r ∩ Cset).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                  rcases hm with h | h | h | h | h <;> omega
                have hsum_er : ∑ r ∈ (Finset.univ : Finset (Fin 4)).erase r₇, (A_at r ∩ Cset).card = 6 := by
                  have hsp := Finset.add_sum_erase Finset.univ (fun r : Fin 4 => (A_at r ∩ Cset).card) (Finset.mem_univ r₇)
                  rw [h7e, Finset.card_empty, zero_add] at hsp; omega
                intro r hr
                have hmem : r ∈ (Finset.univ : Finset (Fin 4)).erase r₇ := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
                have hsp := Finset.add_sum_erase _ (fun x : Fin 4 => (A_at x ∩ Cset).card) hmem
                have hrest : 4 ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₇).erase r, (A_at x ∩ Cset).card := by
                  have h2s : ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₇).erase r, 2 = 4 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ r₇)]; simp
                  calc 4 = ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase r₇).erase r, 2 := h2s.symm
                    _ ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 4)).erase r₇).erase r, (A_at x ∩ Cset).card :=
                      Finset.sum_le_sum fun x hx => hall_ge2 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
                have hge := hall_ge2 r hr; omega
              have hP_of_c2 : ∀ r : Fin 4, r ≠ r₇ → A_at r ∩ Cset = P₀ ∨ A_at r ∩ Cset = P₁ ∨ A_at r ∩ Cset = P₂ := by
                intro r hr; have h2 := hall_2 r hr
                rcases hA_inter r with h | h | h | h | h | h | h | h | h | h
                · rw [h] at h2; simp at h2
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · rw [h, hE0_c] at h2; omega
                · rw [h, hE1_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP12, hP1_c, hP2_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP02, hP0_c, hP2_c] at h2; omega
                · rw [h, Finset.card_union_of_disjoint hP01, hP0_c, hP1_c] at h2; omega
                · rw [h, hC_card] at h2; omega
              rcases hP_of_c2 r₆ hr67 with h6P | h6P | h6P
              · exact hdispatch_III q₇ q₆ P₀ P₁ P₂ hq_ne.symm hP0_c hP1_c hP2_c hq7_P0 hq7_P1 hq7_P2 hq6_P0 hq6_P1 hq6_P2 hP01 hP02 hP12 (by rw [Finset.pair_comm, hcov_P]) haP0 haP1 haP2 ha_q76 (by
                  intro r; by_cases h1 : r = r₇; · left; rw [h1, hA7_eq]
                  by_cases h2 : r = r₆; · right; left; rw [h2, hA_recon r₆, h6P]; simp [hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · exfalso; obtain ⟨p, hp0⟩ := Finset.card_pos.mp (by omega : 0 < P₀.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₆ h2) (hrec.symm ▸ hp.symm ▸ hp0) (by rw [hA_recon r₆, h6P]; simp [hp0])
                  · right; right; left; rw [hrec, hp]
                  · right; right; right; rw [hrec, hp])
              · exact hdispatch_III q₇ q₆ P₁ P₂ P₀ hq_ne.symm hP1_c hP2_c hP0_c hq7_P1 hq7_P2 hq7_P0 hq6_P1 hq6_P2 hq6_P0 hP12 hP01.symm hP02.symm (by rw [Finset.pair_comm, ← hcov_P]; ac_rfl) haP1 haP2 haP0 ha_q76 (by
                  intro r; by_cases h1 : r = r₇; · left; rw [h1, hA7_eq]
                  by_cases h2 : r = r₆; · right; left; rw [h2, hA_recon r₆, h6P]; simp [hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · right; right; right; rw [hrec, hp]
                  · exfalso; obtain ⟨p, hp1⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₆ h2) (hrec.symm ▸ hp.symm ▸ hp1) (by rw [hA_recon r₆, h6P]; simp [hp1])
                  · right; right; left; rw [hrec, hp])
              · exact hdispatch_III q₇ q₆ P₂ P₀ P₁ hq_ne.symm hP2_c hP0_c hP1_c hq7_P2 hq7_P0 hq7_P1 hq6_P2 hq6_P0 hq6_P1 hP02.symm hP12.symm hP01 (by rw [Finset.pair_comm, ← hcov_P]; ac_rfl) haP2 haP0 haP1 ha_q76 (by
                  intro r; by_cases h1 : r = r₇; · left; rw [h1, hA7_eq]
                  by_cases h2 : r = r₆; · right; left; rw [h2, hA_recon r₆, h6P]; simp [hr67]
                  have hrec : A_at r = A_at r ∩ Cset := by rw [hA_recon r]; simp [h1, h2]
                  rcases hP_of_c2 r h1 with hp | hp | hp
                  · right; right; left; rw [hrec, hp]
                  · right; right; right; rw [hrec, hp]
                  · exfalso; obtain ⟨p, hp2⟩ := Finset.card_pos.mp (by omega : 0 < P₂.card)
                    exact Finset.disjoint_left.mp (hA_disj r r₆ h2) (hrec.symm ▸ hp.symm ▸ hp2) (by rw [hA_recon r₆, h6P]; simp [hp2]))
            · -- Impossible: 0 atoms have `A_at r ∩ Cset = ∅` ⇒ `∑ (A_at r ∩ Cset).card ≥ 4 * 2 = 8 > 6`!
              exfalso
              have hall_ge2 : ∀ r : Fin 4, 2 ≤ (A_at r ∩ Cset).card := by
                intro r
                have hne0 : A_at r ∩ Cset ≠ ∅ := fun he => by
                  rcases hemp_is_r67 r he with h | h
                  · exact h6e (h ▸ he)
                  · exact h7e (h ▸ he)
                have hm := hA_card_C r; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                have hpos : 0 < (A_at r ∩ Cset).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                rcases hm with h | h | h | h | h <;> omega
              have hge8 : 8 ≤ ∑ r : Fin 4, (A_at r ∩ Cset).card := by
                calc (8 : ℕ) = ∑ _r : Fin 4, 2 := by simp
                  _ ≤ ∑ r : Fin 4, (A_at r ∩ Cset).card := Finset.sum_le_sum fun r _ => hall_ge2 r
              omega

end OrderSixN8

/-! ### Complete Unconditional All-`n` Order-6 Balanced Černý Theorem -/

/-- **COMPLETE UNCONDITIONAL ORDER-6 BALANCED ČERNÝ THEOREM (ALL `n`!):**
Every synchronizing automaton on any nonempty finite state space `Q` (for EVERY `n = |Q| ≥ 1`
and EVERY alphabet `α`) that is cycle-balanced for a permutation `a` of order `6`
(`∀ q, A.eval q (List.replicate 6 a) = q`) admits a synchronizing word of length `≤ (|Q| - 1)^2`! -/
theorem order_six_balanced_cerny_all_n [Nonempty Q] {α : Type*}
    [Fintype Q] [DecidableEq Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  by_cases hn7 : Fintype.card Q = 7
  · exact order_six_n7_complete A hsync a hord hbal hn7
  · by_cases hn8 : Fintype.card Q = 8
    · exact order_six_n8_complete A hsync a hord hbal hn8
    · exact order_six_balanced_cerny_ge_9 A hsync a hord hbal (by omega)

end Cerny.OrderSixAllN
