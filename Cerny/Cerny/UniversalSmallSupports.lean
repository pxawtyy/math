import Cerny.NewDiscoveries
import Cerny.OrderSixAllN

/-!
# Universal Closure of Small Cyclotomic Supports (`{4}`, `{2,4}`, `{6}`, `{2,6}`) for Any Order

Formalizes **Discovery A**: for any synchronizing automaton balanced by a bijection `a` of
*arbitrary* order:
- `order_any_phi2_phi6_balanced_cerny`: if `R[a]^3 + I = 0` on `K₀'(A, a)` (i.e. `K₀' ⊆ V₂ ⊕ V₆`),
  then `A` has a synchronizing word of length `≤ (n - 1)^2` for ALL `n ≥ 1`.
- `order_any_phi2_phi4_balanced_cerny`: if `R[a]^3 + R[a]^2 + R[a] + I = 0` on `K₀'(A, a)`
  (i.e. `K₀' ⊆ V₂ ⊕ V₄`), then `A` has a synchronizing word of length `≤ (n - 1)^2` for ALL `n ≥ 1`.

In particular, this closes supports `{6}` and `{2, 6}` of Order 12 for ALL `n ≥ 1`
(advancing Order 12 from 19/31 to 21/31 supports).
-/

namespace Cerny.UniversalSmallSupports

open Cerny Cerny.Linear BalancedPermutations Cerny.PreimageOrbitGrowth
open Cerny.NewDiscoveries Cerny.OrderSixAllN
open scoped BigOperators

section Helpers

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- In a bijection `q ↦ A.step q a`, `A.eval q (List.replicate k a)` equals `q` whenever
`(orbit A a q).card ∣ k`. -/
private lemma eval_replicate_eq_self_of_orbit_card_dvd (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (q : Q) {k : ℕ} (hdvd : (orbit A a q).card ∣ k) :
    A.eval q (List.replicate k a) = q := by
  classical
  let f : Q → Q := fun p => A.step p a
  have hstep_pow : ∀ m : ℕ, A.eval q (List.replicate m a) = (f^[m]) q := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ', Aut.eval_append, Aut.eval_singleton, ih, Function.iterate_succ_apply']
  have hper : A.eval q (List.replicate (orbit A a q).card a) = q := by
    have hinj : Function.Injective f := hbij.1
    have hfin : ∃ i j : ℕ, i < j ∧ (f^[i]) q = (f^[j]) q := by
      have hnotinj : ¬ Function.Injective (fun n : ℕ => (f^[n]) q) := by
        intro h
        haveI : Finite ℕ := Finite.of_injective _ h
        exact not_finite ℕ
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    have hex_pos : ∃ d : ℕ, 0 < d ∧ (f^[d]) q = q := by
      obtain ⟨i, j, hij, heq⟩ := hfin
      refine ⟨j - i, by omega, ?_⟩
      have h1 : (f^[i]) ((f^[j - i]) q) = (f^[i]) q := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij), ← heq]
      exact hinj.iterate i h1
    let d := Nat.find hex_pos
    have hd_spec : 0 < d ∧ (f^[d]) q = q := Nat.find_spec hex_pos
    have hd_min : ∀ m, 0 < m → (f^[m]) q = q → d ≤ m := fun m hm h => Nat.find_min' hex_pos ⟨hm, h⟩
    have hmod : ∀ n : ℕ, (f^[n]) q = (f^[n % d]) q := by
      intro n
      have hdiv : ∀ k : ℕ, (f^[k * d]) q = q := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hd_spec.2, ih]
      conv_lhs => rw [← Nat.div_add_mod n d, mul_comm, add_comm, Function.iterate_add_apply]
      rw [hdiv (n / d)]
    have horb_eq : orbit A a q = (Finset.range d).image (fun i => (f^[i]) q) := by
      ext p
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨m % d, Nat.mod_lt m hd_spec.1, by rw [← hmod m, ← hstep_pow m]⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, hstep_pow i⟩
    have hinj_d : Set.InjOn (fun i => (f^[i]) q) (Finset.range d : Set ℕ) := by
      intro i hi j hj heq
      dsimp only at heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : (f^[i]) ((f^[j - i]) q) = (f^[i]) q := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h), ← heq]
        have := hd_min (j - i) (by omega) (hinj.iterate i h1)
        omega
      · have h1 : (f^[j]) ((f^[i - j]) q) = (f^[j]) q := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h), heq]
        have := hd_min (i - j) (by omega) (hinj.iterate j h1)
        omega
    have hcard_eq : (orbit A a q).card = d := by
      rw [horb_eq, Finset.card_image_of_injOn hinj_d, Finset.card_range]
    rw [hcard_eq, hstep_pow d, hd_spec.2]
  obtain ⟨c, rfl⟩ := hdvd
  induction c with
  | zero => simp [Aut.eval]
  | succ c ih =>
    rw [Nat.mul_succ, List.replicate_add, Aut.eval_append, ih, hper]

/-- Two orbits of a bijection are either equal or disjoint. -/
private lemma orbit_eq_or_disjoint (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a)) (q₁ q₂ : Q) :
    orbit A a q₁ = orbit A a q₂ ∨ Disjoint (orbit A a q₁) (orbit A a q₂) := by
  classical
  by_cases h : (orbit A a q₁ ∩ orbit A a q₂).Nonempty
  · left
    obtain ⟨p, hp⟩ := h
    rw [Finset.mem_inter] at hp
    have hsym : ∀ u v : Q, v ∈ orbit A a u → u ∈ orbit A a v := by
      intro u v hv
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      have hpos : 0 < (orbit A a u).card :=
        Finset.card_pos.mpr ⟨u, by simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
      let m := (k + 1) * (orbit A a u).card
      have hm_ge : k ≤ m := by dsimp [m]; nlinarith
      refine ⟨m - k, ?_⟩
      rw [← hk, ← Aut.eval_append, ← List.replicate_add, Nat.add_sub_of_le hm_ge]
      exact eval_replicate_eq_self_of_orbit_card_dvd A a hbij u (dvd_mul_left _ _)
    have htrans : ∀ u v w : Q, v ∈ orbit A a u → w ∈ orbit A a v → w ∈ orbit A a u := by
      intro u v w huv hvw
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at huv hvw ⊢
      obtain ⟨k₁, rfl⟩ := huv; obtain ⟨k₂, rfl⟩ := hvw
      exact ⟨k₁ + k₂, by rw [List.replicate_add, Aut.eval_append]⟩
    ext r
    constructor
    · intro hr; exact htrans q₂ p r hp.2 (htrans p q₁ r (hsym q₁ p hp.1) hr)
    · intro hr; exact htrans q₁ p r hp.1 (htrans p q₂ r (hsym q₂ p hp.2) hr)
  · right
    rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h

/-- If `K₀' A a` is annihilated by a polynomial of degree `g ≥ 1` with `p(g) ≠ 0`, then `K₀' A a`
is spanned by `{ρ A (b :: a^j) | b ≠ a, j ≤ g - 1}`. -/
private lemma K0'_le_span_of_ann (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (g : ℕ) (hg : 1 ≤ g)
    (p : Fin (g + 1) → ℚ) (hp_top : p (Fin.last g) ≠ 0)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (g + 1), p j • R A (List.replicate j.1 a) x = 0) :
    K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ g - 1 ∧ x = ρ A (b :: List.replicate j a)} := by
  let S := Submodule.span ℚ
    {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ g - 1 ∧ x = ρ A (b :: List.replicate j a)}
  have hmem : ∀ (b : α), b ≠ a → ∀ k : ℕ, ρ A (b :: List.replicate k a) ∈ S := by
    intro b hba k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k ≤ g - 1
      · exact Submodule.subset_span ⟨b, k, hba, hlt, rfl⟩
      · have hk_ge : g ≤ k := by omega
        let x := ρ A (b :: List.replicate (k - g) a)
        have hx : x ∈ K₀' A a := Submodule.subset_span ⟨b, k - g, hba, rfl⟩
        have hzero := hann x hx
        have hshift : ∀ j : Fin (g + 1),
            R A (List.replicate j.1 a) x = ρ A (b :: List.replicate (k - g + j.1) a) := by
          intro j
          simp only [x]
          have h := BalancedPermutations.ρ_append_replicate_a A hbij (b :: List.replicate (k - g) a) j.1
          rw [List.cons_append, ← List.replicate_add] at h
          exact h
        -- Split `Fin.last g` from `Fin.castSucc`
        rw [Fin.sum_univ_castSucc] at hzero
        have htop : p (Fin.last g) • ρ A (b :: List.replicate k a) =
            -(∑ j : Fin g, p j.castSucc • ρ A (b :: List.replicate (k - g + j.1) a)) := by
          have h1 : R A (List.replicate (Fin.last g).1 a) x = ρ A (b :: List.replicate k a) := by
            rw [hshift (Fin.last g)]; simp [Nat.sub_add_cancel hk_ge]
          rw [h1] at hzero
          have h2 : ∑ j : Fin g, p j.castSucc • R A (List.replicate j.castSucc.1 a) x =
              ∑ j : Fin g, p j.castSucc • ρ A (b :: List.replicate (k - g + j.1) a) := by
            apply Finset.sum_congr rfl; intro j _; rw [hshift j.castSucc]; rfl
          rw [h2] at hzero
          exact eq_neg_of_add_eq_zero_right hzero
        have hsum_mem : ∑ j : Fin g, p j.castSucc • ρ A (b :: List.replicate (k - g + j.1) a) ∈ S := by
          apply Submodule.sum_mem; intro j _
          exact Submodule.smul_mem S _ (ih (k - g + j.1) (by omega))
        have hsmul_mem : p (Fin.last g) • ρ A (b :: List.replicate k a) ∈ S := by
          rw [htop]; exact Submodule.neg_mem S hsum_mem
        have hinv := Submodule.smul_mem S (p (Fin.last g))⁻¹ hsmul_mem
        rwa [smul_smul, inv_mul_cancel₀ hp_top, one_smul] at hinv
  rw [K₀']
  refine Submodule.span_le.mpr ?_
  rintro x ⟨b, k, hba, rfl⟩
  exact hmem b hba k

/-- `R A [a] ^ k = R A (List.replicate k a)`. -/
private lemma R_pow_eq_replicate (A : Aut Q α) (a : α) (k : ℕ) :
    (R A [a]) ^ k = R A (List.replicate k a) := by
  induction k with
  | zero =>
    apply LinearMap.ext; intro f; simp [R]
  | succ k ih =>
    apply LinearMap.ext; intro f
    rw [pow_succ', mul_apply_eq_comp, ih, List.replicate_succ']
    exact (Cerny.Linear.rowAct_append (𝕜 := ℚ) A (List.replicate k a) [a] f).symm

/-- `K₀' A a` is invariant under `R A [a]`. -/
private lemma R_a_mem_K0' (A : Aut Q α) (a : α) (hbij : Function.Bijective (fun q => A.step q a))
    {x : Q → ℚ} (hx : x ∈ K₀' A a) :
    R A [a] x ∈ K₀' A a := by
  rw [K₀'] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, k, hba, rfl⟩
    have h1 : R A [a] (ρ A (b :: List.replicate k a)) = ρ A (b :: List.replicate (k + 1) a) := by
      have h := BalancedPermutations.ρ_append_replicate_a A hbij (b :: List.replicate k a) 1
      rw [List.cons_append, ← List.replicate_add] at h
      exact h
    rw [h1]
    exact Submodule.subset_span ⟨b, k + 1, hba, rfl⟩
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

end Helpers

/-- **Discovery A (Part 1 — Universal `{6}` and `{2, 6}` for ANY order):**
If `A` is synchronizing, cycle-balanced for a bijection `a` (of arbitrary order), and
`((R A [a]) ^ 3) x + x = 0` for all `x ∈ K₀' A a` (i.e. `K₀' ⊆ V₂ ⊕ V₆`),
then `A` has a synchronizing word of length `≤ (n - 1)^2` for ALL `n ≥ 1`. -/
theorem order_any_phi2_phi6_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hbal : IsCycleBalanced A a)
    (hann : ∀ x ∈ K₀' A a, ((R A [a]) ^ 3) x + x = 0) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let V6 := K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ))
  by_cases hV6 : V6 = ⊥
  · -- `V₆ = ⊥`, so `K₀' ⊆ V₂` (antisymmetric!)
    apply antisymmetric_balanced_cerny A hsync a hbij
    intro b hba
    have hx : ρ A [b] ∈ K₀' A a := Submodule.subset_span ⟨b, 0, hba, rfl⟩
    have hy : R A [a] (ρ A [b]) + ρ A [b] ∈ V6 := by
      refine ⟨Submodule.add_mem _ (R_a_mem_K0' A a hbij hx) hx, ?_⟩
      change Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) (R A [a] (ρ A [b]) + ρ A [b]) = 0
      rw [Polynomial.cyclotomic_six ℚ]
      simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
        LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self]
      have hpow2 : ((R A [a]) ^ 2) (R A [a] (ρ A [b])) = ((R A [a]) ^ 3) (ρ A [b]) := by
        rw [pow_succ']; rfl
      have hpow1 : R A [a] (R A [a] (ρ A [b])) = ((R A [a]) ^ 2) (ρ A [b]) := by
        rw [pow_two]; rfl
      rw [hpow2, hpow1]
      have h := hann _ hx
      abel_nf at h ⊢; exact h
    rw [hV6, Submodule.mem_bot] at hy
    exact eq_neg_of_add_eq_zero_left hy
  · -- `V₆ ≠ ⊥`: by `exists_orbit_multiple_of_cyclotomic_ne_bot`, some orbit has size divisible by 6
    obtain ⟨q₀, h6dvd⟩ := exists_orbit_multiple_of_cyclotomic_ne_bot A a hbij (by omega : 1 ≤ 6) hV6
    have horb_pos : 0 < (orbit A a q₀).card :=
      Finset.card_pos.mpr ⟨q₀, by simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
    have horb_le : (orbit A a q₀).card ≤ Fintype.card Q := Finset.card_le_univ _
    by_cases hn8 : Fintype.card Q ≤ 8
    · -- `n ≤ 8` forces `(orbit A a q₀).card = 6` and every other orbit has size `≤ 2`, so `a^6 = id`!
      have horb6 : (orbit A a q₀).card = 6 := by
        obtain ⟨k, hk⟩ := h6dvd
        have hk1 : k = 1 := by nlinarith
        omega
      have hord6 : ∀ q : Q, A.eval q (List.replicate 6 a) = q := by
        intro q
        rcases orbit_eq_or_disjoint A a hbij q q₀ with heq | hdisj
        · exact eval_replicate_eq_self_of_orbit_card_dvd A a hbij q (by rw [heq, horb6])
        · have hsum : (orbit A a q).card + (orbit A a q₀).card ≤ Fintype.card Q := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
          have hq_pos : 0 < (orbit A a q).card :=
            Finset.card_pos.mpr ⟨q, by simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
          have hq_le2 : (orbit A a q).card ≤ 2 := by omega
          have hdvd6 : (orbit A a q).card ∣ 6 := by
            interval_cases (orbit A a q).card <;> decide
          exact eval_replicate_eq_self_of_orbit_card_dvd A a hbij q hdvd6
      exact order_six_balanced_cerny_all_n A hsync a hord6 hbal
    · -- `n ≥ 9`!
      have hn9 : 9 ≤ Fintype.card Q := by omega
      -- First, `dim K₀' ≥ 2` (since `V₆ ≠ ⊥` and `Φ₆ = X^2 - X + 1` has no rational root)
      have hdim_ge2 : 2 ≤ Module.finrank ℚ (K₀' A a) := by
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV6
        have hvK : v ∈ K₀' A a := hv_mem.1
        have hv_ker : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) v = 0 := hv_mem.2
        have hcyc6 : Polynomial.cyclotomic 6 ℚ = Polynomial.X ^ 2 - Polynomial.X + 1 :=
          Polynomial.cyclotomic_six ℚ
        rw [hcyc6] at hv_ker
        have hAvK : R A [a] v ∈ K₀' A a := R_a_mem_K0' A a hbij hvK
        -- `v` and `R A [a] v` are linearly independent over `ℚ`
        have hli : LinearIndependent ℚ (![⟨v, hvK⟩, ⟨R A [a] v, hAvK⟩] : Fin 2 → K₀' A a) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have h0 : g 0 • v + g 1 • R A [a] v = 0 := by
            have := congrArg Subtype.val hg
            simpa [Fin.sum_univ_two] using this
          by_cases hg1 : g 1 = 0
          · have hg0 : g 0 = 0 := by
              rw [hg1, zero_smul, add_zero, smul_eq_zero] at h0
              exact h0.resolve_right hv_ne
            intro i; fin_cases i <;> assumption
          · exfalso
            let r : ℚ := -(g 0 / g 1)
            have hAv : R A [a] v = r • v := by
              have h1 : g 1 • R A [a] v = -(g 0 • v) := eq_neg_of_add_eq_zero_right h0
              calc R A [a] v = (g 1)⁻¹ • (g 1 • R A [a] v) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
                _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
                _ = r • v := by simp [r, smul_neg, smul_smul]; ring_nf
            have hA2v : ((R A [a]) ^ 2) v = (r * r) • v := by
              rw [pow_two]; change R A [a] (R A [a] v) = _; rw [hAv, map_smul, hAv, smul_smul]
            have hquad : (r * r - r + 1) • v = 0 := by
              have h1 := hv_ker
              simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
                LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self] at h1
              rw [hA2v, hAv] at h1
              simpa [add_smul, sub_smul] using h1
            have hr0 : r * r - r + 1 = 0 := (smul_eq_zero.mp hquad).resolve_right hv_ne
            nlinarith [sq_nonneg (r - 1 / 2)]
        have hle := hli.fintype_card_le_finrank
        simpa using hle
      -- Annihilator `c = (1/2, 0, 0, 1/2)` of degree `D = 3`
      let c : Fin 4 → ℚ := ![1 / 2, 0, 0, 1 / 2]
      have hc_nonneg : ∀ j : Fin 4, 0 ≤ c j := by intro j; fin_cases j <;> norm_num [c]
      have hc0_pos : 0 < c 0 := by norm_num [c]
      have hc_sum : ∑ j : Fin 4, c j = 1 := by simp [Fin.sum_univ_four, c]; norm_num
      have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 4, c j • R A (List.replicate j.1 a) x = 0 := by
        intro x hx
        have hc0 : c 0 = 1 / 2 := rfl
        have hc1 : c 1 = 0 := rfl
        have hc2 : c 2 = 0 := rfl
        have hc3 : c 3 = 1 / 2 := rfl
        rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
        simp only [zero_smul, add_zero]
        have h0 : R A (List.replicate (0 : Fin 4).1 a) x = x := by
          change R A (List.replicate 0 a) x = x; rw [← R_pow_eq_replicate]; simp
        have h3 : R A (List.replicate (3 : Fin 4).1 a) x = ((R A [a]) ^ 3) x := by
          change R A (List.replicate 3 a) x = _; rw [← R_pow_eq_replicate]
        rw [h0, h3]
        have h := hann x hx
        calc (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • ((R A [a]) ^ 3) x
            = (1 / 2 : ℚ) • (((R A [a]) ^ 3) x + x) := by rw [smul_add, add_comm]
          _ = 0 := by rw [h, smul_zero]
      by_cases hdim5 : 5 ≤ Module.finrank ℚ (K₀' A a)
      · exact balanced_cerny_of_annihilator_and_pos_multiple A hsync a hbij
          3 3 (by omega) c (by norm_num [c]) hann_c c hc_nonneg hc0_pos hc_sum hann_c (by omega)
      · by_cases hdim3 : 3 ≤ Module.finrank ℚ (K₀' A a)
        · -- `dim ∈ {3, 4}`: Version B with `J = 2, D = 3, e = 2`!
          have hspan2 := K0'_le_span_of_ann A a hbij 3 (by omega) c (by norm_num [c]) hann_c
          exact master_balanced_version_B_excess_orbit A hsync a hbij 2 3 2 (by omega)
            hspan2 c hc_nonneg hc0_pos hc_sum hann_c (by omega) (by omega) (by omega) (by omega)
        · -- `dim = 2`: then `K₀' = V₆` (annihilated by `Φ₆ = X^2 - X + 1`), so `J = 1, D = 3, e = 2`!
          have hdim2 : Module.finrank ℚ (K₀' A a) = 2 := by omega
          have hV6_eq : V6 = K₀' A a := by
            have hle : V6 ≤ K₀' A a := inf_le_left
            have hge2 : 2 ≤ Module.finrank ℚ V6 := by
              -- `v` and `R A [a] v` are both in `V₆`!
              obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV6
              have hAv_mem : R A [a] v ∈ V6 := by
                refine ⟨R_a_mem_K0' A a hbij hv_mem.1, ?_⟩
                change Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) (R A [a] v) = 0
                have hcomm : Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) (R A [a] v) =
                    R A [a] (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) v) := by
                  have h := (Polynomial.aeval (R A [a])).map_mul (Polynomial.cyclotomic 6 ℚ) Polynomial.X
                  have h' := (Polynomial.aeval (R A [a])).map_mul Polynomial.X (Polynomial.cyclotomic 6 ℚ)
                  rw [mul_comm] at h'
                  have heq := h.symm.trans h'
                  have happ := congrArg (fun L => L v) heq
                  simpa using happ
                rw [hcomm, LinearMap.mem_ker.mp hv_mem.2, map_zero]
              have hli : LinearIndependent ℚ (![⟨v, hv_mem⟩, ⟨R A [a] v, hAv_mem⟩] : Fin 2 → V6) := by
                rw [Fintype.linearIndependent_iff]
                intro g hg
                have h0 : g 0 • v + g 1 • R A [a] v = 0 := by
                  have := congrArg Subtype.val hg; simpa [Fin.sum_univ_two] using this
                by_cases hg1 : g 1 = 0
                · have hg0 : g 0 = 0 := by
                    rw [hg1, zero_smul, add_zero, smul_eq_zero] at h0
                    exact h0.resolve_right hv_ne
                  intro i; fin_cases i <;> assumption
                · exfalso
                  let r : ℚ := -(g 0 / g 1)
                  have hAv : R A [a] v = r • v := by
                    have h1 : g 1 • R A [a] v = -(g 0 • v) := eq_neg_of_add_eq_zero_right h0
                    calc R A [a] v = (g 1)⁻¹ • (g 1 • R A [a] v) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
                      _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
                      _ = r • v := by simp [r, smul_neg, smul_smul]; ring_nf
                  have hA2v : ((R A [a]) ^ 2) v = (r * r) • v := by
                    rw [pow_two]; change R A [a] (R A [a] v) = _; rw [hAv, map_smul, hAv, smul_smul]
                  have hquad : (r * r - r + 1) • v = 0 := by
                    have h1 := LinearMap.mem_ker.mp hv_mem.2
                    rw [Polynomial.cyclotomic_six ℚ] at h1
                    simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
                      LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self] at h1
                    rw [hA2v, hAv] at h1
                    simpa [add_smul, sub_smul] using h1
                  have hr0 : r * r - r + 1 = 0 := (smul_eq_zero.mp hquad).resolve_right hv_ne
                  nlinarith [sq_nonneg (r - 1 / 2)]
              simpa using hli.fintype_card_le_finrank
            exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
          let p6 : Fin 3 → ℚ := ![1, -1, 1]
          have hann_p6 : ∀ x ∈ K₀' A a, ∑ j : Fin 3, p6 j • R A (List.replicate j.1 a) x = 0 := by
            intro x hx
            rw [← hV6_eq] at hx
            have h1 := LinearMap.mem_ker.mp hx.2
            rw [Polynomial.cyclotomic_six ℚ] at h1
            simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, p6,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              one_smul, neg_smul]
            have h0 : R A (List.replicate 0 a) x = x := by rw [← R_pow_eq_replicate]; simp
            have h1' : R A (List.replicate 1 a) x = R A [a] x := rfl
            have h2' : R A (List.replicate 2 a) x = ((R A [a]) ^ 2) x := by rw [← R_pow_eq_replicate]
            rw [h0, h1', h2']
            simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
              LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self] at h1
            have hp2 : (![1, -1, 1] : Fin 3 → ℚ) 2 = 1 := rfl
            simp only [Matrix.head_cons, Matrix.tail_cons, one_smul]
            abel_nf at h1 ⊢; exact h1
          have hspan1 := K0'_le_span_of_ann A a hbij 2 (by omega) p6 (by norm_num [p6]) hann_p6
          exact master_balanced_version_B_excess_orbit A hsync a hbij 1 3 2 (by omega)
            hspan1 c hc_nonneg hc0_pos hc_sum hann_c (by omega) (by omega) (by omega) (by omega)

/-- **Discovery A (Part 2 — Universal `{4}` and `{2, 4}` for ANY order):**
If `A` is synchronizing, cycle-balanced for a bijection `a` (of arbitrary order), and
`((R A [a]) ^ 3 + (R A [a]) ^ 2 + R A [a] + 1) x = 0` for all `x ∈ K₀' A a`
(i.e. `K₀' ⊆ V₂ ⊕ V₄`), then `A` has a synchronizing word of length `≤ (n - 1)^2` for ALL `n ≥ 1`. -/
theorem order_any_phi2_phi4_balanced_cerny {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hbal : IsCycleBalanced A a)
    (hann : ∀ x ∈ K₀' A a, ((R A [a]) ^ 3) x + ((R A [a]) ^ 2) x + R A [a] x + x = 0) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hcyc4 : Polynomial.cyclotomic 4 ℚ = Polynomial.X ^ 2 + 1 := by
    rw [show (4 : ℕ) = 2 ^ (1 + 1) from rfl,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ]; ring
  let V4 := K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 4 ℚ))
  by_cases hV4 : V4 = ⊥
  · apply antisymmetric_balanced_cerny A hsync a hbij
    intro b hba
    have hx : ρ A [b] ∈ K₀' A a := Submodule.subset_span ⟨b, 0, hba, rfl⟩
    have hy : R A [a] (ρ A [b]) + ρ A [b] ∈ V4 := by
      refine ⟨Submodule.add_mem _ (R_a_mem_K0' A a hbij hx) hx, ?_⟩
      change Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 4 ℚ) (R A [a] (ρ A [b]) + ρ A [b]) = 0
      rw [hcyc4]
      simp only [map_add, map_pow, map_one, Polynomial.aeval_X, LinearMap.add_apply, one_apply_eq_self]
      have hpow2 : ((R A [a]) ^ 2) (R A [a] (ρ A [b])) = ((R A [a]) ^ 3) (ρ A [b]) := by
        rw [pow_succ']; rfl
      rw [hpow2]
      have h := hann _ hx
      abel_nf at h ⊢; exact h
    rw [hV4, Submodule.mem_bot] at hy
    exact eq_neg_of_add_eq_zero_left hy
  · obtain ⟨q₀, h4dvd⟩ := exists_orbit_multiple_of_cyclotomic_ne_bot A a hbij (by omega : 1 ≤ 4) hV4
    have horb_pos : 0 < (orbit A a q₀).card :=
      Finset.card_pos.mpr ⟨q₀, by simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
    have horb_le : (orbit A a q₀).card ≤ Fintype.card Q := Finset.card_le_univ _
    by_cases hn5 : Fintype.card Q ≤ 5
    · have horb4 : (orbit A a q₀).card = 4 := by
        obtain ⟨k, hk⟩ := h4dvd
        have hk1 : k = 1 := by nlinarith
        omega
      have hord4 : ∀ q : Q, A.eval q (List.replicate 4 a) = q := by
        intro q
        rcases orbit_eq_or_disjoint A a hbij q q₀ with heq | hdisj
        · exact eval_replicate_eq_self_of_orbit_card_dvd A a hbij q (by rw [heq, horb4])
        · have hsum : (orbit A a q).card + (orbit A a q₀).card ≤ Fintype.card Q := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
          have hq_pos : 0 < (orbit A a q).card :=
            Finset.card_pos.mpr ⟨q, by simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
          have hq1 : (orbit A a q).card = 1 := by omega
          exact eval_replicate_eq_self_of_orbit_card_dvd A a hbij q (by rw [hq1]; exact one_dvd 4)
      exact order_four_balanced_cerny A hsync a hord4 hbal
    · have hn6 : 6 ≤ Fintype.card Q := by omega
      have hdim_ge2 : 2 ≤ Module.finrank ℚ (K₀' A a) := by
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV4
        have hvK : v ∈ K₀' A a := hv_mem.1
        have hAvK : R A [a] v ∈ K₀' A a := R_a_mem_K0' A a hbij hvK
        have hli : LinearIndependent ℚ (![⟨v, hvK⟩, ⟨R A [a] v, hAvK⟩] : Fin 2 → K₀' A a) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have h0 : g 0 • v + g 1 • R A [a] v = 0 := by
            have := congrArg Subtype.val hg; simpa [Fin.sum_univ_two] using this
          by_cases hg1 : g 1 = 0
          · have hg0 : g 0 = 0 := by
              rw [hg1, zero_smul, add_zero, smul_eq_zero] at h0
              exact h0.resolve_right hv_ne
            intro i; fin_cases i <;> assumption
          · exfalso
            let r : ℚ := -(g 0 / g 1)
            have hAv : R A [a] v = r • v := by
              have h1 : g 1 • R A [a] v = -(g 0 • v) := eq_neg_of_add_eq_zero_right h0
              calc R A [a] v = (g 1)⁻¹ • (g 1 • R A [a] v) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
                _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
                _ = r • v := by simp [r, smul_neg, smul_smul]; ring_nf
            have hA2v : ((R A [a]) ^ 2) v = (r * r) • v := by
              rw [pow_two]; change R A [a] (R A [a] v) = _; rw [hAv, map_smul, hAv, smul_smul]
            have hquad : (r * r + 1) • v = 0 := by
              have h1 := LinearMap.mem_ker.mp hv_mem.2
              rw [hcyc4] at h1
              simp only [map_add, map_pow, map_one, Polynomial.aeval_X,
                LinearMap.add_apply, one_apply_eq_self] at h1
              rw [hA2v] at h1
              simpa [add_smul] using h1
            have hr0 : r * r + 1 = 0 := (smul_eq_zero.mp hquad).resolve_right hv_ne
            nlinarith [sq_nonneg r]
        simpa using hli.fintype_card_le_finrank
      let c : Fin 4 → ℚ := fun _ => 1 / 4
      have hc_pos : ∀ j : Fin 4, 0 < c j := fun _ => by norm_num [c]
      have hc_sum : ∑ j : Fin 4, c j = 1 := by simp [c]
      have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 4, c j • R A (List.replicate j.1 a) x = 0 := by
        intro x hx
        simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, c]
        have h0 : R A (List.replicate 0 a) x = x := by rw [← R_pow_eq_replicate]; simp
        have h1 : R A (List.replicate 1 a) x = R A [a] x := rfl
        have h2 : R A (List.replicate 2 a) x = ((R A [a]) ^ 2) x := by rw [← R_pow_eq_replicate]
        have h3 : R A (List.replicate (3 : Fin 4).1 a) x = ((R A [a]) ^ 3) x := by
          change R A (List.replicate 3 a) x = _; rw [← R_pow_eq_replicate]
        rw [h0, h1, h2, h3]
        have h := hann x hx
        calc (1 / 4 : ℚ) • x + (1 / 4 : ℚ) • R A [a] x + (1 / 4 : ℚ) • ((R A [a]) ^ 2) x +
              (1 / 4 : ℚ) • ((R A [a]) ^ 3) x
            = (1 / 4 : ℚ) • (((R A [a]) ^ 3) x + ((R A [a]) ^ 2) x + R A [a] x + x) := by
              simp only [smul_add]; abel
          _ = 0 := by rw [h, smul_zero]
      by_cases hdim3 : 3 ≤ Module.finrank ℚ (K₀' A a)
      · apply cerny_of_n_extensible A hsync
        intro S hS_pos hS_lt
        obtain ⟨w, hw_len, hw_ext⟩ := BalancedPermutations.master_balanced_version_A A hsync a hbij
          3 (by omega) c hc_pos hc_sum hann_c hS_pos hS_lt
        exact ⟨w, by omega, hw_ext⟩
      · exact master_balanced_version_A_excess_orbit A hsync a hbij 3 1 (by omega) (by omega)
          c hc_pos hc_sum hann_c (by omega) (by omega) (by omega)

end Cerny.UniversalSmallSupports
