import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic
import Cerny.Defs
import Cerny.AmortizedBalanced
import Cerny.NoStar

/-!
# Boolean Rigidity of 0/1-Subspaces (`Cerny/NonBooleanSubspace.lean`)

Formalizes the universal **Non-Boolean `3 * 2^(d - 3) - 1` Theorem** for all `d ≥ 3`:
Let `W ≤ (Q → ℚ)` be a subspace with `finrank ℚ W ≤ d` (`d ≥ 3`) containing the all-ones vector `1`.
Then either:
1. `W` is the Boolean algebra of a partition `P` of `Q` into `d` atoms (with `indQ A ∈ W` for
   every `A ∈ P`), **or**
2. `|{S : Finset Q | indQ S ∈ W}| ≤ 3 * 2 ^ (d - 2)`, and hence every complement-free family
   `F` of proper nonempty subsets with `indQ S ∈ W` satisfies
   `F.card ≤ 3 * 2 ^ (d - 3) - 1`!

Immediate consequences:
- `d = 4` (`e = 2`): `|F| ≤ 5` outside 4-atom Boolean algebras.
- `d = 5` (`e = 3`): `|F| ≤ 11` outside 5-atom Boolean algebras (closes all non-Boolean `e = 3`
  cases for `n ≥ 13`, including Order 8 in `n = 13..16` and all 5 excess-3 supports of Order 12!).
- `d = 6` (`e = 4`): `|F| ≤ 23` outside 6-atom Boolean algebras (closes `n ≥ 25`).
-/

namespace Cerny.NonBooleanSubspace

open Cerny Cerny.AmortizedBalanced Cerny.NoStar

section AffineCubeBound

/-- On `Bool × Bool × Bool`, if `α₁, α₂, α₃ ≠ 0`, then at most `6` of the `8` triples
`(b₁, b₂, b₃)` satisfy `c + α₁ * b₁ + α₂ * b₂ + α₃ * b₃ ∈ {0, 1}`. -/
private lemma card_bool3_affine_01_le_six (c α₁ α₂ α₃ : ℚ)
    (h1 : α₁ ≠ 0) (h2 : α₂ ≠ 0) (h3 : α₃ ≠ 0) :
    (Finset.univ.filter (fun p : Bool × Bool × Bool =>
      let v := c + (if p.1 then α₁ else 0) + (if p.2.1 then α₂ else 0) + (if p.2.2 then α₃ else 0)
      v = 0 ∨ v = 1)).card ≤ 6 := by
  -- Choose signs `s₁, s₂, s₃ : Bool` so that flipping `s_r → !s_r` strictly increases `v`.
  let s₁ : Bool := decide (α₁ < 0)
  let s₂ : Bool := decide (α₂ < 0)
  let s₃ : Bool := decide (α₃ < 0)
  let val : Bool × Bool × Bool → ℚ := fun p =>
    c + (if p.1 then α₁ else 0) + (if p.2.1 then α₂ else 0) + (if p.2.2 then α₃ else 0)
  let p₀ : Bool × Bool × Bool := (s₁, s₂, s₃)
  let p₁ : Bool × Bool × Bool := (!s₁, s₂, s₃)
  let p₂ : Bool × Bool × Bool := (!s₁, !s₂, s₃)
  let p₃ : Bool × Bool × Bool := (!s₁, !s₂, !s₃)
  have hlt01 : val p₀ < val p₁ := by
    simp only [val, p₀, p₁, s₁]
    by_cases h : α₁ < 0 <;> simp [h] <;>
      rcases lt_or_gt_of_ne h1 with hlt | hgt <;> linarith
  have hlt12 : val p₁ < val p₂ := by
    simp only [val, p₁, p₂, s₂]
    by_cases h : α₂ < 0 <;> simp [h] <;>
      rcases lt_or_gt_of_ne h2 with hlt | hgt <;> linarith
  have hlt23 : val p₂ < val p₃ := by
    simp only [val, p₂, p₃, s₃]
    by_cases h : α₃ < 0 <;> simp [h] <;>
      rcases lt_or_gt_of_ne h3 with hlt | hgt <;> linarith
  let chain : Finset (Bool × Bool × Bool) := {p₀, p₁, p₂, p₃}
  have hne01 : p₀ ≠ p₁ := fun h => ne_of_lt hlt01 (congrArg val h)
  have hne02 : p₀ ≠ p₂ := fun h => ne_of_lt (hlt01.trans hlt12) (congrArg val h)
  have hne03 : p₀ ≠ p₃ := fun h => ne_of_lt ((hlt01.trans hlt12).trans hlt23) (congrArg val h)
  have hne12 : p₁ ≠ p₂ := fun h => ne_of_lt hlt12 (congrArg val h)
  have hne13 : p₁ ≠ p₃ := fun h => ne_of_lt (hlt12.trans hlt23) (congrArg val h)
  have hne23 : p₂ ≠ p₃ := fun h => ne_of_lt hlt23 (congrArg val h)
  have hchain_card : chain.card = 4 := by
    simp [chain, hne01, hne02, hne03, hne12, hne13, hne23]
  let S := Finset.univ.filter (fun p : Bool × Bool × Bool => val p = 0 ∨ val p = 1)
  -- At most 2 elements of `chain` can lie in `S` (since `val` is injective on `chain` and maps into `{0, 1}`).
  have hchain_inter : (S ∩ chain).card ≤ 2 := by
    have hinj : Set.InjOn val ↑(S ∩ chain) := by
      intro x hx y hy hxy
      have hx' : x ∈ chain := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2
      have hy' : y ∈ chain := (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).2
      simp only [chain, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; linarith)
    have hsub : (S ∩ chain).image val ⊆ ({0, 1} : Finset ℚ) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpS := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      rcases hpS with h0 | h1'
      · simp [h0]
      · simp [h1']
    calc (S ∩ chain).card = ((S ∩ chain).image val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({0, 1} : Finset ℚ).card := Finset.card_le_card hsub
      _ ≤ 2 := by decide
  have huniv : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  have hsplit : S.card = (S ∩ chain).card + (S \ chain).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hsdiff_le : (S \ chain).card ≤ (Finset.univ \ chain).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl _))
  have hcompl : (Finset.univ \ chain).card = 4 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ chain)
    rw [Finset.card_univ, huniv, hchain_card] at h
    omega
  change S.card ≤ 6
  omega

/-- **Affine `0/1` Hypercube Bound**:
If `α : I → ℚ` has at least `3` nonzero coordinates, then at most `3 * 2 ^ (|I| - 2)` functions
`f : I → Bool` satisfy `∑ i, (if f i then α i else 0) ∈ {0, 1}`. -/
lemma card_affine_01_solutions_le {I : Type*} [Fintype I] [DecidableEq I]
    (α : I → ℚ)
    (i₁ i₂ i₃ : I) (hne12 : i₁ ≠ i₂) (hne13 : i₁ ≠ i₃) (hne23 : i₂ ≠ i₃)
    (h1 : α i₁ ≠ 0) (h2 : α i₂ ≠ 0) (h3 : α i₃ ≠ 0) :
    (Finset.univ.filter (fun f : I → Bool =>
      let v := ∑ i : I, if f i then α i else 0
      v = 0 ∨ v = 1)).card ≤ 3 * 2 ^ (Fintype.card I - 2) := by
  classical
  let T : Finset I := {i₁, i₂, i₃}
  have hT_card : T.card = 3 := by simp [T, hne12, hne13, hne23]
  have hI_ge3 : 3 ≤ Fintype.card I := by
    rw [← hT_card]; exact Finset.card_le_univ T
  let R := {i : I // i ∉ T}
  have hR_card : Fintype.card R = Fintype.card I - 3 := by
    simp [R, Fintype.card_subtype_compl, hT_card]
  -- Equivalence `(I → Bool) ≃ (R → Bool) × (Bool × Bool × Bool)`
  let e : (I → Bool) ≃ (R → Bool) × (Bool × Bool × Bool) :=
    { toFun := fun f => (fun r => f r.1, (f i₁, f i₂, f i₃))
      invFun := fun p i =>
        if hi1 : i = i₁ then p.2.1
        else if hi2 : i = i₂ then p.2.2.1
        else if hi3 : i = i₃ then p.2.2.2
        else p.1 ⟨i, by simp [T, hi1, hi2, hi3]⟩
      left_inv := fun f => by
        ext i
        by_cases hi1 : i = i₁
        · subst hi1; simp
        · by_cases hi2 : i = i₂
          · subst hi2; simp [hi1]
          · by_cases hi3 : i = i₃
            · subst hi3; simp [hi1, hi2]
            · simp [hi1, hi2, hi3]
      right_inv := fun ⟨g, b₁, b₂, b₃⟩ => by
        ext
        · rename_i r
          have hr : r.1 ∉ T := r.2
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, hr.2.1, hr.2.2]
        · simp
        · simp [hne12.symm]
        · simp [hne13.symm, hne23.symm] }
  let S := Finset.univ.filter (fun f : I → Bool =>
    let v := ∑ i : I, if f i then α i else 0
    v = 0 ∨ v = 1)
  have hsum_split : ∀ f : I → Bool,
      (∑ i : I, if f i then α i else 0) =
      (∑ r : R, if f r.1 then α r.1 else 0) +
      (if f i₁ then α i₁ else 0) + (if f i₂ then α i₂ else 0) + (if f i₃ then α i₃ else 0) := by
    intro f
    have hpart : (∑ i : I, if f i then α i else 0) =
        (∑ i ∈ Finset.univ \ T, if f i then α i else 0) +
        (∑ i ∈ T, if f i then α i else 0) := by
      rw [← Finset.sum_union (Finset.sdiff_disjoint)]
      congr 1; ext i; simp [em]
    rw [hpart]
    have hT_sum : (∑ i ∈ T, if f i then α i else 0) =
        (if f i₁ then α i₁ else 0) + (if f i₂ then α i₂ else 0) + (if f i₃ then α i₃ else 0) := by
      simp [T, hne12, hne13, hne23, add_assoc]
    have hR_sum : (∑ i ∈ Finset.univ \ T, if f i then α i else 0) =
        ∑ r : R, if f r.1 then α r.1 else 0 := by
      symm
      refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, r.2⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_sdiff.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro r _; rfl
    rw [hT_sum, hR_sum]; ring
  -- Map `S` via `e` into `(R → Bool) × (Bool × Bool × Bool)` and count fiberwise over `g : R → Bool`.
  let S' : Finset ((R → Bool) × (Bool × Bool × Bool)) := S.image e
  have hcard_S : S.card = S'.card := (Finset.card_image_of_injective S e.injective).symm
  have hS'_sub : S' ⊆ Finset.univ.biUnion (fun g : R → Bool =>
      (Finset.univ.filter (fun p : Bool × Bool × Bool =>
        let c := ∑ r : R, if g r then α r.1 else 0
        let v := c + (if p.1 then α i₁ else 0) + (if p.2.1 then α i₂ else 0) + (if p.2.2 then α i₃ else 0)
        v = 0 ∨ v = 1)).image (fun p => (g, p))) := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_biUnion]
    refine ⟨fun r => f r.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨(f i₁, f i₂, f i₃), ?_, rfl⟩⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hf' := (Finset.mem_filter.mp hf).2
    rwa [hsum_split f] at hf'
  have hcard_le : S'.card ≤ ∑ g : R → Bool, 6 := by
    calc S'.card
        ≤ (Finset.univ.biUnion (fun g : R → Bool =>
            (Finset.univ.filter (fun p : Bool × Bool × Bool =>
              let c := ∑ r : R, if g r then α r.1 else 0
              let v := c + (if p.1 then α i₁ else 0) + (if p.2.1 then α i₂ else 0) +
                (if p.2.2 then α i₃ else 0)
              v = 0 ∨ v = 1)).image (fun p => (g, p)))).card := Finset.card_le_card hS'_sub
      _ ≤ ∑ g : R → Bool,
            ((Finset.univ.filter (fun p : Bool × Bool × Bool =>
              let c := ∑ r : R, if g r then α r.1 else 0
              let v := c + (if p.1 then α i₁ else 0) + (if p.2.1 then α i₂ else 0) +
                (if p.2.2 then α i₃ else 0)
              v = 0 ∨ v = 1)).image (fun p => (g, p))).card := Finset.card_biUnion_le
      _ ≤ ∑ g : R → Bool, 6 := by
            apply Finset.sum_le_sum
            intro g _
            exact le_trans Finset.card_image_le
              (card_bool3_affine_01_le_six (∑ r : R, if g r then α r.1 else 0)
                (α i₁) (α i₂) (α i₃) h1 h2 h3)
  have hsum6 : (∑ _g : R → Bool, 6) = 2 ^ (Fintype.card I - 3) * 6 := by
    simp [Fintype.card_fun, hR_card]
  have hpow : 2 ^ (Fintype.card I - 3) * 6 = 3 * 2 ^ (Fintype.card I - 2) := by
    have hsub : Fintype.card I - 2 = (Fintype.card I - 3) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  change S.card ≤ 3 * 2 ^ (Fintype.card I - 2)
  omega

/-- **Three-Nonzero-Coefficients Lemma**:
If `α : I → ℚ` has `∑ i, α i = 1`, and for every `x` in a family `B` of `0/1` functions on `I`
we have `y x = ∑ i, α i * x i ∈ {0, 1}`, and for every `i : I` there exists `x ∈ B` with
`y x ≠ x i`, then at least `3` coordinates of `α` are nonzero! -/
lemma exists_three_nonzero_of_distinguish {I : Type*} [Fintype I] [DecidableEq I]
    (α : I → ℚ) (hsum : ∑ i : I, α i = 1)
    (B : Finset (I → Bool))
    (hval : ∀ f ∈ B, (∑ i : I, if f i then α i else 0) = 0 ∨
                     (∑ i : I, if f i then α i else 0) = 1)
    (hdist : ∀ i : I, ∃ f ∈ B, (∑ k : I, if f k then α k else 0) ≠ if f i then 1 else 0) :
    ∃ i₁ i₂ i₃ : I, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ α i₁ ≠ 0 ∧ α i₂ ≠ 0 ∧ α i₃ ≠ 0 := by
  classical
  let supp := Finset.univ.filter (fun i : I => α i ≠ 0)
  have hge3 : 3 ≤ supp.card := by
    by_contra hlt
    have hle2 : supp.card ≤ 2 := by omega
    have hsum_supp : ∀ f : I → Bool,
        (∑ i : I, if f i then α i else 0) = ∑ i ∈ supp, if f i then α i else 0 := by
      intro f
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    have hsum1_supp : ∑ i ∈ supp, α i = 1 := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    interval_cases hcard : supp.card
    · -- `supp.card = 0`: contradicts `∑ α = 1`
      rw [Finset.card_eq_zero.mp hcard] at hsum1_supp
      norm_num at hsum1_supp
    · -- `supp.card = 1`: `α i₁ = 1`, contradicts `hdist i₁`
      obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hcard
      rw [hi₁, Finset.sum_singleton] at hsum1_supp
      obtain ⟨f, hf, hne⟩ := hdist i₁
      rw [hsum_supp f, hi₁, Finset.sum_singleton, hsum1_supp] at hne
      exact hne rfl
    · -- `supp.card = 2`: `α i₁ + α i₂ = 1` with `α i₁, α i₂ ≠ 0`, so `α i₁, α i₂ ∉ {0, 1}`!
      obtain ⟨i₁, i₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcard
      have hi1_ne : α i₁ ≠ 0 := by
        have hmem : i₁ ∈ supp := by rw [hpair]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hi2_ne : α i₂ ≠ 0 := by
        have hmem : i₂ ∈ supp := by rw [hpair]; simp
        exact (Finset.mem_filter.mp hmem).2
      rw [hpair, Finset.sum_pair hne12] at hsum1_supp
      obtain ⟨f, hf, hne⟩ := hdist i₁
      have hvf := hval f hf
      rw [hsum_supp f, hpair, Finset.sum_pair hne12] at hvf hne
      cases h1 : f i₁ <;> cases h2 : f i₂ <;> simp [h1, h2] at hvf hne
      · rcases hvf with h0 | h1'
        · exact hi2_ne h0
        · exact hi1_ne (by linarith)
      · rcases hvf with h0 | h1'
        · exact hi1_ne h0
        · exact hne h1'
      · exact hne hsum1_supp
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, hne12, hne13, hne23⟩ :
      ∃ i₁ ∈ supp, ∃ i₂ ∈ supp, ∃ i₃ ∈ supp, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
    have h2 : 2 ≤ (supp.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (supp.erase i₁).card)
    have h3 : 1 ≤ ((supp.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem hi₂]; omega
    obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < ((supp.erase i₁).erase i₂).card)
    have hi₂' := Finset.mem_erase.mp hi₂
    have hi₃' := Finset.mem_erase.mp hi₃
    have hi₃'' := Finset.mem_erase.mp hi₃'.2
    exact ⟨i₁, hi₁, i₂, hi₂'.2, i₃, hi₃''.2, hi₂'.1.symm, hi₃''.1.symm, hi₃'.1.symm⟩
  exact ⟨i₁, i₂, i₃, hne12, hne13, hne23,
    (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2, (Finset.mem_filter.mp hi₃).2⟩

end AffineCubeBound

section NonBooleanRigidity

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Given a family `B : Finset (Finset Q)` of `0/1`-subsets, two states are equivalent if they
belong to the exact same subsets in `B`. The atom of `q` is its equivalence class. -/
def atomOf (B : Finset (Finset Q)) (q : Q) : Finset Q :=
  Finset.univ.filter (fun p => ∀ S ∈ B, p ∈ S ↔ q ∈ S)

/-- The atom partition of `Q` induced by `B`. -/
def atomPartition (B : Finset (Finset Q)) : Finset (Finset Q) :=
  Finset.univ.image (atomOf B)

lemma atomPartition_isPartition (B : Finset (Finset Q)) : IsPartition (atomPartition B) where
  nonempty := by
    intro A hA
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨q, by simp [atomOf]⟩
  disjoint := by
    intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.mp hA₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    apply hne
    ext p
    simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp S hS => (hp S hS).trans ((hz₁ S hS).symm.trans (hz₂ S hS)),
           fun hp S hS => (hp S hS).trans ((hz₂ S hS).symm.trans (hz₁ S hS))⟩
  cover := by
    intro q
    exact ⟨atomOf B q, Finset.mem_image_of_mem _ (Finset.mem_univ q), by simp [atomOf]⟩

/-- **Greedy Coordinate Selection**:
For any injective linear map `Φ : V →ₗ[ℚ] (J → ℚ)` on a finite-dimensional space `V`,
there exists a subset `I : Finset J` of size `I.card = finrank ℚ V` such that
`v ↦ (fun i : I => Φ v i)` is injective (and hence bijective). -/
lemma exists_injective_coords {V J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Fintype J] [DecidableEq J]
    (Φ : V →ₗ[ℚ] (J → ℚ)) (hΦ : Function.Injective Φ) :
    ∃ I : Finset J, I.card = Module.finrank ℚ V ∧
      ∀ v : V, (∀ j ∈ I, Φ v j = 0) → v = 0 := by
  let K : Finset J → Submodule ℚ V := fun I =>
    { carrier := {v : V | ∀ j ∈ I, Φ v j = 0}
      zero_mem' := fun j _ => by simp
      add_mem' := fun hx hy j hj => by simp [hx j hj, hy j hj]
      smul_mem' := fun c x hx j hj => by simp [hx j hj] }
  have hgreedy : ∀ m : ℕ, ∀ I : Finset J, Module.finrank ℚ (K I) = m →
      ∃ I' : Finset J, I'.card ≤ I.card + m ∧ K I' = ⊥ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro I hm
      by_cases hm0 : m = 0
      · refine ⟨I, by omega, ?_⟩
        exact Submodule.finrank_eq_zero.mp (by omega)
      · have hne : K I ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hm; omega
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hex_j : ∃ j : J, Φ v j ≠ 0 := by
          by_contra hall; push_neg at hall
          apply hv0
          apply hΦ
          ext j; rw [map_zero]; exact hall j
        obtain ⟨j, hj⟩ := hex_j
        have hj_not : j ∉ I := fun hmem => hj (hvK j hmem)
        have hlt : K (insert j I) < K I := by
          refine lt_of_le_of_ne (fun x hx k hk => hx k (Finset.mem_insert_of_mem hk)) ?_
          intro heq
          have hv' : v ∈ K (insert j I) := heq ▸ hvK
          exact hj (hv' j (Finset.mem_insert_self j I))
        have hfin_lt : Module.finrank ℚ (K (insert j I)) < m := by
          rw [← hm]; exact Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨I', hI'_card, hI'_bot⟩ := ih _ hfin_lt (insert j I) rfl
        refine ⟨I', ?_, hI'_bot⟩
        rw [Finset.card_insert_of_notMem hj_not] at hI'_card
        omega
  have hKempty : Module.finrank ℚ (K ∅) = Module.finrank ℚ V := by
    have htop : K ∅ = ⊤ := by ext v; simp [K]
    rw [htop, finrank_top]
  obtain ⟨I, hI_le, hI_bot⟩ := hgreedy (Module.finrank ℚ V) ∅ hKempty
  have hI_inj : ∀ v : V, (∀ j ∈ I, Φ v j = 0) → v = 0 := by
    intro v hv
    have : v ∈ K I := hv
    rw [hI_bot] at this
    exact this
  let Ψ : V →ₗ[ℚ] ({j : J // j ∈ I} → ℚ) :=
    { toFun := fun v j => Φ v j.1
      map_add' := fun x y => by ext j; simp [map_add]
      map_smul' := fun c x => by ext j; simp [map_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hI_inj v (fun j hj => congrFun hv ⟨j, hj⟩)
  have hle_I : Module.finrank ℚ V ≤ I.card := by
    have := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    simpa [Module.finrank_pi, Fintype.card_coe] using this
  simp only [Finset.card_empty, zero_add] at hI_le
  exact ⟨I, by omega, hI_inj⟩

/-- **Boolean Rigidity of `0/1`-Subspaces (Universal `3 * 2^(d - 3) - 1` Theorem)**:
Let `W ≤ (Q → ℚ)` with `finrank ℚ W ≤ d` (`d ≥ 3`) and `1 ∈ W`.
Let `B = {S : Finset Q | indQ S ∈ W}`.
Then either:
1. `W` is the Boolean algebra of a partition `P` of `Q` into `d` atoms (`indQ A ∈ W` for all `A ∈ P`),
   **or**
2. `B.card ≤ 3 * 2 ^ (d - 2)`, and hence every complement-free family `F ⊆ B` of proper nonempty
   subsets satisfies `F.card ≤ 3 * 2 ^ (d - 3) - 1`! -/
theorem card_noncomp_01_le_nonboolean_or_atoms
    (W : Submodule ℚ (Q → ℚ)) (d : ℕ) (hd : 3 ≤ d)
    (hdim : Module.finrank ℚ W ≤ d)
    (h1 : (fun _ : Q => (1 : ℚ)) ∈ W)
    (F : Finset (Finset Q))
    (hproper : ∀ S ∈ F, 1 ≤ S.card ∧ S.card < Fintype.card Q)
    (hmem : ∀ S ∈ F, indQ S ∈ W)
    (hnoncomp : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → S ∪ T ≠ Finset.univ ∨ S ∩ T ≠ ∅) :
    (∃ P : Finset (Finset Q), IsPartition P ∧ P.card = d ∧ ∀ A ∈ P, indQ A ∈ W) ∨
    F.card ≤ 3 * 2 ^ (d - 3) - 1 := by
  classical
  let B : Finset (Finset Q) := Finset.univ.filter (fun S : Finset Q => indQ S ∈ W)
  -- Helper: once `B.card ≤ 3 * 2 ^ (d - 2)`, we immediately get `F.card ≤ 3 * 2 ^ (d - 3) - 1`.
  have hF_of_B : B.card ≤ 3 * 2 ^ (d - 2) → F.card ≤ 3 * 2 ^ (d - 3) - 1 := by
    intro hB
    let Fc : Finset (Finset Q) := F.image (fun S => Finset.univ \ S)
    have hF_sub : F ⊆ B := fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem S hS⟩
    have hFc_sub : Fc ⊆ B := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcompl : indQ (Finset.univ \ S) = (fun _ : Q => (1 : ℚ)) - indQ S := by
        ext q; simp [indQ]; by_cases hq : q ∈ S <;> simp [hq]
      rw [hcompl]
      exact W.sub_mem h1 (hmem S hS)
    have hFc_card : Fc.card = F.card := by
      apply Finset.card_image_of_injective
      intro S₁ S₂ heq
      dsimp only at heq
      ext q
      have hq : q ∈ Finset.univ \ S₁ ↔ q ∈ Finset.univ \ S₂ := by rw [heq]
      simp at hq
      exact not_iff_not.mp hq
    have hdisj_FFc : Disjoint F Fc := by
      rw [Finset.disjoint_left]
      intro S hSF hSFc
      obtain ⟨T, hTF, hTeq⟩ := Finset.mem_image.mp hSFc
      have hne : S ≠ T := by
        intro heq; subst heq
        have h1' := (hproper S hSF).1
        obtain ⟨q, hq⟩ := Finset.card_pos.mp h1'
        have : q ∈ Finset.univ \ S := hTeq.symm ▸ hq
        exact (Finset.mem_sdiff.mp this).2 hq
      rcases hnoncomp S hSF T hTF hne with hu | hi
      · apply hu; rw [← hTeq]; ext q; simp [em]
      · apply hi; rw [← hTeq]; ext q; simp
    have h0_mem : (∅ : Finset Q) ∈ B := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have : indQ (∅ : Finset Q) = 0 := by ext q; simp [indQ]
      rw [this]; exact W.zero_mem
    have huniv_mem : (Finset.univ : Finset Q) ∈ B := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have : indQ (Finset.univ : Finset Q) = fun _ => (1 : ℚ) := by ext q; simp [indQ]
      rw [this]; exact h1
    have h0_not_F : (∅ : Finset Q) ∉ F := fun h => by have := (hproper _ h).1; simp at this
    have huniv_not_F : (Finset.univ : Finset Q) ∉ F := fun h => by
      have := (hproper _ h).2; simp at this
    have h0_not_Fc : (∅ : Finset Q) ∉ Fc := by
      intro h; obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp h
      have hcard : S.card = Fintype.card Q := by
        have : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hEq
        exact le_antisymm (Finset.card_le_univ S) (by simpa using Finset.card_le_card this)
      have := (hproper S hS).2; omega
    have huniv_not_Fc : (Finset.univ : Finset Q) ∉ Fc := by
      intro h; obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp h
      have h1' := (hproper S hS).1
      obtain ⟨q, hq⟩ := Finset.card_pos.mp h1'
      have : q ∈ Finset.univ \ S := hEq.symm ▸ Finset.mem_univ q
      exact (Finset.mem_sdiff.mp this).2 hq
    by_cases hF0 : F.card = 0
    · omega
    · have h0_ne_univ : (∅ : Finset Q) ≠ Finset.univ := by
        obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have := (hproper S hS).1
        intro h
        have hcard0 : Fintype.card Q = 0 := by
          have := congrArg Finset.card h
          simpa using this.symm
        have := Finset.card_le_univ S
        omega
      have hsub_all : ({∅, Finset.univ} ∪ (F ∪ Fc) : Finset (Finset Q)) ⊆ B := by
        intro X hX
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with (rfl | rfl) | (h | h)
        · exact h0_mem
        · exact huniv_mem
        · exact hF_sub h
        · exact hFc_sub h
      have hdisj_pair : Disjoint ({∅, Finset.univ} : Finset (Finset Q)) (F ∪ Fc) := by
        rw [Finset.disjoint_left]
        intro X hX1 hX2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX1
        simp only [Finset.mem_union] at hX2
        rcases hX1 with rfl | rfl <;> rcases hX2 with h | h
        · exact h0_not_F h
        · exact h0_not_Fc h
        · exact huniv_not_F h
        · exact huniv_not_Fc h
      have hcard_all : ({∅, Finset.univ} ∪ (F ∪ Fc) : Finset (Finset Q)).card = 2 + 2 * F.card := by
        rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_union_of_disjoint hdisj_FFc,
            Finset.card_pair h0_ne_univ, hFc_card]
        omega
      have hle := Finset.card_le_card hsub_all
      rw [hcard_all] at hle
      have hpow : 3 * 2 ^ (d - 2) = 2 * (3 * 2 ^ (d - 3)) := by
        have : d - 2 = (d - 3) + 1 := by omega
        rw [this, pow_succ]; ring
      omega
  -- Now consider `W' = span {indQ S | S ∈ B} ≤ W` and the atom partition `P = atomPartition B`.
  let W' : Submodule ℚ (Q → ℚ) := Submodule.span ℚ ((B : Set (Finset Q)).image indQ)
  have hW'_le : W' ≤ W := by
    rw [Submodule.span_le]
    rintro v ⟨S, hS, rfl⟩
    exact (Finset.mem_filter.mp hS).2
  have h1_mem_W' : (fun _ : Q => (1 : ℚ)) ∈ W' := by
    have huniv_B : (Finset.univ : Finset Q) ∈ B := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have : indQ (Finset.univ : Finset Q) = fun _ => (1 : ℚ) := by ext q; simp [indQ]
      rw [this]; exact h1
    have : (fun _ : Q => (1 : ℚ)) = indQ (Finset.univ : Finset Q) := by ext q; simp [indQ]
    rw [this]; exact Submodule.subset_span ⟨Finset.univ, huniv_B, rfl⟩
  let d' := Module.finrank ℚ W'
  have hd'_le : d' ≤ d := le_trans (Submodule.finrank_mono hW'_le) hdim
  let P := atomPartition B
  have hP_part := atomPartition_isPartition B
  -- Every `f ∈ W'` is constant on each atom `A ∈ P`.
  have hconst : ∀ f ∈ W', ∀ A ∈ P, ∀ p ∈ A, ∀ q ∈ A, f p = f q := by
    intro f hf A hA p hp q hq
    induction hf using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨S, hS, rfl⟩ := hv
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hA
      have hp' := (Finset.mem_filter.mp hp).2 S hS
      have hq' := (Finset.mem_filter.mp hq).2 S hS
      simp only [indQ]
      by_cases h : r ∈ S
      · simp [hp'.mpr h, hq'.mpr h]
      · simp [mt hp'.mp h, mt hq'.mp h]
    | zero => rfl
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul c x _ ihx => simp [ihx]
  -- Choose a representative `rep A ∈ A` for each atom `A ∈ P`.
  let rep : {A : Finset Q // A ∈ P} → Q := fun A => (hP_part.nonempty A.1 A.2).choose
  have hrep_mem : ∀ A : {A : Finset Q // A ∈ P}, rep A ∈ A.1 := fun A =>
    (hP_part.nonempty A.1 A.2).choose_spec
  -- Define the injective linear map `Φ : W' → ({A // A ∈ P} → ℚ)` evaluating at `rep A`.
  let Φ : W' →ₗ[ℚ] ({A : Finset Q // A ∈ P} → ℚ) :=
    { toFun := fun f A => f.1 (rep A)
      map_add' := fun f g => by ext A; rfl
      map_smul' := fun c f => by ext A; rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    apply Subtype.ext
    ext q
    obtain ⟨A, hA, hqA⟩ := hP_part.cover q
    have h1' := hconst f.1 f.2 A hA q hqA (rep ⟨A, hA⟩) (hrep_mem ⟨A, hA⟩)
    have h2' := hconst g.1 g.2 A hA q hqA (rep ⟨A, hA⟩) (hrep_mem ⟨A, hA⟩)
    have h3' : f.1 (rep ⟨A, hA⟩) = g.1 (rep ⟨A, hA⟩) := congrFun hfg ⟨A, hA⟩
    linarith
  have hd'_le_P : d' ≤ P.card := by
    have h := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    simpa [Module.finrank_pi, Fintype.card_coe] using h
  -- Now split on whether `P.card = d ∧ d' = d` (Boolean case) vs non-Boolean!
  by_cases hBool : P.card = d ∧ d' = d
  · left
    refine ⟨P, hP_part, hBool.1, ?_⟩
    have hΦ_bij : Function.Bijective Φ := by
      have hfin : Module.finrank ℚ W' = Module.finrank ℚ ({A : Finset Q // A ∈ P} → ℚ) := by
        simp [Module.finrank_pi, Fintype.card_coe, d', hBool.1, hBool.2]
      exact ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj⟩
    intro A hA
    let δ : {X : Finset Q // X ∈ P} → ℚ := fun X => if X.1 = A then 1 else 0
    obtain ⟨f, hf⟩ := hΦ_bij.2 δ
    have hf_eq : f.1 = indQ A := by
      ext q
      obtain ⟨X, hX, hqX⟩ := hP_part.cover q
      have h1' := hconst f.1 f.2 X hX q hqX (rep ⟨X, hX⟩) (hrep_mem ⟨X, hX⟩)
      have h2' : f.1 (rep ⟨X, hX⟩) = δ ⟨X, hX⟩ := congrFun hf ⟨X, hX⟩
      rw [h1', h2']
      simp only [δ, indQ]
      by_cases hXA : X = A
      · subst hXA; simp [hqX]
      · have hnot : q ∉ A := fun hqA => hXA (hP_part.unique_block hX hA hqX hqA)
        simp [hXA, hnot]
    rw [← hf_eq]
    exact hW'_le f.2
  · right
    apply hF_of_B
    obtain ⟨I, hI_card, hI_inj⟩ := exists_injective_coords Φ hΦ_inj
    -- Map `B` injectively into `({a // a ∈ I} → Bool)` by `S ↦ (fun a => decide (rep a.1 ∈ S))`.
    let evalB : Finset Q → ({a : {A : Finset Q // A ∈ P} // a ∈ I} → Bool) :=
      fun S a => decide (rep a.1 ∈ S)
    have hevalB_inj : Set.InjOn evalB (B : Set (Finset Q)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hmem1 : indQ S₁ ∈ W' := Submodule.subset_span ⟨S₁, hS₁, rfl⟩
      have hmem2 : indQ S₂ ∈ W' := Submodule.subset_span ⟨S₂, hS₂, rfl⟩
      have hdiff0 : (⟨indQ S₁, hmem1⟩ : W') - ⟨indQ S₂, hmem2⟩ = 0 := by
        apply hI_inj
        intro a ha
        have hb : decide (rep a ∈ S₁) = decide (rep a ∈ S₂) := congrFun heq ⟨a, ha⟩
        have hiff : rep a ∈ S₁ ↔ rep a ∈ S₂ := by simpa using hb
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub, Pi.sub_apply, indQ]
        by_cases h : rep a ∈ S₁
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      have hind_eq : indQ S₁ = indQ S₂ := sub_eq_zero.mp (congrArg Subtype.val hdiff0)
      ext q
      have hq := congrFun hind_eq q
      simp only [indQ] at hq
      by_cases h1' : q ∈ S₁ <;> by_cases h2' : q ∈ S₂ <;> simp [h1', h2'] at hq ⊢
    by_cases hd'_lt : d' ≤ d - 1
    · -- `B.card ≤ 2 ^ d' ≤ 2 ^ (d - 1) ≤ 3 * 2 ^ (d - 2)`!
      have hB_le : B.card ≤ 2 ^ d' := by
        calc B.card = (B.image evalB).card := (Finset.card_image_of_injOn hevalB_inj).symm
          _ ≤ Fintype.card ({a : {A : Finset Q // A ∈ P} // a ∈ I} → Bool) :=
              Finset.card_le_univ _
          _ = 2 ^ d' := by simp [Fintype.card_fun, hI_card, d']
      have hpow1 : 2 ^ d' ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) hd'_lt
      have hpow2 : 2 ^ (d - 1) ≤ 3 * 2 ^ (d - 2) := by
        have : d - 1 = (d - 2) + 1 := by omega
        rw [this, pow_succ]; omega
      omega
    · -- Here `d' = d` and `P.card > d` (since `¬ (P.card = d ∧ d' = d)` and `d' ≤ P.card`)!
      have hd'_eq : d' = d := by omega
      have hP_gt : d < P.card := by omega
      have hI_lt : I.card < Fintype.card {A : Finset Q // A ∈ P} := by
        rw [Fintype.card_coe]; omega
      obtain ⟨j, hj_not⟩ : ∃ j : {A : Finset Q // A ∈ P}, j ∉ I := by
        by_contra hall; push_neg at hall
        have hsub : Finset.univ ⊆ I := fun x _ => hall x
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      -- The restriction `Ψ : W' →ₗ[ℚ] ({a // a ∈ I} → ℚ)` is bijective!
      let Ψ : W' →ₗ[ℚ] ({a : {A : Finset Q // A ∈ P} // a ∈ I} → ℚ) :=
        { toFun := fun f a => Φ f a.1
          map_add' := fun x y => by ext a; simp [map_add]
          map_smul' := fun c x => by ext a; simp [map_smul] }
      have hΨ_inj : Function.Injective Ψ := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        exact hI_inj f (fun a ha => congrFun hf ⟨a, ha⟩)
      have hΨ_bij : Function.Bijective Ψ := by
        have hfin : Module.finrank ℚ W' =
            Module.finrank ℚ ({a : {A : Finset Q // A ∈ P} // a ∈ I} → ℚ) := by
          simp [Module.finrank_pi, Fintype.card_coe, hI_card, d']
        exact ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΨ_inj⟩
      -- Define `α a := Φ (Ψ⁻¹ (basis a)) j`, so `Φ f j = ∑ a, α a * Φ f a` for all `f ∈ W'`!
      let eΨ : W' ≃ₗ[ℚ] ({a : {A : Finset Q // A ∈ P} // a ∈ I} → ℚ) :=
        LinearEquiv.ofBijective Ψ hΨ_bij
      let α : {a : {A : Finset Q // A ∈ P} // a ∈ I} → ℚ := fun a =>
        Φ (eΨ.symm (fun b => if b = a then 1 else 0)) j
      have hlin : ∀ f : W', Φ f j = ∑ a : {a : {A : Finset Q // A ∈ P} // a ∈ I}, α a * Φ f a.1 := by
        intro f
        have hdecomp : Ψ f = ∑ a, (Φ f a.1) • (fun b => if b = a then (1 : ℚ) else 0) := by
          ext b
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; simp [Ne.symm hab]
          · intro h; exact absurd (Finset.mem_univ b) h
        have hf_eq : f = ∑ a, (Φ f a.1) • eΨ.symm (fun b => if b = a then (1 : ℚ) else 0) := by
          apply eΨ.injective
          simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
          exact hdecomp
        conv_lhs => rw [hf_eq]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α]
        apply Finset.sum_congr rfl
        intro a _; ring
      -- Evaluating `hlin` at `1 ∈ W'` gives `∑ a, α a = 1`.
      have hsum_α : ∑ a, α a = 1 := by
        have h := hlin ⟨fun _ => 1, h1_mem_W'⟩
        simpa [Φ] using h.symm
      -- For every `S ∈ B`, `∑ a, (if evalB S a then α a else 0) = indQ S (rep j) ∈ {0, 1}`.
      have heval_eq : ∀ S ∈ B,
          (∑ a, if evalB S a then α a else 0) = if rep j ∈ S then 1 else 0 := by
        intro S hS
        have hmemS : indQ S ∈ W' := Submodule.subset_span ⟨S, hS, rfl⟩
        have h := hlin ⟨indQ S, hmemS⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, indQ] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro a _
        simp only [evalB]
        by_cases ha : rep a.1 ∈ S <;> simp [ha]
      -- For every `a ∈ I`, `a ≠ j` (since `j ∉ I`), so some `S ∈ B` separates `rep j` from `rep a.1`!
      have hdist : ∀ a : {a : {A : Finset Q // A ∈ P} // a ∈ I},
          ∃ f ∈ B.image evalB, (∑ k, if f k then α k else 0) ≠ if f a then 1 else 0 := by
        intro a
        have hne_atom : j.1 ≠ a.1.1 := fun h => hj_not (Subtype.ext h ▸ a.2)
        have hsep : ∃ S ∈ B, ¬ (rep j ∈ S ↔ rep a.1 ∈ S) := by
          by_contra hall; push_neg at hall
          have hmem_j : rep j ∈ atomOf B (rep a.1) := by
            simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hall
          have ha_eq : atomOf B (rep a.1) = a.1.1 :=
            hP_part.unique_block (Finset.mem_image_of_mem _ (Finset.mem_univ _)) a.1.2
              (by simp [atomOf]) (hrep_mem a.1)
          have hrep_in_a : rep j ∈ a.1.1 := ha_eq ▸ hmem_j
          exact hne_atom (hP_part.unique_block j.2 a.1.2 (hrep_mem j) hrep_in_a)
        obtain ⟨S, hS, hSsep⟩ := hsep
        refine ⟨evalB S, Finset.mem_image_of_mem evalB hS, ?_⟩
        rw [heval_eq S hS]
        simp only [evalB]
        by_cases hjS : rep j ∈ S <;> by_cases haS : rep a.1 ∈ S <;> simp [hjS, haS] at hSsep ⊢
      -- Apply `exists_three_nonzero_of_distinguish` + `card_affine_01_solutions_le`!
      obtain ⟨i₁, i₂, i₃, hne12, hne13, hne23, h1', h2', h3'⟩ :=
        exists_three_nonzero_of_distinguish α hsum_α (B.image evalB)
          (fun f hf => by
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf
            rw [heval_eq S hS]
            by_cases h : rep j ∈ S <;> simp [h])
          hdist
      have hcard_le := card_affine_01_solutions_le α i₁ i₂ i₃ hne12 hne13 hne23 h1' h2' h3'
      have hsub_img : B.image evalB ⊆ Finset.univ.filter (fun f =>
          let v := ∑ a, if f a then α a else 0
          v = 0 ∨ v = 1) := by
        intro f hf
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [heval_eq S hS]
        by_cases h : rep j ∈ S <;> simp [h]
      have hcard_I : Fintype.card {a : {A : Finset Q // A ∈ P} // a ∈ I} = d := by
        rw [Fintype.card_coe, hI_card]; exact hd'_eq
      calc B.card = (B.image evalB).card := (Finset.card_image_of_injOn hevalB_inj).symm
        _ ≤ _ := Finset.card_le_card hsub_img
        _ ≤ 3 * 2 ^ (Fintype.card {a : {A : Finset Q // A ∈ P} // a ∈ I} - 2) := hcard_le
        _ = 3 * 2 ^ (d - 2) := by rw [hcard_I]

end NonBooleanRigidity

end Cerny.NonBooleanSubspace
