import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import Cerny.Defs
import Cerny.NoStar
import Cerny.NewDiscoveries
import Cerny.PreimageOrbitGrowth

/-!
# NO-STAR Bridge (`Cerny/NoStarBridge.lean`)

Connects the abstract combinatorial NO-STAR theorem (`Cerny.NoStar.card_closed_nonempty_of_partition_chain_le`)
to the cut-graph length-span theory (`lengthSpan_eq_cut_span_of_rank_one_letters`) and the
orbit-growth Černý assembly (`Cerny.PreimageOrbitGrowth.cerny_of_bounded_excess_orbit`).

Main components:
1. **Cut-graph partition dimension theorem**: for any symmetric edge relation `E` on `Q`,
   the cut-space `span {e_x - e_y | E x y}` equals the kernel of the block-sum map `Φ`, so
   `finrank (cutSpan E) + (components E).card = Fintype.card Q`.
2. **Front-generation lemma (`lengthSpan_front_eq`)**: when `dim L(ℓ) = ℓ` for `1 ≤ ℓ ≤ r`
   and `v_0, ..., v_{r-1}` span `L(r)` with `v_j = R[a]^j v_0`, we have
   `L(r + t) = L(r) + span {R[u] v_{r-1} | u.length ≤ t}` for all `t ≥ 0`.
3. **Partition-chain instantiation**: under rank `n - 1`, order `2r` (`r ≥ 3`), `n ≥ 2r + 2`,
   constructs `PartitionChainSetup A` and proves `|Bad 0| ≤ 3 * 2 ^ (r - 2)`.
-/

namespace Cerny.NoStarBridge

open Cerny BalancedPermutations Cerny.NoStar Cerny.NonStarCutGraph Cerny.NewDiscoveries
  Cerny.PreimageOrbitGrowth

section CutGraphDimension

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Undirected reachability relation (reflexive-transitive-symmetric closure) of `E`. -/
def symmReach (E : Q → Q → Prop) (x y : Q) : Prop :=
  Relation.ReflTransGen (fun u v => E u v ∨ E v u) x y

lemma symmReach_refl (E : Q → Q → Prop) (x : Q) : symmReach E x x :=
  Relation.ReflTransGen.refl

lemma symmReach_trans (E : Q → Q → Prop) {x y z : Q}
    (h1 : symmReach E x y) (h2 : symmReach E y z) : symmReach E x z :=
  h1.trans h2

lemma symmReach_symm (E : Q → Q → Prop) {x y : Q} (h : symmReach E x y) : symmReach E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (hstep.elim Or.inr Or.inl) ih

/-- Connected component of `q` in the undirected graph of `E`. -/
noncomputable def compOf (E : Q → Q → Prop) (q : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun p => symmReach E q p)

lemma mem_compOf_iff (E : Q → Q → Prop) (q p : Q) : p ∈ compOf E q ↔ symmReach E q p := by
  classical
  simp [compOf]

lemma mem_compOf_self (E : Q → Q → Prop) (q : Q) : q ∈ compOf E q :=
  (mem_compOf_iff E q q).mpr (symmReach_refl E q)

lemma compOf_eq_of_reach (E : Q → Q → Prop) {x y : Q} (h : symmReach E x y) :
    compOf E x = compOf E y := by
  ext z
  simp only [mem_compOf_iff]
  exact ⟨fun hxz => symmReach_trans E (symmReach_symm E h) hxz,
         fun hyz => symmReach_trans E h hyz⟩

/-- The partition of `Q` into connected components of `E`. -/
noncomputable def compPartition (E : Q → Q → Prop) : Finset (Finset Q) :=
  Finset.univ.image (compOf E)

lemma compPartition_isPartition (E : Q → Q → Prop) : IsPartition (compPartition E) where
  nonempty := by
    intro B hB
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨q, mem_compOf_self E q⟩
  disjoint := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (mem_compOf_iff E q₁ z).mp hz₁
    have h2 := (mem_compOf_iff E q₂ z).mp hz₂
    exact hne (compOf_eq_of_reach E (symmReach_trans E h1 (symmReach_symm E h2)))
  cover := by
    intro q
    exact ⟨compOf E q, Finset.mem_image_of_mem _ (Finset.mem_univ q), mem_compOf_self E q⟩

/-- Cut-space spanned by `e_x - e_y` over edges `E x y`. -/
def cutSpan (E : Q → Q → Prop) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {v : Q → ℚ | ∃ x y : Q, E x y ∧ v = basisVec x - basisVec y}

lemma basisVec_sub_mem_cutSpan_of_reach (E : Q → Q → Prop) {x y : Q} (h : symmReach E x y) :
    basisVec x - basisVec y ∈ cutSpan E := by
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    have hstep : basisVec b - basisVec c ∈ cutSpan E := by
      rcases hbc with hbc | hcb
      · exact Submodule.subset_span ⟨b, c, hbc, rfl⟩
      · have hmem : basisVec c - basisVec b ∈ cutSpan E :=
          Submodule.subset_span ⟨c, b, hcb, rfl⟩
        have hneg := (cutSpan E).neg_mem hmem
        simpa [neg_sub] using hneg
    have hsum := (cutSpan E).add_mem ih hstep
    simpa [sub_add_sub_cancel] using hsum

/-- Block-sum linear map `Φ : (Q → ℚ) → (compPartition E → ℚ)`. -/
noncomputable def blockSumMap (E : Q → Q → Prop) :
    (Q → ℚ) →ₗ[ℚ] ({B : Finset Q // B ∈ compPartition E} → ℚ) where
  toFun f B := ∑ q ∈ B.1, f q
  map_add' f g := by ext B; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext B; simp [Finset.mul_sum]

lemma blockSumMap_surjective (E : Q → Q → Prop) :
    Function.Surjective (blockSumMap E) := by
  classical
  intro g
  have hpart := compPartition_isPartition E
  let rep : {B : Finset Q // B ∈ compPartition E} → Q := fun B =>
    (hpart.nonempty B.1 B.2).choose
  have hrep_mem : ∀ B : {B : Finset Q // B ∈ compPartition E}, rep B ∈ B.1 := fun B =>
    (hpart.nonempty B.1 B.2).choose_spec
  refine ⟨∑ B : {B : Finset Q // B ∈ compPartition E}, g B • basisVec (rep B), ?_⟩
  ext B
  simp only [blockSumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single B]
  · simp only [basisVec]
    rw [Finset.sum_eq_single (rep B)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hnot; exact absurd (hrep_mem B) hnot
  · intro B' _ hne
    apply Finset.sum_eq_zero
    intro q hq
    have hq_ne : q ≠ rep B' := by
      intro heq
      have h1 : rep B' ∈ B.1 := heq ▸ hq
      have h2 : rep B' ∈ B'.1 := hrep_mem B'
      have hBeq : B.1 = B'.1 := hpart.unique_block B.2 B'.2 h1 h2
      exact hne (Subtype.ext hBeq.symm)
    simp [basisVec, hq_ne]
  · intro h; exact absurd (Finset.mem_univ B) h

lemma ker_blockSumMap_eq_cutSpan (E : Q → Q → Prop) :
    LinearMap.ker (blockSumMap E) = cutSpan E := by
  classical
  have hpart := compPartition_isPartition E
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hsum_zero : ∀ B ∈ compPartition E, ∑ q ∈ B, f q = 0 := fun B hB =>
      congrFun hf ⟨B, hB⟩
    let rep : {B : Finset Q // B ∈ compPartition E} → Q := fun B =>
      (hpart.nonempty B.1 B.2).choose
    have hrep_mem : ∀ B : {B : Finset Q // B ∈ compPartition E}, rep B ∈ B.1 := fun B =>
      (hpart.nonempty B.1 B.2).choose_spec
    have hf_eq : f = ∑ B : {B : Finset Q // B ∈ compPartition E},
        ∑ q ∈ B.1, f q • (basisVec q - basisVec (rep B)) := by
      ext x
      obtain ⟨Bx, hBx, hxBx⟩ := hpart.cover x
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨Bx, hBx⟩]
      · simp only [mul_sub]
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ q ∈ Bx, f q * basisVec q x = f x := by
          rw [Finset.sum_eq_single x]
          · simp [basisVec]
          · intro q _ hq; simp [basisVec, hq.symm]
          · intro h; exact absurd hxBx h
        have h2 : ∑ q ∈ Bx, f q * basisVec (rep ⟨Bx, hBx⟩) x = 0 := by
          rw [← Finset.sum_mul, hsum_zero Bx hBx, zero_mul]
        linarith
      · intro B' _ hne
        apply Finset.sum_eq_zero
        intro q hq
        have hx_not : x ∉ B'.1 := fun hx' =>
          hne (Subtype.ext (hpart.unique_block B'.2 hBx hx' hxBx))
        have hq_ne : x ≠ q := fun h => hx_not (h ▸ hq)
        have hrep_ne : x ≠ rep B' := fun h => hx_not (h ▸ hrep_mem B')
        simp [basisVec, hq_ne, hrep_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hf_eq]
    apply Submodule.sum_mem
    intro B _
    apply Submodule.sum_mem
    intro q hq
    apply Submodule.smul_mem
    have hreach : symmReach E q (rep B) := by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp B.2
      have hq' : symmReach E p q := (mem_compOf_iff E p q).mp (hp ▸ hq)
      have hr' : symmReach E p (rep B) := (mem_compOf_iff E p (rep B)).mp (hp ▸ hrep_mem B)
      exact symmReach_trans E (symmReach_symm E hq') hr'
    exact basisVec_sub_mem_cutSpan_of_reach E hreach
  · rw [cutSpan, Submodule.span_le]
    rintro v ⟨x, y, hxy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext B
    simp only [blockSumMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.zero_apply,
      Finset.sum_sub_distrib]
    have hreach : symmReach E x y := Relation.ReflTransGen.single (Or.inl hxy)
    have hiff : x ∈ B.1 ↔ y ∈ B.1 := by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp B.2
      rw [← hp, mem_compOf_iff, mem_compOf_iff]
      exact ⟨fun h => symmReach_trans E h hreach,
             fun h => symmReach_trans E h (symmReach_symm E hreach)⟩
    have hsum_basis : ∀ z : Q, ∑ q ∈ B.1, basisVec z q = if z ∈ B.1 then 1 else 0 := by
      intro z
      by_cases hz : z ∈ B.1
      · rw [if_pos hz, Finset.sum_eq_single z]
        · simp [basisVec]
        · intro q _ hq; simp [basisVec, hq]
        · intro h; exact absurd hz h
      · rw [if_neg hz]
        apply Finset.sum_eq_zero
        intro q hq
        have hne : q ≠ z := fun h => hz (h ▸ hq)
        simp [basisVec, hne]
    rw [hsum_basis x, hsum_basis y]
    by_cases hx : x ∈ B.1
    · simp [hx, hiff.mp hx]
    · simp [hx, mt hiff.mpr hx]

/-- **Cut-Graph Dimension Formula**: `finrank (cutSpan E) + (compPartition E).card = |Q|`. -/
theorem finrank_cutSpan_add_card_compPartition (E : Q → Q → Prop) :
    Module.finrank ℚ (cutSpan E) + (compPartition E).card = Fintype.card Q := by
  have hker := ker_blockSumMap_eq_cutSpan E
  have hsurj := blockSumMap_surjective E
  have hrt := LinearMap.finrank_range_add_finrank_ker (blockSumMap E)
  have hrange : LinearMap.range (blockSumMap E) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, hker, finrank_top] at hrt
  simp only [Module.finrank_pi, Fintype.card_coe] at hrt
  omega

/-- If `E₁ ≤ E₂` and `(compPartition E₁).card = (compPartition E₂).card + 1`, then
exactly one block `X ∈ compPartition E₂` splits into `B₁ ∪ B₂` in `compPartition E₁`,
all other blocks are unchanged, and some edge of `E₂` connects `B₁` and `B₂`. -/
theorem split_of_compPartition_card_succ {E₁ E₂ : Q → Q → Prop}
    (hsub : ∀ x y, E₁ x y → E₂ x y)
    (hcard : (compPartition E₁).card = (compPartition E₂).card + 1) :
    ∃ X ∈ compPartition E₂, ∃ B₁ ∈ compPartition E₁, ∃ B₂ ∈ compPartition E₁,
      B₁ ≠ B₂ ∧ X = B₁ ∪ B₂ ∧
      (∀ Z ∈ compPartition E₂, Z ≠ X → Z ∈ compPartition E₁) ∧
      (∀ Z ∈ compPartition E₁, Z ≠ B₁ → Z ≠ B₂ → Z ∈ compPartition E₂) ∧
      (∃ u v : Q, E₂ u v ∧ ((u ∈ B₁ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ B₁))) := by
  classical
  have hP1 := compPartition_isPartition E₁
  have hP2 := compPartition_isPartition E₂
  have hreach_mono : ∀ x y, symmReach E₁ x y → symmReach E₂ x y := by
    intro x y h
    induction h with
    | refl => exact symmReach_refl E₂ _
    | tail _ hstep ih =>
      exact ih.tail (hstep.elim (fun h1 => Or.inl (hsub _ _ h1)) (fun h1 => Or.inr (hsub _ _ h1)))
  -- Each block of `P₁` is contained in a unique block of `P₂`.
  have hsub_block : ∀ B ∈ compPartition E₁, ∃ X ∈ compPartition E₂, B ⊆ X := by
    intro B hB
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨compOf E₂ q, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    intro z hz
    exact (mem_compOf_iff E₂ q z).mpr (hreach_mono q z ((mem_compOf_iff E₁ q z).mp hz))
  -- For each `X ∈ P₂`, let `fib X` be the blocks of `P₁` contained in `X`.
  let fib : Finset Q → Finset (Finset Q) := fun X =>
    (compPartition E₁).filter (fun B => B ⊆ X)
  have hfib_pos : ∀ X ∈ compPartition E₂, 1 ≤ (fib X).card := by
    intro X hX
    obtain ⟨q, hqX⟩ := hP2.nonempty X hX
    have hq_mem : compOf E₁ q ∈ fib X := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
      intro z hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hX
      exact (mem_compOf_iff E₂ p z).mpr
        (symmReach_trans E₂ ((mem_compOf_iff E₂ p q).mp hqX)
          (hreach_mono q z ((mem_compOf_iff E₁ q z).mp hz)))
    exact Finset.card_pos.mpr ⟨_, hq_mem⟩
  have hfib_disj : ∀ X₁ ∈ compPartition E₂, ∀ X₂ ∈ compPartition E₂, X₁ ≠ X₂ →
      Disjoint (fib X₁) (fib X₂) := by
    intro X₁ hX₁ X₂ hX₂ hne
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    rw [Finset.mem_filter] at hB₁ hB₂
    obtain ⟨q, hqB⟩ := hP1.nonempty B hB₁.1
    exact hne (hP2.unique_block hX₁ hX₂ (hB₁.2 hqB) (hB₂.2 hqB))
  have hfib_biUnion : (compPartition E₂).biUnion fib = compPartition E₁ := by
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_filter, fib]
    constructor
    · rintro ⟨_, _, hB, _⟩; exact hB
    · intro hB
      obtain ⟨X, hX, hBX⟩ := hsub_block B hB
      exact ⟨X, hX, hB, hBX⟩
  have hsum_fib : ∑ X ∈ compPartition E₂, (fib X).card = (compPartition E₁).card := by
    rw [← Finset.card_biUnion (fun X₁ hX₁ X₂ hX₂ hne => hfib_disj X₁ hX₁ X₂ hX₂ hne),
        hfib_biUnion]
  have hsum_excess : ∑ X ∈ compPartition E₂, ((fib X).card - 1) = 1 := by
    have h1 : ∑ X ∈ compPartition E₂, ((fib X).card - 1) + (compPartition E₂).card =
        ∑ X ∈ compPartition E₂, (fib X).card := by
      have hconst : (compPartition E₂).card = ∑ _X ∈ compPartition E₂, 1 := by simp
      rw [hconst, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro X hX; have := hfib_pos X hX; omega
    omega
  -- Hence there is a unique `X ∈ compPartition E₂` with `(fib X).card = 2`, and all others have `1`.
  have hex_X : ∃ X ∈ compPartition E₂, (fib X).card - 1 ≠ 0 := by
    by_contra h; push_neg at h
    have hz : ∑ X ∈ compPartition E₂, ((fib X).card - 1) = 0 :=
      Finset.sum_eq_zero (fun X hX => h X hX)
    omega
  obtain ⟨X, hX, hX_ne0⟩ := hex_X
  have hX_eq1 : (fib X).card - 1 = 1 ∧ ∀ Z ∈ compPartition E₂, Z ≠ X → (fib Z).card - 1 = 0 := by
    have hsplit_sum := Finset.add_sum_erase (compPartition E₂) (fun Z => (fib Z).card - 1) hX
    rw [hsum_excess] at hsplit_sum
    have hrest_zero : ∑ Z ∈ (compPartition E₂).erase X, ((fib Z).card - 1) = 0 := by omega
    refine ⟨by omega, fun Z hZ hZX => ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hrest_zero) Z (Finset.mem_erase.mpr ⟨hZX, hZ⟩)
  have hfibX_card : (fib X).card = 2 := by have := hfib_pos X hX; omega
  obtain ⟨B₁, B₂, hB₁₂, hfibX_eq⟩ := Finset.card_eq_two.mp hfibX_card
  have hB₁_fib : B₁ ∈ fib X := by rw [hfibX_eq]; simp
  have hB₂_fib : B₂ ∈ fib X := by rw [hfibX_eq]; simp
  rw [Finset.mem_filter] at hB₁_fib hB₂_fib
  have hX_union : X = B₁ ∪ B₂ := by
    ext q
    constructor
    · intro hqX
      obtain ⟨B, hB, hqB⟩ := hP1.cover q
      have hBX : B ⊆ X := by
        obtain ⟨X', hX', hBX'⟩ := hsub_block B hB
        have hXX' : X' = X := hP2.unique_block hX' hX (hBX' hqB) hqX
        exact hXX' ▸ hBX'
      have hBfib : B ∈ fib X := Finset.mem_filter.mpr ⟨hB, hBX⟩
      rw [hfibX_eq] at hBfib
      rcases Finset.mem_insert.mp hBfib with rfl | hB2
      · exact Finset.mem_union_left B₂ hqB
      · rw [Finset.mem_singleton.mp hB2] at hqB
        exact Finset.mem_union_right B₁ hqB
    · intro hq
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · exact hB₁_fib.2 hq1
      · exact hB₂_fib.2 hq2
  have hZ_same : ∀ Z ∈ compPartition E₂, Z ≠ X → Z ∈ compPartition E₁ := by
    intro Z hZ hZX
    have hcard1 : (fib Z).card = 1 := by
      have := hfib_pos Z hZ; have := hX_eq1.2 Z hZ hZX; omega
    obtain ⟨B, hfibZ_eq⟩ := Finset.card_eq_one.mp hcard1
    have hB_fib : B ∈ fib Z := by rw [hfibZ_eq]; simp
    rw [Finset.mem_filter] at hB_fib
    have hBZ : Z = B := by
      ext q
      constructor
      · intro hqZ
        obtain ⟨B', hB', hqB'⟩ := hP1.cover q
        obtain ⟨Z', hZ', hB'Z'⟩ := hsub_block B' hB'
        have hZZ' : Z' = Z := hP2.unique_block hZ' hZ (hB'Z' hqB') hqZ
        have hB'fib : B' ∈ fib Z := Finset.mem_filter.mpr ⟨hB', hZZ' ▸ hB'Z'⟩
        rw [hfibZ_eq, Finset.mem_singleton] at hB'fib
        exact hB'fib ▸ hqB'
      · exact fun hq => hB_fib.2 hq
    exact hBZ ▸ hB_fib.1
  have hZ_back : ∀ Z ∈ compPartition E₁, Z ≠ B₁ → Z ≠ B₂ → Z ∈ compPartition E₂ := by
    intro Z hZ hZ1 hZ2
    obtain ⟨Y, hY, hZY⟩ := hsub_block Z hZ
    have hYX : Y ≠ X := by
      intro heq
      have hZfib : Z ∈ fib X := Finset.mem_filter.mpr ⟨hZ, heq ▸ hZY⟩
      rw [hfibX_eq] at hZfib
      rcases Finset.mem_insert.mp hZfib with rfl | h2
      · exact hZ1 rfl
      · exact hZ2 (Finset.mem_singleton.mp h2)
    have hY_in_P1 : Y ∈ compPartition E₁ := hZ_same Y hY hYX
    obtain ⟨q, hqZ⟩ := hP1.nonempty Z hZ
    have hZY_eq : Z = Y := hP1.unique_block hZ hY_in_P1 hqZ (hZY hqZ)
    exact hZY_eq ▸ hY
  -- Finally, since `X = B₁ ∪ B₂` is connected in `E₂`, there is an edge of `E₂` between `B₁` and `B₂`.
  have hedge : ∃ u v : Q, E₂ u v ∧ ((u ∈ B₁ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ B₁)) := by
    obtain ⟨q₁, hq₁⟩ := hP1.nonempty B₁ hB₁_fib.1
    obtain ⟨q₂, hq₂⟩ := hP1.nonempty B₂ hB₂_fib.1
    have hreach12 : symmReach E₂ q₁ q₂ := by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hX
      have h1 := (mem_compOf_iff E₂ p q₁).mp (hp ▸ hB₁_fib.2 hq₁)
      have h2 := (mem_compOf_iff E₂ p q₂).mp (hp ▸ hB₂_fib.2 hq₂)
      exact symmReach_trans E₂ (symmReach_symm E₂ h1) h2
    -- Walk from `q₁ ∈ B₁` to `q₂ ∈ B₂` must cross from `B₁` to `B₂` (since `B₁ ∪ B₂ = X`).
    have hcross : ∀ x y, symmReach E₂ x y → x ∈ B₁ → y ∈ B₂ →
        ∃ u v : Q, (E₂ u v ∨ E₂ v u) ∧ u ∈ B₁ ∧ v ∈ B₂ := by
      intro x y h
      induction h with
      | refl =>
        intro hx1 hx2
        exact absurd hx2 (Finset.disjoint_left.mp (hP1.disjoint B₁ hB₁_fib.1 B₂ hB₂_fib.1 hB₁₂) hx1)
      | @tail b c hxb hbc ih =>
        intro hx1 hc2
        by_cases hb1 : b ∈ B₁
        · exact ⟨b, c, hbc, hb1, hc2⟩
        · have hbX : b ∈ X := by
            obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hX
            have hp_x : symmReach E₂ p x := (mem_compOf_iff E₂ p x).mp (hp ▸ hB₁_fib.2 hx1)
            exact hp ▸ (mem_compOf_iff E₂ p b).mpr (symmReach_trans E₂ hp_x hxb)
          rw [hX_union] at hbX
          exact ih hx1 ((Finset.mem_union.mp hbX).resolve_left hb1)
    obtain ⟨u, v, huv, hu1, hv2⟩ := hcross q₁ q₂ hreach12 hq₁ hq₂
    rcases huv with huv | hvu
    · exact ⟨u, v, huv, Or.inl ⟨hu1, hv2⟩⟩
    · exact ⟨v, u, hvu, Or.inr ⟨hv2, hu1⟩⟩
  exact ⟨X, hX, B₁, hB₁_fib.1, B₂, hB₂_fib.1, hB₁₂, hX_union, hZ_same, hZ_back, hedge⟩

end CutGraphDimension

section FrontGeneration

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Front-Generation Lemma**:
If `lengthSpan A l = span {e_{x₀·u} - e_{y₀·u} | |u| ≤ l - 1}` for all `l ≥ 1`, and
`lengthSpan A r = span {R[a]^j (e_{x₀} - e_{y₀}) | j < r}`, then for all `t ≥ 0`,
`lengthSpan A (r + t) = lengthSpan A r ⊔ span {R[u] (R[a]^(r-1) (e_{x₀} - e_{y₀})) | |u| ≤ t}`. -/
theorem lengthSpan_front_eq (A : Aut Q α) (a : α) (x₀ y₀ : Q) (r : ℕ) (hr : 1 ≤ r)
    (hcut : ∀ l, 1 ≤ l → lengthSpan A l = Submodule.span ℚ
      {v : Q → ℚ | ∃ u : List α, u.length ≤ l - 1 ∧
        v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)})
    (hLr : lengthSpan A r = Submodule.span ℚ
      {v : Q → ℚ | ∃ j : ℕ, j < r ∧
        v = basisVec (A.eval x₀ (List.replicate j a)) -
            basisVec (A.eval y₀ (List.replicate j a))})
    (t : ℕ) :
    lengthSpan A (r + t) =
      lengthSpan A r ⊔ Submodule.span ℚ
        {v : Q → ℚ | ∃ u : List α, u.length ≤ t ∧
          v = basisVec (A.eval (A.eval x₀ (List.replicate (r - 1) a)) u) -
              basisVec (A.eval (A.eval y₀ (List.replicate (r - 1) a)) u)} := by
  let x' := A.eval x₀ (List.replicate (r - 1) a)
  let y' := A.eval y₀ (List.replicate (r - 1) a)
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    symm
    rw [sup_eq_left, Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu)]
    rw [hcut r hr]
    exact Submodule.subset_span ⟨List.replicate (r - 1) a, by simp, by simp [x', y', Aut.eval]⟩
  | succ t iht =>
    apply le_antisymm
    · rw [hcut (r + (t + 1)) (by omega), Submodule.span_le]
      rintro v ⟨u, hu, rfl⟩
      cases u using List.reverseRecOn with
      | nil =>
        have h0 : basisVec x₀ - basisVec y₀ ∈ lengthSpan A r := by
          rw [hcut r hr]
          exact Submodule.subset_span ⟨[], by simp, by simp [Aut.eval]⟩
        exact Submodule.mem_sup_left h0
      | append_singleton u' σ =>
        have hu'_le : u'.length ≤ (r + t) - 1 := by simp at hu; omega
        have hmem_prev : basisVec (A.eval x₀ u') - basisVec (A.eval y₀ u') ∈ lengthSpan A (r + t) := by
          rw [hcut (r + t) (by omega)]
          exact Submodule.subset_span ⟨u', hu'_le, rfl⟩
        rw [iht] at hmem_prev
        have hstep_eq : basisVec (A.eval x₀ (u' ++ [σ])) - basisVec (A.eval y₀ (u' ++ [σ])) =
            R A [σ] (basisVec (A.eval x₀ u') - basisVec (A.eval y₀ u')) := by
          rw [map_sub, R_basisVec, R_basisVec]
          simp [Aut.eval_append]
        rw [hstep_eq]
        -- Show `R A [σ]` maps `lengthSpan A r ⊔ front t` into `lengthSpan A r ⊔ front (t + 1)`
        have hmap_sup : ∀ z ∈ lengthSpan A r ⊔ Submodule.span ℚ
            {v : Q → ℚ | ∃ u : List α, u.length ≤ t ∧
              v = basisVec (A.eval x' u) - basisVec (A.eval y' u)},
            R A [σ] z ∈ lengthSpan A r ⊔ Submodule.span ℚ
              {v : Q → ℚ | ∃ u : List α, u.length ≤ t + 1 ∧
                v = basisVec (A.eval x' u) - basisVec (A.eval y' u)} := by
          intro z hz
          rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
          clear hz
          rw [map_add]
          apply Submodule.add_mem
          · rw [hLr] at hz₁
            induction hz₁ using Submodule.span_induction with
            | mem w hw =>
              obtain ⟨j, hj, rfl⟩ := hw
              rw [map_sub, R_basisVec, R_basisVec]
              by_cases hj' : j < r - 1
              · apply Submodule.mem_sup_left
                rw [hcut r hr]
                refine Submodule.subset_span ⟨List.replicate j a ++ [σ], by simp; omega, ?_⟩
                simp [Aut.eval_append]
              · have hjeq : j = r - 1 := by omega
                subst hjeq
                exact Submodule.mem_sup_right (Submodule.subset_span ⟨[σ], by simp, by simp [x', y']⟩)
            | zero => simp
            | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
            | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
          · induction hz₂ using Submodule.span_induction with
            | mem w hw =>
              obtain ⟨w', hw', rfl⟩ := hw
              rw [map_sub, R_basisVec, R_basisVec]
              exact Submodule.mem_sup_right (Submodule.subset_span ⟨w' ++ [σ], by simp; omega, by
                simp [Aut.eval_append]⟩)
            | zero => simp
            | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
            | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
        exact hmap_sup _ hmem_prev
    · apply sup_le
      · rw [hcut r hr, hcut (r + (t + 1)) (by omega)]
        apply Submodule.span_mono
        rintro v ⟨u, hu, rfl⟩
        exact ⟨u, by omega, rfl⟩
      · rw [hcut (r + (t + 1)) (by omega), Submodule.span_le]
        rintro v ⟨u, hu, rfl⟩
        refine Submodule.subset_span ⟨List.replicate (r - 1) a ++ u, by simp; omega, ?_⟩
        simp [x', y', Aut.eval_append]

end FrontGeneration

section PartitionChainInstantiation

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

lemma symmReach_iff_basisVec_sub_mem_cutSpan (E : Q → Q → Prop) (x y : Q) :
    symmReach E x y ↔ basisVec x - basisVec y ∈ cutSpan E := by
  constructor
  · exact basisVec_sub_mem_cutSpan_of_reach E
  · intro hmem
    rw [← ker_blockSumMap_eq_cutSpan, LinearMap.mem_ker] at hmem
    have hBx : compOf E x ∈ compPartition E := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have h0 : ∑ q ∈ compOf E x, (basisVec x - basisVec y) q = 0 :=
      congrFun hmem ⟨compOf E x, hBx⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h0
    have hsum_basis : ∀ z : Q, ∑ q ∈ compOf E x, basisVec z q = if z ∈ compOf E x then 1 else 0 := by
      intro z
      by_cases hz : z ∈ compOf E x
      · rw [if_pos hz, Finset.sum_eq_single z]
        · simp [basisVec]
        · intro q _ hq; simp [basisVec, hq]
        · intro h; exact absurd hz h
      · rw [if_neg hz]
        apply Finset.sum_eq_zero
        intro q hq
        have hne : q ≠ z := fun h => hz (h ▸ hq)
        simp [basisVec, hne]
    rw [hsum_basis x, hsum_basis y, if_pos (mem_compOf_self E x)] at h0
    by_cases hy : y ∈ compOf E x
    · exact (mem_compOf_iff E x y).mp hy
    · rw [if_neg hy] at h0; norm_num at h0

/-- Front-edge relation at level `l ≥ r`: the `r` base antipodal edges `a^j (x₀, y₀)` (`j < r`)
together with the front-propagated edges `(x' · u, y' · u)` for `u.length ≤ l - r`. -/
def frontEdge (A : Aut Q α) (a : α) (x₀ y₀ : Q) (r l : ℕ) (x y : Q) : Prop :=
  (∃ j < r, x = A.eval x₀ (List.replicate j a) ∧ y = A.eval y₀ (List.replicate j a)) ∨
  (∃ u : List α, u.length ≤ l - r ∧
    x = A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∧
    y = A.eval (A.eval y₀ (List.replicate (r - 1) a)) u)

lemma cutSpan_frontEdge_eq_lengthSpan (A : Aut Q α) (a : α) (x₀ y₀ : Q) (r : ℕ) (hr : 1 ≤ r)
    (hcut : ∀ l, 1 ≤ l → lengthSpan A l = Submodule.span ℚ
      {v : Q → ℚ | ∃ u : List α, u.length ≤ l - 1 ∧
        v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)})
    (hLr : lengthSpan A r = Submodule.span ℚ
      {v : Q → ℚ | ∃ j : ℕ, j < r ∧
        v = basisVec (A.eval x₀ (List.replicate j a)) -
            basisVec (A.eval y₀ (List.replicate j a))})
    (l : ℕ) (hl : r ≤ l) :
    cutSpan (frontEdge A a x₀ y₀ r l) = lengthSpan A l := by
  have hfront := lengthSpan_front_eq A a x₀ y₀ r hr hcut hLr (l - r)
  have hl_eq : r + (l - r) = l := by omega
  rw [hl_eq] at hfront
  rw [hfront, hLr]
  apply le_antisymm
  · rw [cutSpan, Submodule.span_le]
    rintro v ⟨x, y, hxy, rfl⟩
    rcases hxy with ⟨j, hj, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, rfl⟩)
  · apply sup_le
    · rw [Submodule.span_le]
      rintro v ⟨j, hj, rfl⟩
      exact Submodule.subset_span ⟨_, _, Or.inl ⟨j, hj, rfl, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro v ⟨u, hu, rfl⟩
      exact Submodule.subset_span ⟨_, _, Or.inr ⟨u, hu, rfl, rfl⟩, rfl⟩

/-- **NO-STAR Bridge Theorem (`card_closed_nonempty_of_front_chain_le`)**:
In the rank `n - 1` front-generation regime (`r ≥ 3`, `m₀ = n - 1 - r ≥ r + 1`),
constructs `PartitionChainSetup A` from the cut-graph partitions `compPartition (frontEdge ... l)`
and proves that the number of proper nonempty out-closed subsets of `(P m₀, H)` is at most
`3 * 2 ^ (r - 2)`. -/
theorem card_closed_nonempty_of_front_chain_le
    (A : Aut Q α) (hSC : A.StronglyConnected) (a : α) (x₀ y₀ : Q) (r m₀ : ℕ)
    (hr : 3 ≤ r) (hm₀ : r + 1 ≤ m₀) (hm₀_card : m₀ + r + 1 = Fintype.card Q)
    (hcut : ∀ l, 1 ≤ l → lengthSpan A l = Submodule.span ℚ
      {v : Q → ℚ | ∃ u : List α, u.length ≤ l - 1 ∧
        v = basisVec (A.eval x₀ u) - basisVec (A.eval y₀ u)})
    (hLr : lengthSpan A r = Submodule.span ℚ
      {v : Q → ℚ | ∃ j : ℕ, j < r ∧
        v = basisVec (A.eval x₀ (List.replicate j a)) -
            basisVec (A.eval y₀ (List.replicate j a))})
    (hdim : ∀ l, r ≤ l → l ≤ m₀ → Module.finrank ℚ (lengthSpan A l) = l)
    (hbal : ∀ l, r ≤ l → l ≤ m₀ → ∀ σ : α, ∀ X ∈ compPartition (frontEdge A a x₀ y₀ r l),
      (A.preimage X [σ]).card = X.card)
    (hPr_move : ∀ Y ∈ compPartition (frontEdge A a x₀ y₀ r r),
      ∃ σ : α, Disjoint (Y.image (fun q => A.step q σ)) Y)
    (hconn : ∀ u w : {B : Finset Q // B ∈ compPartition (frontEdge A a x₀ y₀ r m₀)},
      Relation.ReflTransGen (fun x y : {B : Finset Q // B ∈ compPartition (frontEdge A a x₀ y₀ r m₀)} =>
        (x.1 ≠ y.1 ∧ ∃ u : List α, u.length ≤ m₀ ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ x.1 ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ y.1) ∨
        (y.1 ≠ x.1 ∧ ∃ u : List α, u.length ≤ m₀ ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ y.1 ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ x.1)) u w)
    (hshort_two_leaves : ∀ Astar ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
      (∀ U V, U ∈ compPartition (frontEdge A a x₀ y₀ r m₀) →
        V ∈ compPartition (frontEdge A a x₀ y₀ r m₀) →
        (U ≠ V ∧ ∃ u : List α, u.length ≤ m₀ ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ U ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ V) → V = Astar) →
      ∃ L₁ ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
      ∃ L₂ ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
        L₁ ≠ Astar ∧ L₂ ≠ Astar ∧ L₁ ≠ L₂ ∧
        (L₁ ≠ Astar ∧ ∃ u : List α, u.length ≤ m₀ - 1 ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ L₁ ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ Astar) ∧
        (L₂ ≠ Astar ∧ ∃ u : List α, u.length ≤ m₀ - 1 ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ L₂ ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ Astar))
    (hshort_two_src : ∀ Astar ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
      (∀ U V, U ∈ compPartition (frontEdge A a x₀ y₀ r m₀) →
        V ∈ compPartition (frontEdge A a x₀ y₀ r m₀) →
        (U ≠ V ∧ ∃ u : List α, u.length ≤ m₀ ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ U ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ V) → U = Astar) →
      ∃ L₁ ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
      ∃ L₂ ∈ compPartition (frontEdge A a x₀ y₀ r m₀),
        L₁ ≠ Astar ∧ L₂ ≠ Astar ∧ L₁ ≠ L₂ ∧
        (Astar ≠ L₁ ∧ ∃ u : List α, u.length ≤ m₀ - 1 ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ Astar ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ L₁) ∧
        (Astar ≠ L₂ ∧ ∃ u : List α, u.length ≤ m₀ - 1 ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ Astar ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ L₂))
    [DecidableRel (fun x y : {B : Finset Q // B ∈ compPartition (frontEdge A a x₀ y₀ r m₀)} =>
      x.1 ≠ y.1 ∧ ∃ u : List α, u.length ≤ m₀ ∧
        A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ x.1 ∧
        A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ y.1)] :
    (closedProperNonempty
      (fun x y : {B : Finset Q // B ∈ compPartition (frontEdge A a x₀ y₀ r m₀)} =>
        x.1 ≠ y.1 ∧ ∃ u : List α, u.length ≤ m₀ ∧
          A.eval (A.eval x₀ (List.replicate (r - 1) a)) u ∈ x.1 ∧
          A.eval (A.eval y₀ (List.replicate (r - 1) a)) u ∈ y.1)).card ≤ 3 * 2 ^ (r - 2) := by
  classical
  let x' := A.eval x₀ (List.replicate (r - 1) a)
  let y' := A.eval y₀ (List.replicate (r - 1) a)
  let E : ℕ → Q → Q → Prop := fun l => frontEdge A a x₀ y₀ r l
  let P : ℕ → Finset (Finset Q) := fun l => compPartition (E l)
  have hE_mono : ∀ l₁ l₂, l₁ ≤ l₂ → ∀ x y, E l₁ x y → E l₂ x y := by
    intro l₁ l₂ hle x y hxy
    rcases hxy with h | ⟨u, hu, hx, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, by omega, hx, hy⟩
  have hcard_P : ∀ l, r ≤ l → l ≤ m₀ → (P l).card = Fintype.card Q - l := by
    intro l hl1 hl2
    change (compPartition (E l)).card = Fintype.card Q - l
    have h1 := finrank_cutSpan_add_card_compPartition (E l)
    rw [cutSpan_frontEdge_eq_lengthSpan A a x₀ y₀ r (by omega) hcut hLr l hl1, hdim l hl1 hl2] at h1
    omega
  have hsplit_all : ∀ l, r + 1 ≤ l → l ≤ m₀ →
      ∃ X ∈ P l, ∃ B₁ ∈ P (l - 1), ∃ B₂ ∈ P (l - 1),
        B₁ ≠ B₂ ∧ X = B₁ ∪ B₂ ∧
        (∀ Z ∈ P l, Z ≠ X → Z ∈ P (l - 1)) ∧
        (∀ Z ∈ P (l - 1), Z ≠ B₁ → Z ≠ B₂ → Z ∈ P l) ∧
        (∃ u v : Q, E l u v ∧ ((u ∈ B₁ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ B₁))) := by
    intro l hl1 hl2
    apply split_of_compPartition_card_succ (hE_mono (l - 1) l (by omega))
    change (P (l - 1)).card = (P l).card + 1
    rw [hcard_P (l - 1) (by omega) (by omega), hcard_P l (by omega) hl2]
    omega
  -- For each `k` (`1 ≤ k ≤ m₀ - r`), extract a front edge `(x' · u_k, y' · u_k)` with
  -- `u_k.length ≤ m₀ - k + 1 - r` connecting the two merging blocks of `P (m₀ - k)`.
  have hex_front_edge : ∀ k, 1 ≤ k → k ≤ m₀ - r →
      ∃ u : List α, u.length ≤ (m₀ - k + 1) - r ∧
        ∀ X ∈ P (m₀ - k + 1), ∀ B₁ ∈ P (m₀ - k), ∀ B₂ ∈ P (m₀ - k),
          B₁ ≠ B₂ → X = B₁ ∪ B₂ →
          (A.eval x' u ∈ B₁ ∧ A.eval y' u ∈ B₂) ∨ (A.eval x' u ∈ B₂ ∧ A.eval y' u ∈ B₁) := by
    intro k hk1 hk2
    have hsp := hsplit_all (m₀ - k + 1) (by omega) (by omega)
    have hpred : (m₀ - k + 1) - 1 = m₀ - k := by omega
    rw [hpred] at hsp
    obtain ⟨X₀, hX₀, B₁₀, hB₁₀, B₂₀, hB₂₀, hBne, hX₀eq, hkeep, hback, p, q, hpq, hconn_pq⟩ := hsp
    -- `hpq` cannot be in `E (m₀ - k)` because `p` and `q` lie in distinct blocks of `P (m₀ - k)`.
    have hnot_prev : ¬ E (m₀ - k) p q := by
      intro hprev
      have hreach : symmReach (E (m₀ - k)) p q := Relation.ReflTransGen.single (Or.inl hprev)
      have hPpred := compPartition_isPartition (E (m₀ - k))
      rcases hconn_pq with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
      · have hq1 : q ∈ B₁₀ := by
          obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hB₁₀
          exact (mem_compOf_iff _ z q).mpr (symmReach_trans _ ((mem_compOf_iff _ z p).mp hp1) hreach)
        exact hBne (hPpred.unique_block hB₁₀ hB₂₀ hq1 hq2)
      · have hq2 : q ∈ B₂₀ := by
          obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hB₂₀
          exact (mem_compOf_iff _ z q).mpr (symmReach_trans _ ((mem_compOf_iff _ z p).mp hp2) hreach)
        exact hBne (hPpred.unique_block hB₁₀ hB₂₀ hq1 hq2)
    rcases hpq with hbase | ⟨u, hu, rfl, rfl⟩
    · exact absurd (Or.inl hbase) hnot_prev
    · refine ⟨u, hu, ?_⟩
      intro X hX B₁ hB₁ B₂ hB₂ hne hXeq
      -- Show `{B₁, B₂} = {B₁₀, B₂₀}` (unique splitting block!)
      have hX_eq_X0 : X = X₀ := by
        by_contra hXne
        have hX_in_pred : X ∈ P (m₀ - k) := hkeep X hX hXne
        obtain ⟨z, hz1⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₁ hB₁
        have hzX : z ∈ X := hXeq ▸ Finset.mem_union_left B₂ hz1
        have hB1_eq_X : B₁ = X := (compPartition_isPartition (E (m₀ - k))).unique_block hB₁ hX_in_pred hz1 hzX
        obtain ⟨w, hw2⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₂ hB₂
        have hwX : w ∈ X := hXeq ▸ Finset.mem_union_right B₁ hw2
        have hB2_eq_X : B₂ = X := (compPartition_isPartition (E (m₀ - k))).unique_block hB₂ hX_in_pred hw2 hwX
        exact hne (hB1_eq_X.trans hB2_eq_X.symm)
      subst hX_eq_X0
      have hB1_cases : B₁ = B₁₀ ∨ B₁ = B₂₀ := by
        by_contra hnot; push_neg at hnot
        have hB1_in_next : B₁ ∈ P (m₀ - k + 1) := hback B₁ hB₁ hnot.1 hnot.2
        obtain ⟨z, hz1⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₁ hB₁
        have hB1_eq_X : B₁ = X :=
          (compPartition_isPartition (E (m₀ - k + 1))).unique_block hB1_in_next hX₀ hz1
            (hXeq ▸ Finset.mem_union_left B₂ hz1)
        obtain ⟨w, hw2⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₂ hB₂
        have hw1 : w ∈ B₁ := hB1_eq_X.symm ▸ (hXeq ▸ Finset.mem_union_right B₁ hw2)
        exact hne ((compPartition_isPartition (E (m₀ - k))).unique_block hB₁ hB₂ hw1 hw2)
      have hB2_cases : B₂ = B₁₀ ∨ B₂ = B₂₀ := by
        by_contra hnot; push_neg at hnot
        have hB2_in_next : B₂ ∈ P (m₀ - k + 1) := hback B₂ hB₂ hnot.1 hnot.2
        obtain ⟨z, hz2⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₂ hB₂
        have hB2_eq_X : B₂ = X :=
          (compPartition_isPartition (E (m₀ - k + 1))).unique_block hB2_in_next hX₀ hz2
            (hXeq ▸ Finset.mem_union_right B₁ hz2)
        obtain ⟨w, hw1⟩ := (compPartition_isPartition (E (m₀ - k))).nonempty B₁ hB₁
        have hw2 : w ∈ B₂ := hB2_eq_X.symm ▸ (hXeq ▸ Finset.mem_union_left B₂ hw1)
        exact hne ((compPartition_isPartition (E (m₀ - k))).unique_block hB₁ hB₂ hw1 hw2)
      rcases hB1_cases with rfl | rfl <;> rcases hB2_cases with rfl | rfl
      · exact absurd rfl hne
      · exact hconn_pq
      · exact hconn_pq.symm
      · exact absurd rfl hne
  let u_edge : ℕ → List α := fun k =>
    if h : 1 ≤ k ∧ k ≤ m₀ - r then (hex_front_edge k h.1 h.2).choose else []
  let S : PartitionChainSetup A :=
    { r := r
      m₀ := m₀
      hr := hr
      hm₀ := hm₀
      hSC := hSC
      P := P
      hpart := fun l _ _ => compPartition_isPartition (E l)
      hsplit := fun l hl1 hl2 => by
        obtain ⟨X, hX, B₁, hB₁, B₂, hB₂, hne, hXeq, hkeep, hback, _⟩ := hsplit_all l hl1 hl2
        exact ⟨X, hX, B₁, hB₁, B₂, hB₂, hne, hXeq, hkeep, hback⟩
      hmap := fun l hl1 hl2 σ B hB => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hB
        refine ⟨compOf (E l) (A.step q σ), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        have hreach : symmReach (E (l - 1)) q p := (mem_compOf_iff _ q p).mp hp
        have hmem_cut : basisVec q - basisVec p ∈ lengthSpan A (l - 1) := by
          rw [← cutSpan_frontEdge_eq_lengthSpan A a x₀ y₀ r (by omega) hcut hLr (l - 1) (by omega)]
          exact basisVec_sub_mem_cutSpan_of_reach _ hreach
        have hmem_step : basisVec (A.step q σ) - basisVec (A.step p σ) ∈ lengthSpan A l := by
          have hR : basisVec (A.step q σ) - basisVec (A.step p σ) =
              R A [σ] (basisVec q - basisVec p) := by
            rw [map_sub, R_basisVec, R_basisVec]; simp
          rw [hR]
          rw [hcut (l - 1) (by omega)] at hmem_cut
          rw [hcut l (by omega)]
          generalize basisVec q - basisVec p = v at hmem_cut ⊢
          induction hmem_cut using Submodule.span_induction with
          | mem w hw =>
            obtain ⟨u, hu, rfl⟩ := hw
            rw [map_sub, R_basisVec, R_basisVec]
            exact Submodule.subset_span ⟨u ++ [σ], by simp; omega, by simp [Aut.eval_append]⟩
          | zero => simp
          | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
          | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
        rw [← cutSpan_frontEdge_eq_lengthSpan A a x₀ y₀ r (by omega) hcut hLr l (by omega)] at hmem_step
        exact (mem_compOf_iff _ _ _).mpr ((symmReach_iff_basisVec_sub_mem_cutSpan _ _ _).mpr hmem_step)
      hbal := hbal
      hPr_move := hPr_move
      H := fun U V => U ≠ V ∧ ∃ u : List α, u.length ≤ m₀ ∧ A.eval x' u ∈ U ∧ A.eval y' u ∈ V
      H_short := fun U V => U ≠ V ∧ ∃ u : List α, u.length ≤ m₀ - 1 ∧ A.eval x' u ∈ U ∧ A.eval y' u ∈ V
      hshort_prop := fun U V _ _ hUV => by
        obtain ⟨_, u, hu, hxU, hyV⟩ := hUV
        refine ⟨A.eval x' u, hxU, A.eval y' u, hyV, ?_⟩
        intro U' V' σ _ _ hx' hy' hne
        refine ⟨hne, u ++ [σ], by simp; omega, ?_, ?_⟩
        · simpa [Aut.eval_append, Aut.eval_singleton] using hx'
        · simpa [Aut.eval_append, Aut.eval_singleton] using hy'
      hshort_two_leaves := hshort_two_leaves
      edge := fun k => (A.eval x' (u_edge k), A.eval y' (u_edge k))
      hedge_connects := fun k hk1 hk2 X hX B₁ hB₁ B₂ hB₂ hne hXeq => by
        have hk : 1 ≤ k ∧ k ≤ m₀ - r := ⟨hk1, hk2⟩
        simp only [u_edge, dif_pos hk]
        exact (hex_front_edge k hk1 hk2).choose_spec.2 X hX B₁ hB₁ B₂ hB₂ hne hXeq
      hprop := fun k hk1 hk2 w hw U _ V _ huU hvV hne => by
        have hk : 1 ≤ k ∧ k ≤ m₀ - r := ⟨hk1, hk2⟩
        have hu_len : (u_edge k).length ≤ (m₀ - k + 1) - r := by
          simp only [u_edge, dif_pos hk]
          exact (hex_front_edge k hk1 hk2).choose_spec.1
        refine ⟨hne, u_edge k ++ w, by simp; omega, ?_, ?_⟩
        · simpa [Aut.eval_append] using huU
        · simpa [Aut.eval_append] using hvV }
  have hcard_m0 : (S.P S.m₀).card = S.r + 1 := by
    change (P m₀).card = r + 1
    rw [hcard_P m₀ (by omega) (le_refl m₀)]
    omega
  exact card_closed_nonempty_of_partition_chain_le S hcard_m0
    (fun U _ h => h.1 rfl) hconn hshort_two_src

end PartitionChainInstantiation

end Cerny.NoStarBridge
