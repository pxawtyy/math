import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Four-atom partitions

Reusable finite partitions, indicator algebra, and complement-free-family arguments
for the order-six proof at `n = 8`.
-/

namespace Cerny

/-- A partition of `Q` into four nonempty, pairwise disjoint atoms. -/
structure FourAtomPartition (Q : Type*) [Fintype Q] [DecidableEq Q] where
  atom : Fin 4 → Finset Q
  nonempty : ∀ r, (atom r).Nonempty
  disjoint : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (atom r₁) (atom r₂)
  cover : ∀ q, ∃ r, q ∈ atom r

namespace FourAtomPartition

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The union of the atoms indexed by `m`. -/
def mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) : Finset Q :=
  m.biUnion P.atom

/-- The rational indicator of a finite set. -/
def ind (S : Finset Q) : Q → ℚ := fun q => if q ∈ S then 1 else 0

@[simp] lemma ind_apply (S : Finset Q) (q : Q) : ind S q = if q ∈ S then 1 else 0 := rfl

/-- Boolean mask selecting a subfamily of the four atoms. -/
def boolMask (b0 b1 b2 b3 : Bool) : Finset (Fin 4) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
  (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)

lemma mkS_boolMask (P : FourAtomPartition Q) (b0 b1 b2 b3 : Bool) :
    P.mkS (boolMask b0 b1 b2 b3) =
      (if b0 then P.atom 0 else ∅) ∪ (if b1 then P.atom 1 else ∅) ∪
      (if b2 then P.atom 2 else ∅) ∪ (if b3 then P.atom 3 else ∅) := by
  ext q
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [mkS, boolMask, Finset.mem_biUnion]

/-- Build a partition from an indexed family satisfying the four partition laws. -/
def ofAtoms (atom : Fin 4 → Finset Q)
    (nonempty : ∀ r, (atom r).Nonempty)
    (disjoint : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (atom r₁) (atom r₂))
    (cover : ∀ q, ∃ r, q ∈ atom r) : FourAtomPartition Q :=
  ⟨atom, nonempty, disjoint, cover⟩

/-- Build a four-atom partition from four nonempty pairwise disjoint sets whose union is `Q`. -/
def ofUnion (a0 a1 a2 a3 : Finset Q)
    (h0 : a0.Nonempty) (h1 : a1.Nonempty) (h2 : a2.Nonempty) (h3 : a3.Nonempty)
    (h01 : Disjoint a0 a1) (h02 : Disjoint a0 a2) (h03 : Disjoint a0 a3)
    (h12 : Disjoint a1 a2) (h13 : Disjoint a1 a3) (h23 : Disjoint a2 a3)
    (hcov : a0 ∪ a1 ∪ a2 ∪ a3 = Finset.univ) : FourAtomPartition Q := by
  let atom : Fin 4 → Finset Q := fun r =>
    Fin.cases a0 (fun r => Fin.cases a1 (fun r => Fin.cases a2 (fun _ => a3) r) r) r
  refine ofAtoms atom ?_ ?_ ?_
  · intro r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro r₁ r₂ hne
    fin_cases r₁ <;> fin_cases r₂
    · exact (hne rfl).elim
    · exact h01
    · exact h02
    · exact h03
    · exact h01.symm
    · exact (hne rfl).elim
    · exact h12
    · exact h13
    · exact h02.symm
    · exact h12.symm
    · exact (hne rfl).elim
    · exact h23
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact (hne rfl).elim
  · intro q
    have hq : q ∈ a0 ∪ a1 ∪ a2 ∪ a3 := hcov ▸ Finset.mem_univ q
    simp only [Finset.mem_union] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact ⟨0, hq⟩
    · exact ⟨1, hq⟩
    · exact ⟨2, hq⟩
    · exact ⟨3, hq⟩

@[simp] lemma mem_mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) (q : Q) :
    q ∈ P.mkS m ↔ ∃ r ∈ m, q ∈ P.atom r := by
  exact Finset.mem_biUnion

@[simp] lemma mkS_empty (P : FourAtomPartition Q) : P.mkS ∅ = ∅ := by
  exact Finset.biUnion_empty

lemma mkS_univ (P : FourAtomPartition Q) : P.mkS Finset.univ = Finset.univ := by
  ext q
  simp only [mem_mkS, Finset.mem_univ, true_and, iff_true]
  exact P.cover q

lemma card_mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) :
    (P.mkS m).card = ∑ r ∈ m, (P.atom r).card := by
  classical
  rw [mkS, Finset.card_biUnion]
  intro r₁ _ r₂ _ hne
  exact P.disjoint r₁ r₂ hne

lemma sum_mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) (f : Q → ℚ) :
    ∑ q ∈ P.mkS m, f q = ∑ r ∈ m, ∑ q ∈ P.atom r, f q := by
  classical
  rw [mkS, Finset.sum_biUnion]
  intro r₁ _ r₂ _ hne
  exact P.disjoint r₁ r₂ hne

lemma mem_atom_unique (P : FourAtomPartition Q) {q : Q} {r₁ r₂ : Fin 4}
    (h₁ : q ∈ P.atom r₁) (h₂ : q ∈ P.atom r₂) : r₁ = r₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint r₁ r₂ hne) h₁ h₂

lemma compl_mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) :
    Finset.univ \ P.mkS m = P.mkS mᶜ := by
  ext q
  constructor
  · intro hq
    obtain ⟨r, hr⟩ := P.cover q
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_compl.mpr ?_, hr⟩
    intro hrm
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_biUnion.mpr ⟨r, hrm, hr⟩)
  · intro hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩
    intro hm
    obtain ⟨r₁, hr₁, hq₁⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨r₂, hr₂, hq₂⟩ := Finset.mem_biUnion.mp hq
    have hrr : r₁ = r₂ := mem_atom_unique P hq₁ hq₂
    subst hrr
    exact (Finset.mem_compl.mp hr₂) hr₁

lemma mkS_injective (P : FourAtomPartition Q) : Function.Injective P.mkS := by
  intro m₁ m₂ hEq
  ext r
  constructor
  · intro hr₁
    obtain ⟨q, hq⟩ := P.nonempty r
    have hq' : q ∈ P.mkS m₂ := hEq ▸ Finset.mem_biUnion.mpr ⟨r, hr₁, hq⟩
    obtain ⟨r₂, hr₂, hq₂⟩ := Finset.mem_biUnion.mp hq'
    have hrr : r₂ = r := mem_atom_unique P hq₂ hq
    simpa [hrr] using hr₂
  · intro hr₂
    obtain ⟨q, hq⟩ := P.nonempty r
    have hq' : q ∈ P.mkS m₁ := hEq.symm ▸ Finset.mem_biUnion.mpr ⟨r, hr₂, hq⟩
    obtain ⟨r₁, hr₁, hq₁⟩ := Finset.mem_biUnion.mp hq'
    have hrr : r₁ = r := mem_atom_unique P hq₁ hq
    simpa [hrr] using hr₁

lemma mkS_nonempty_iff (P : FourAtomPartition Q) (m : Finset (Fin 4)) :
    (P.mkS m).Nonempty ↔ m.Nonempty := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h
    obtain ⟨r, hr, _⟩ := Finset.mem_biUnion.mp hq
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨q, hq⟩ := P.nonempty r
    exact ⟨q, Finset.mem_biUnion.mpr ⟨r, hr, hq⟩⟩

lemma mkS_eq_univ_iff (P : FourAtomPartition Q) (m : Finset (Fin 4)) :
    P.mkS m = Finset.univ ↔ m = Finset.univ := by
  constructor
  · intro hEq
    by_contra hne
    have hcne : mᶜ ≠ ∅ := by
      intro hc
      apply hne
      simpa using congrArg (fun Z => Zᶜ) hc
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hcne
    obtain ⟨q, hq⟩ := P.nonempty r
    have hqU : q ∈ P.mkS m := hEq ▸ Finset.mem_univ q
    obtain ⟨s, hs, hqs⟩ := Finset.mem_biUnion.mp hqU
    have hsr : s = r := mem_atom_unique P hqs hq
    subst hsr
    exact (Finset.mem_compl.mp hr) hs
  · intro hEq
    rw [hEq, mkS_univ P]

lemma exists_mask_of_bool_atom (P : FourAtomPartition Q) {S : Finset Q}
    (h : ∃ b0 b1 b2 b3 : Bool,
      S = (if b0 then P.atom 0 else ∅) ∪ (if b1 then P.atom 1 else ∅) ∪
        (if b2 then P.atom 2 else ∅) ∪ (if b3 then P.atom 3 else ∅)) :
    ∃ m : Finset (Fin 4), S = P.mkS m := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := h
  exact ⟨boolMask b0 b1 b2 b3, (P.mkS_boolMask b0 b1 b2 b3).symm⟩

lemma ind_mkS (P : FourAtomPartition Q) (m : Finset (Fin 4)) :
    ind (P.mkS m) = ∑ r ∈ m, ind (P.atom r) := by
  classical
  ext q
  simp only [Finset.sum_apply, ind_apply, mem_mkS]
  change (if ∃ r ∈ m, q ∈ P.atom r then 1 else 0) =
    ∑ r ∈ m, (if q ∈ P.atom r then 1 else 0)
  by_cases h : ∃ r ∈ m, q ∈ P.atom r
  · obtain ⟨r, hr, hqr⟩ := h
    have hfilter : m.filter (fun r => q ∈ P.atom r) = {r} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hqs⟩
        have hsr : s = r := mem_atom_unique P hqs hqr
        exact hsr
      · intro hsr
        subst s
        exact ⟨hr, hqr⟩
    rw [Finset.sum_boole, hfilter]
    rw [if_pos ⟨r, hr, hqr⟩]
    simp
  · have hfilter : m.filter (fun r => q ∈ P.atom r) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hs hqs
      exact h ⟨s, hs, hqs⟩
    rw [Finset.sum_boole, hfilter]
    simp [h]

lemma ind_linearIndependent (P : FourAtomPartition Q) :
    LinearIndependent ℚ (fun r : Fin 4 => ind (P.atom r)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  obtain ⟨q, hq⟩ := P.nonempty r
  have e := congrFun hc q
  rw [Finset.sum_apply] at e
  rw [Finset.sum_eq_single r] at e
  · simpa [ind_apply, hq] using e
  · intro s _ hs
    have hnq : q ∉ P.atom s := fun hqs =>
      Finset.disjoint_left.mp (P.disjoint s r hs) hqs hq
    simp [ind_apply, hnq]
  · intro h
    exact absurd (Finset.mem_univ r) h

lemma ind_span_eq (P : FourAtomPartition Q) (W : Submodule ℚ (Q → ℚ))
    (hdim : Module.finrank ℚ W ≤ 4)
    (hmem : ∀ r, ind (P.atom r) ∈ W) :
    Submodule.span ℚ (Set.range (fun r => ind (P.atom r))) = W := by
  have hle : Submodule.span ℚ (Set.range (fun r => ind (P.atom r))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hmem r
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := finrank_span_eq_card P.ind_linearIndependent
  rw [Fintype.card_fin] at h1
  have h2 := Submodule.finrank_mono hle
  omega

lemma ind_mem_span_iff (P : FourAtomPartition Q) (S : Finset Q) :
    ind S ∈ Submodule.span ℚ (Set.range (fun r => ind (P.atom r))) ↔
      ∃ m : Finset (Fin 4), S = P.mkS m := by
  classical
  constructor
  · intro hS
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hS
    let m := Finset.univ.filter (fun r => c r = 1)
    refine ⟨m, ?_⟩
    ext q
    obtain ⟨r, hr⟩ := P.cover q
    have e := congrFun hc q
    rw [Finset.sum_apply] at e
    have hterm : ∀ s : Fin 4, ind (P.atom s) q = if s = r then 1 else 0 := by
      intro s
      by_cases hs : s = r
      · subst hs; simp [ind_apply, hr]
      · have hnq : q ∉ P.atom s := fun hqs =>
          Finset.disjoint_left.mp (P.disjoint s r hs) hqs hr
        simp [ind_apply, hnq, hs]
    rw [Finset.sum_eq_single r] at e
    · have hcr : c r = ind S q := by
        simpa [hterm, Pi.smul_apply, smul_eq_mul, ind_apply, hr] using e
      constructor
      · intro hqS
        have hc1 : c r = 1 := by simpa [ind_apply, hqS] using hcr
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hc1⟩, hr⟩
      · intro hm
        obtain ⟨s, hs, hqs⟩ := Finset.mem_biUnion.mp hm
        have hsr : s = r := mem_atom_unique P hqs hr
        have hc1 : c s = 1 := (Finset.mem_filter.mp hs).2
        have hc1r : c r = 1 := by simpa [hsr] using hc1
        have : ind S q = 1 := by rw [← hcr, hc1r]
        simpa [ind_apply] using this
    · intro s _ hs
      simp only [Pi.smul_apply, hterm s, if_neg hs, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ r) h
  · rintro ⟨m, rfl⟩
    rw [ind_mkS]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.subset_span (Set.mem_range_self r)

lemma proper_masks_card :
    ((Finset.univ : Finset (Finset (Fin 4))).filter
      (fun m => m.Nonempty ∧ m ≠ Finset.univ)).card = 14 := by
  decide

/-- Seven complement-free members of the four-atom algebra select one member of every
complementary pair of proper nonempty unions. -/
lemma bad0_mem_or_compl_mem (P : FourAtomPartition Q) (F : Finset (Finset Q))
    (hF7 : F.card = 7)
    (hnc : ∀ S ∈ F, Finset.univ \ S ∉ F)
    (hF_atom : ∀ S ∈ F, ∃ m : Finset (Fin 4), m.Nonempty ∧ m ≠ Finset.univ ∧ S = P.mkS m)
    {m : Finset (Fin 4)} (hm : m.Nonempty) (hmuniv : m ≠ Finset.univ) :
    P.mkS m ∈ F ∨ P.mkS mᶜ ∈ F := by
  classical
  let Fc := F.image (fun S => Finset.univ \ S)
  let M := Finset.univ.filter (fun m : Finset (Fin 4) => m.Nonempty ∧ m ≠ Finset.univ)
  have hFc_card : Fc.card = 7 := by
    dsimp only [Fc]
    rw [Finset.card_image_of_injective]
    · exact hF7
    · intro S₁ S₂ hEq
      have := congrArg (fun Z => Finset.univ \ Z) hEq
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  have hdisj : Disjoint F Fc := by
    rw [Finset.disjoint_left]
    intro S hSF hSFc
    rcases Finset.mem_image.mp hSFc with ⟨S', hS', rfl⟩
    exact hnc S' hS' hSF
  have hcard14 : (F ∪ Fc).card = 14 := by
    rw [Finset.card_union_of_disjoint hdisj, hF7, hFc_card]
  have hsub : F ∪ Fc ⊆ M.image P.mkS := by
    intro S hS
    rcases Finset.mem_union.mp hS with hSF | hSFc
    · rcases hF_atom S hSF with ⟨n, hn, hnu, rfl⟩
      exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn, hnu⟩, rfl⟩
    · rcases Finset.mem_image.mp hSFc with ⟨S', hS', rfl⟩
      rcases hF_atom S' hS' with ⟨n, hn, hnu, rfl⟩
      refine Finset.mem_image.mpr ⟨nᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ nᶜ, ?_, ?_⟩, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro hEq
        have hnuniv : n = Finset.univ := by simpa using congrArg (fun Z => Zᶜ) hEq
        exact hnu hnuniv
      · intro hEq
        have hnempty : n = ∅ := by simpa using congrArg (fun Z => Zᶜ) hEq
        simpa [hnempty] using hn
      · rw [P.compl_mkS]
  have hMcard : M.card = 14 := by
    exact proper_masks_card
  have himgcard : (M.image P.mkS).card = 14 := by
    rw [Finset.card_image_of_injective _ P.mkS_injective, hMcard]
  have heq : F ∪ Fc = M.image P.mkS :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard14, himgcard])
  have hmM : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hmuniv⟩
  have himg : P.mkS m ∈ M.image P.mkS := Finset.mem_image_of_mem P.mkS hmM
  rw [← heq] at himg
  rcases Finset.mem_union.mp himg with hF | hFc
  · exact Or.inl hF
  · right
    rcases Finset.mem_image.mp hFc with ⟨S', hS', hEq⟩
    have hS'_eq : S' = P.mkS mᶜ := by
      have h := congrArg (fun Z => Finset.univ \ Z) hEq
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), P.compl_mkS] using h
    exact hS'_eq ▸ hS'

/-- If a proper nonempty four-atom union has strictly opposite nonzero sums for two
functions, it and its complement cannot both be excluded from a seven-member
complement-free family. -/
lemma bad0_contra_of_opposite_signs (P : FourAtomPartition Q) (F : Finset (Finset Q))
    (hF7 : F.card = 7)
    (hnc : ∀ S ∈ F, Finset.univ \ S ∉ F)
    (hF_atom : ∀ S ∈ F, ∃ m : Finset (Fin 4), m.Nonempty ∧ m ≠ Finset.univ ∧ S = P.mkS m)
    {m : Finset (Fin 4)} (hm : m.Nonempty) (hmuniv : m ≠ Finset.univ)
    (f g : Q → ℚ)
    (hf : ∀ S ∈ F, ∑ q ∈ S, f q ≤ 0)
    (hg : ∀ S ∈ F, ∑ q ∈ S, g q ≤ 0)
    (hftot : ∑ q : Q, f q = 0) (hgtot : ∑ q : Q, g q = 0)
    (hfg : (∑ q ∈ P.mkS m, f q) * (∑ q ∈ P.mkS m, g q) < 0) : False := by
  have hcomp_f : ∑ q ∈ Finset.univ \ P.mkS m, f q = -(∑ q ∈ P.mkS m, f q) := by
    have hsp : ∑ q ∈ Finset.univ \ P.mkS m, f q + ∑ q ∈ P.mkS m, f q = 0 := by
      rw [← Finset.sum_union Finset.sdiff_disjoint]
      simpa [Finset.sdiff_union_self_eq_union] using hftot
    linarith
  have hcomp_g : ∑ q ∈ Finset.univ \ P.mkS m, g q = -(∑ q ∈ P.mkS m, g q) := by
    have hsp : ∑ q ∈ Finset.univ \ P.mkS m, g q + ∑ q ∈ P.mkS m, g q = 0 := by
      rw [← Finset.sum_union Finset.sdiff_disjoint]
      simpa [Finset.sdiff_union_self_eq_union] using hgtot
    linarith
  rcases P.bad0_mem_or_compl_mem F hF7 hnc hF_atom hm hmuniv with hX | hXc
  · rcases mul_neg_iff.mp hfg with h | h
    · exact (not_lt_of_ge (hf _ hX)) h.1
    · exact (not_lt_of_ge (hg _ hX)) h.2
  · rw [← P.compl_mkS] at hXc
    rcases mul_neg_iff.mp hfg with h | h
    · have hgpos : 0 < ∑ q ∈ Finset.univ \ P.mkS m, g q := by
        rw [hcomp_g]
        linarith [h.2]
      exact (not_lt_of_ge (hg _ hXc)) hgpos
    · have hfpos : 0 < ∑ q ∈ Finset.univ \ P.mkS m, f q := by
        rw [hcomp_f]
        linarith [h.1]
      exact (not_lt_of_ge (hf _ hXc)) hfpos

namespace PureSign

/-- Masks for the pure-sign argument: the first atom and a subset of three cyclic atoms. -/
abbrev Mask := Bool × Finset (Fin 3)

abbrev maskWeight (p : Mask) : ℕ := p.2.card + if p.1 then 1 else 0

def CyclicGood (z : ℚ) (x : Fin 3 → ℚ) (p : Mask) : Prop :=
  ∀ k : Fin 3, (if p.1 then z else 0) + ∑ i ∈ p.2, x (i + k) ≤ 0

noncomputable def goodMasks (z : ℚ) (x : Fin 3 → ℚ) : Finset Mask := by
  classical
  exact Finset.univ.filter (fun p =>
    1 ≤ maskWeight p ∧ maskWeight p ≤ 3 ∧ CyclicGood z x p)

lemma cyclicGood_singleton {z : ℚ} {x : Fin 3 → ℚ} {b : Bool} {i : Fin 3}
    (hgood : CyclicGood z x (b, {i})) :
    ∀ j, (if b then z else 0) + x j ≤ 0 := by
  intro j
  let k : Fin 3 := j - i
  have hik : i + k = j := by simp [k]
  simpa [CyclicGood, hik] using hgood k

lemma cyclicGood_card_two {z : ℚ} {x : Fin 3 → ℚ} {b : Bool}
    {S : Finset (Fin 3)} (hS : S.card = 2) (hgood : CyclicGood z x (b, S)) :
    ∀ i, (if b then z else 0) + (∑ j, x j) - x i ≤ 0 := by
  have hc : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hEq : S = Finset.univ \ {j} := by
    rw [← hj]
    exact (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)).symm
  intro i
  let k : Fin 3 := i - j
  have hjk : j + k = i := by simp [k]
  have hrot : (∑ r : Fin 3, x (r + k)) = ∑ r : Fin 3, x r := by
    exact Fintype.sum_equiv (Equiv.addRight k) (fun r => x (r + k)) x (fun _ => rfl)
  have hsumS : (∑ r ∈ S, x (r + k)) = (∑ r : Fin 3, x r) - x i := by
    rw [hEq, Finset.sdiff_singleton_eq_erase]
    have herase := Finset.univ.sum_erase_add (fun r => x (r + k))
      (Finset.mem_univ j)
    rw [hrot, hjk] at herase
    linarith
  have hi := hgood k
  rw [hsumS] at hi
  linarith

lemma cyclicGood_false_singleton {z : ℚ} {x : Fin 3 → ℚ} {i : Fin 3}
    (hgood : CyclicGood z x (false, {i})) : ∀ j, x j ≤ 0 := by
  simpa using cyclicGood_singleton hgood

lemma cyclicGood_true_singleton {z : ℚ} {x : Fin 3 → ℚ} {i : Fin 3}
    (hgood : CyclicGood z x (true, {i})) : ∀ j, z + x j ≤ 0 := by
  simpa using cyclicGood_singleton hgood

lemma cyclicGood_false_card_two {z : ℚ} {x : Fin 3 → ℚ}
    {S : Finset (Fin 3)} (hS : S.card = 2) (hgood : CyclicGood z x (false, S)) :
    ∀ i, (∑ j, x j) - x i ≤ 0 := by
  simpa using cyclicGood_card_two hS hgood

lemma cyclicGood_true_card_two {z : ℚ} {x : Fin 3 → ℚ}
    (htot : z + ∑ i, x i = 0) {S : Finset (Fin 3)} (hS : S.card = 2)
    (hgood : CyclicGood z x (true, S)) : ∀ i, 0 ≤ x i := by
  intro i
  have hi := cyclicGood_card_two hS hgood i
  simp at hi
  linarith

/-- Among the fourteen nonempty proper masks, at most four satisfy all three
cyclic inequalities unless the four atom sums have pure sign. -/
lemma pure_sign_of_cyclic_three_atoms
    (z : ℚ) (x : Fin 3 → ℚ)
    (htot : z + ∑ i, x i = 0)
    (hne : z ≠ 0 ∨ ∃ i, x i ≠ 0) :
    (0 < z ∧ ∀ i, x i ≤ 0) ∨ (z < 0 ∧ ∀ i, 0 ≤ x i) ∨ (goodMasks z x).card ≤ 4 := by
  classical
  by_cases hpure : (0 < z ∧ ∀ i, x i ≤ 0) ∨ (z < 0 ∧ ∀ i, 0 ≤ x i)
  · rcases hpure with hpure | hpure
    · exact Or.inl hpure
    · exact Or.inr (Or.inl hpure)
  · right
    right

    have hfalse_pair_mem {S : Finset (Fin 3)} (hS : S.card = 2) :
        (false, S) ∈ Finset.univ.image (fun i : Fin 3 => (false, Finset.univ \ {i})) := by
      have hc : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hS]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      have hEq : S = Finset.univ \ {i} := by
        rw [← hi]
        exact (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)).symm
      rw [hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

    have htrue_singleton_mem {i : Fin 3} :
        (true, ({i} : Finset (Fin 3))) ∈
          Finset.univ.image (fun j : Fin 3 => (true, ({j} : Finset (Fin 3)))) := by
      exact Finset.mem_image_of_mem
        (fun j : Fin 3 => (true, ({j} : Finset (Fin 3)))) (Finset.mem_univ i)

    by_cases hzp : 0 < z
    · have hxpos : ∃ i, 0 < x i := by
        by_contra h
        push Not at h
        exact hpure (Or.inl ⟨hzp, h⟩)
      let U : Mask := (false, Finset.univ)
      let Candidates : Finset Mask :=
        Finset.univ.image (fun i : Fin 3 => (false, Finset.univ \ {i})) ∪ {U}
      have hsub : goodMasks z x ⊆ Candidates := by
        intro p hp
        have hm := (Finset.mem_filter.mp hp).2
        have hw : 1 ≤ maskWeight p ∧ maskWeight p ≤ 3 := ⟨hm.1, hm.2.1⟩
        have hg := hm.2.2
        rcases p with ⟨b, S⟩
        cases b with
        | false =>
            have hcard : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
              dsimp [maskWeight] at hw
              omega
            rcases hcard with hcard | hcard | hcard
            · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
              have hxle := cyclicGood_false_singleton hg
              obtain ⟨j, hj⟩ := hxpos
              exact (not_le_of_gt hj (hxle j)).elim
            · exact Finset.mem_union_left _ (hfalse_pair_mem hcard)
            · have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
              rw [hEq]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self U)
        | true =>
            have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
              dsimp [maskWeight] at hw
              omega
            rcases hcard with hcard | hcard | hcard
            · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
              subst S
              have hzle : z ≤ 0 := by simpa [CyclicGood] using hg 0
              exact (not_le_of_gt hzp hzle).elim
            · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
              have hle := cyclicGood_true_singleton hg
              have hsum : (∑ i, (z + x i)) ≤ 0 :=
                Finset.sum_nonpos (fun i _ => hle i)
              have hsum_eq : (∑ i, (z + x i)) = 3 * z + ∑ i, x i := by
                rw [Finset.sum_add_distrib]
                simp
              linarith
            · have hxge := cyclicGood_true_card_two htot hcard hg
              have hsum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hxge i)
              linarith
      have hcard : Candidates.card ≤ 4 := by
        dsimp [Candidates, U]
        decide
      exact le_trans (Finset.card_le_card hsub) hcard

    · by_cases hzn : z < 0
      · have hxneg : ∃ i, x i < 0 := by
          by_contra h
          push Not at h
          exact hpure (Or.inr ⟨hzn, h⟩)
        let Z : Mask := (true, ∅)
        let Candidates : Finset Mask :=
          {Z} ∪ Finset.univ.image (fun i : Fin 3 => (true, {i}))
        have hsub : goodMasks z x ⊆ Candidates := by
          intro p hp
          have hm := (Finset.mem_filter.mp hp).2
          have hw : 1 ≤ maskWeight p ∧ maskWeight p ≤ 3 := ⟨hm.1, hm.2.1⟩
          have hg := hm.2.2
          rcases p with ⟨b, S⟩
          cases b with
          | false =>
              have hcard : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
                dsimp [maskWeight] at hw
                omega
              rcases hcard with hcard | hcard | hcard
              · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
                have hxle := cyclicGood_false_singleton hg
                have hsum_nonpos : (∑ i, x i) ≤ 0 :=
                  Finset.sum_nonpos (fun i _ => hxle i)
                linarith
              · have hle := cyclicGood_false_card_two hcard hg
                have hsumx_pos : 0 < ∑ i, x i := by linarith
                have hthree : 3 * (∑ i, x i) ≤ ∑ i, x i := by
                  calc 3 * (∑ i, x i) = ∑ _i : Fin 3, (∑ j, x j) := by simp
                    _ ≤ ∑ i : Fin 3, x i :=
                      Finset.sum_le_sum (fun i _ => by linarith [hle i])
                linarith
              · have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
                subst S
                have hsumle : (∑ i, x i) ≤ 0 := by simpa [CyclicGood] using hg 0
                linarith
          | true =>
              have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
                dsimp [maskWeight] at hw
                omega
              rcases hcard with hcard | hcard | hcard
              · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
                subst S
                exact Finset.mem_union_left _ (Finset.mem_singleton_self Z)
              · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
                exact Finset.mem_union_right _ (htrue_singleton_mem (i := i))
              · have hxge := cyclicGood_true_card_two htot hcard hg
                obtain ⟨j, hj⟩ := hxneg
                exact (not_le_of_gt hj (hxge j)).elim
        have hcard : Candidates.card ≤ 4 := by
          dsimp [Candidates, Z]
          decide
        exact le_trans (Finset.card_le_card hsub) hcard

      · have hz0 : z = 0 := by linarith
        have hxne : ∃ i, x i ≠ 0 := by
          rcases hne with h | h
          · exact (h hz0).elim
          · exact h
        have hsumx0 : ∑ i, x i = 0 := by linarith
        have hnot_nonpos : ¬ ∀ i, x i ≤ 0 := by
          intro hx
          have hx0 : ∀ i, x i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hx i)).mp hsumx0 i
              (Finset.mem_univ i)
          obtain ⟨i, hi⟩ := hxne
          exact hi (hx0 i)
        have hnot_nonneg : ¬ ∀ i, 0 ≤ x i := by
          intro hx
          have hx0 : ∀ i, x i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hsumx0 i
              (Finset.mem_univ i)
          obtain ⟨i, hi⟩ := hxne
          exact hi (hx0 i)
        let Z : Mask := (true, ∅)
        let U : Mask := (false, Finset.univ)
        let Candidates : Finset Mask := {Z, U}
        have hsub : goodMasks z x ⊆ Candidates := by
          intro p hp
          have hm := (Finset.mem_filter.mp hp).2
          have hw : 1 ≤ maskWeight p ∧ maskWeight p ≤ 3 := ⟨hm.1, hm.2.1⟩
          have hg := hm.2.2
          rcases p with ⟨b, S⟩
          cases b with
          | false =>
              have hcard : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
                dsimp [maskWeight] at hw
                omega
              rcases hcard with hcard | hcard | hcard
              · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
                exact (hnot_nonpos (cyclicGood_false_singleton hg)).elim
              · have hle := cyclicGood_false_card_two hcard hg
                have hxge : ∀ i, 0 ≤ x i := by
                  intro i
                  have hi := hle i
                  rw [hsumx0] at hi
                  linarith
                exact (hnot_nonneg hxge).elim
              · have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
                rw [hEq]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self U)
          | true =>
              have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
                dsimp [maskWeight] at hw
                omega
              rcases hcard with hcard | hcard | hcard
              · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
                subst S
                exact Finset.mem_insert_self Z {U}
              · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
                have hle := cyclicGood_true_singleton hg
                have hxle : ∀ i, x i ≤ 0 := by
                  intro i
                  have hi := hle i
                  rw [hz0] at hi
                  simpa using hi
                exact (hnot_nonpos hxle).elim
              · have hxge := cyclicGood_true_card_two htot hcard hg
                exact (hnot_nonneg hxge).elim
        have hcard : Candidates.card ≤ 4 := by
          dsimp [Candidates, Z, U]
          decide
        exact le_trans (Finset.card_le_card hsub) hcard

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The three cyclic atoms selected by three Boolean choices. -/
def cycMask (b1 b2 b3 : Bool) : Finset (Fin 3) :=
  (if b1 then {0} else ∅) ∪ (if b2 then {1} else ∅) ∪ (if b3 then {2} else ∅)

/-- Encode a Boolean choice of the first atom and three cyclic atoms as a mask. -/
def toMask (b0 b1 b2 b3 : Bool) : Mask := (b0, cycMask b1 b2 b3)

/-- Lift a pure-sign mask to a four-atom mask. -/
def fullMask (p : Mask) : Finset (Fin 4) :=
  (if p.1 then {0} else ∅) ∪ p.2.image (fun i : Fin 3 => i.succ)

/-- The union selected by a pure-sign mask. -/
def mkMask (P : FourAtomPartition Q) (p : Mask) : Finset Q :=
  P.mkS (fullMask p)

/-- The union selected by four Boolean atom choices. -/
def boolUnion (P : FourAtomPartition Q) (b0 b1 b2 b3 : Bool) : Finset Q :=
  (if b0 then P.atom 0 else ∅) ∪ (if b1 then P.atom 1 else ∅) ∪
    (if b2 then P.atom 2 else ∅) ∪ (if b3 then P.atom 3 else ∅)

/-- The reversed cyclic order matching the shifts `w`, `w ++ [a]`, `w ++ [a,a]`. -/
def cyclicX (x0 x1 x2 : ℚ) : Fin 3 → ℚ :=
  fun i => if i = 0 then x2 else if i = 1 then x0 else x1

lemma mkMask_toMask (P : FourAtomPartition Q) (b0 b1 b2 b3 : Bool) :
    mkMask P (toMask b0 b1 b2 b3) = boolUnion P b0 b1 b2 b3 := by
  have hfull : fullMask (toMask b0 b1 b2 b3) = boolMask b0 b1 b2 b3 := by
    ext r
    fin_cases r <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [fullMask, toMask, cycMask, boolMask]
  dsimp only [mkMask, boolUnion]
  rw [hfull, P.mkS_boolMask]

lemma fullMask_injective : Function.Injective fullMask := by
  rintro ⟨b, S⟩ ⟨c, T⟩ hEq
  have hb : b = c := by
    have h0 := Finset.ext_iff.mp hEq (0 : Fin 4)
    cases b <;> cases c
    · rfl
    · simp [fullMask] at h0
    · simp [fullMask] at h0
    · rfl
  subst c
  have hST : S = T := by
    have hEq' := congrArg (fun m : Finset (Fin 4) => m.erase 0) hEq
    cases b <;> simp [fullMask, Fin.succ_ne_zero] at hEq' ⊢
    · exact (Finset.image_inj (Fin.succ_injective 3)).mp hEq'
    · exact (Finset.image_inj (Fin.succ_injective 3)).mp hEq'
  subst T
  rfl

lemma mkMask_injective (P : FourAtomPartition Q) : Function.Injective (mkMask P) := by
  intro p q hEq
  exact fullMask_injective (P.mkS_injective hEq)

lemma toMask_injective :
    Function.Injective (fun t : Bool × Bool × Bool × Bool =>
      toMask t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rintro ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ hEq
  have hb0 : b0 = c0 := congrArg Prod.fst hEq
  have hs : cycMask b1 b2 b3 = cycMask c1 c2 c3 := congrArg Prod.snd hEq
  have hb1 : b1 = c1 := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hb
      have hm : (0 : Fin 3) ∈ cycMask b1 b2 b3 := by simp [cycMask, hb]
      have hm' : (0 : Fin 3) ∈ cycMask c1 c2 c3 := by rwa [hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
    · intro hc
      have hm : (0 : Fin 3) ∈ cycMask c1 c2 c3 := by simp [cycMask, hc]
      have hm' : (0 : Fin 3) ∈ cycMask b1 b2 b3 := by rwa [← hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
  have hb2 : b2 = c2 := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hb
      have hm : (1 : Fin 3) ∈ cycMask b1 b2 b3 := by simp [cycMask, hb]
      have hm' : (1 : Fin 3) ∈ cycMask c1 c2 c3 := by rwa [hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
    · intro hc
      have hm : (1 : Fin 3) ∈ cycMask c1 c2 c3 := by simp [cycMask, hc]
      have hm' : (1 : Fin 3) ∈ cycMask b1 b2 b3 := by rwa [← hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
  have hb3 : b3 = c3 := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hb
      have hm : (2 : Fin 3) ∈ cycMask b1 b2 b3 := by simp [cycMask, hb]
      have hm' : (2 : Fin 3) ∈ cycMask c1 c2 c3 := by rwa [hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
    · intro hc
      have hm : (2 : Fin 3) ∈ cycMask c1 c2 c3 := by simp [cycMask, hc]
      have hm' : (2 : Fin 3) ∈ cycMask b1 b2 b3 := by rwa [← hs] at hm
      simp only [cycMask, Finset.mem_union] at hm'
      split_ifs at hm' <;> simp [Finset.mem_singleton] at hm' ⊢ <;> assumption
  subst c0
  subst c1
  subst c2
  subst c3
  rfl

lemma card_mkMask (P : FourAtomPartition Q) (hPc : ∀ r, (P.atom r).card = 2)
    (p : Mask) : (mkMask P p).card = 2 * maskWeight p := by
  dsimp only [mkMask]
  rw [P.card_mkS]
  simp_rw [hPc]
  rcases p with ⟨b, S⟩
  dsimp only [fullMask]
  have hd : Disjoint ((if b then {0} else ∅) : Finset (Fin 4))
      (S.image (fun i : Fin 3 => i.succ)) := by
    rw [Finset.disjoint_left]
    intro r hr hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    cases b <;> simp at hr
  rw [Finset.sum_union hd]
  cases b <;>
    simp [maskWeight, Finset.card_image_of_injective _ (Fin.succ_injective 3)] <;> ring

lemma card_boolUnion (P : FourAtomPartition Q) (hPc : ∀ r, (P.atom r).card = 2)
    (b0 b1 b2 b3 : Bool) :
    (boolUnion P b0 b1 b2 b3).card = 2 * maskWeight (toMask b0 b1 b2 b3) := by
  calc
    (boolUnion P b0 b1 b2 b3).card = (mkMask P (toMask b0 b1 b2 b3)).card :=
      congrArg Finset.card (mkMask_toMask P b0 b1 b2 b3).symm
    _ = 2 * maskWeight (toMask b0 b1 b2 b3) := card_mkMask P hPc _

lemma cyclicGood_toMask_of_shifts (z x0 x1 x2 : ℚ) (b0 b1 b2 b3 : Bool)
    (h0 : ((if b0 then z else 0) + (if b1 then x0 else 0) +
      (if b2 then x1 else 0) + (if b3 then x2 else 0)) ≤ 0)
    (h1 : ((if b0 then z else 0) + (if b1 then x2 else 0) +
      (if b2 then x0 else 0) + (if b3 then x1 else 0)) ≤ 0)
    (h2 : ((if b0 then z else 0) + (if b1 then x1 else 0) +
      (if b2 then x2 else 0) + (if b3 then x0 else 0)) ≤ 0) :
    CyclicGood z (cyclicX x0 x1 x2) (toMask b0 b1 b2 b3) := by
  intro k
  fin_cases k
  · cases b1 <;> cases b2 <;> cases b3 <;>
      simpa [CyclicGood, toMask, cycMask, cyclicX, add_assoc, add_comm, add_left_comm] using h1
  · cases b1 <;> cases b2 <;> cases b3 <;>
      simpa [CyclicGood, toMask, cycMask, cyclicX, add_assoc, add_comm, add_left_comm] using h0
  · cases b1 <;> cases b2 <;> cases b3 <;>
      simpa [CyclicGood, toMask, cycMask, cyclicX, add_assoc, add_comm, add_left_comm] using h2

lemma sum_cyclicX (z x0 x1 x2 : ℚ) (htot : z + x0 + x1 + x2 = 0) :
    z + ∑ i, cyclicX x0 x1 x2 i = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cyclicX]
  linarith

lemma cyclicX_ne {z x0 x1 x2 : ℚ}
    (hne : z ≠ 0 ∨ x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) :
    z ≠ 0 ∨ ∃ i, cyclicX x0 x1 x2 i ≠ 0 := by
  rcases hne with hz | hx0 | hx1 | hx2
  · exact Or.inl hz
  · exact Or.inr ⟨1, by simpa [cyclicX] using hx0⟩
  · exact Or.inr ⟨2, by simpa [cyclicX] using hx1⟩
  · exact Or.inr ⟨0, by simpa [cyclicX] using hx2⟩

lemma pure_sign_cyclicX_iff (z x0 x1 x2 : ℚ) :
    ((0 < z ∧ ∀ i, cyclicX x0 x1 x2 i ≤ 0) ∨
      (z < 0 ∧ ∀ i, 0 ≤ cyclicX x0 x1 x2 i)) ↔
    ((0 < z ∧ x0 ≤ 0 ∧ x1 ≤ 0 ∧ x2 ≤ 0) ∨
      (z < 0 ∧ 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2)) := by
  constructor
  · rintro (⟨hz, hx⟩ | ⟨hz, hx⟩)
    · left
      exact ⟨hz, by simpa [cyclicX] using hx 1, by simpa [cyclicX] using hx 2,
        by simpa [cyclicX] using hx 0⟩
    · right
      exact ⟨hz, by simpa [cyclicX] using hx 1, by simpa [cyclicX] using hx 2,
        by simpa [cyclicX] using hx 0⟩
  · rintro (⟨hz, hx0, hx1, hx2⟩ | ⟨hz, hx0, hx1, hx2⟩)
    · left
      refine ⟨hz, ?_⟩
      intro i
      fin_cases i
      · simpa [cyclicX] using hx2
      · simpa [cyclicX] using hx0
      · simpa [cyclicX] using hx1
    · right
      refine ⟨hz, ?_⟩
      intro i
      fin_cases i
      · simpa [cyclicX] using hx2
      · simpa [cyclicX] using hx0
      · simpa [cyclicX] using hx1

/-- A seven-member family of proper four-atom unions satisfying the three cyclic
inequalities forces the four atom sums to have pure sign. -/
lemma pure_sign_of_bad0_masks
    (P : FourAtomPartition Q)
    (Bad0 : Finset (Finset Q))
    (hBad0_7 : Bad0.card = 7)
    (hBad0_ge2 : ∀ S ∈ Bad0, 2 ≤ S.card)
    (hBad0_lt8 : ∀ S ∈ Bad0, S.card < 8)
    (hBad0_atom : ∀ S ∈ Bad0, ∃ b0 b1 b2 b3 : Bool,
      S = boolUnion P b0 b1 b2 b3)
    (z : ℚ) (x : Fin 3 → ℚ)
    (htot : z + ∑ i, x i = 0)
    (hne : z ≠ 0 ∨ ∃ i, x i ≠ 0)
    (hPc : ∀ r, (P.atom r).card = 2)
    (hmk : ∀ b0 b1 b2 b3 : Bool,
      mkMask P (toMask b0 b1 b2 b3) = boolUnion P b0 b1 b2 b3)
    (hcyclic : ∀ b0 b1 b2 b3 : Bool, boolUnion P b0 b1 b2 b3 ∈ Bad0 →
      CyclicGood z x (toMask b0 b1 b2 b3)) :
    (0 < z ∧ ∀ i, x i ≤ 0) ∨ (z < 0 ∧ ∀ i, 0 ≤ x i) := by
  classical
  rcases pure_sign_of_cyclic_three_atoms z x htot hne with hp | hp | hgood
  · exact Or.inl hp
  · exact Or.inr hp
  · exfalso
    have hsub : Bad0 ⊆ (goodMasks z x).image (mkMask P) := by
      intro S hS
      obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
      have hSU : boolUnion P b0 b1 b2 b3 ∈ Bad0 := by simpa [hEq] using hS
      have hc := card_boolUnion P hPc b0 b1 b2 b3
      rw [← hEq] at hc
      have hm : toMask b0 b1 b2 b3 ∈ goodMasks z x := by
        rw [goodMasks, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, hcyclic b0 b1 b2 b3 hSU⟩
        · have hge := hBad0_ge2 S hS
          omega
        · have hlt := hBad0_lt8 S hS
          omega
      exact Finset.mem_image.mpr ⟨toMask b0 b1 b2 b3, hm,
        (hmk b0 b1 b2 b3).trans hEq.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (mkMask_injective P), hBad0_7] at hle
    omega

end PureSign

end FourAtomPartition
end Cerny
