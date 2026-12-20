import Mathlib
import Erdos159.CrossAlgebra

open Finset SimpleGraph

namespace Erdos159

section Projective

variable {𝔽 : Type*} [Field 𝔽]

open Matrix

/-- Scaling relation on nonzero vectors: `b` is a nonzero scalar multiple of `a`. -/
def scaledRel : Setoid {x : Fin 3 → 𝔽 // x ≠ 0} where
  r a b := ∃ c : 𝔽, c ≠ 0 ∧ b.1 = c • a.1
  iseqv :=
    { refl := fun a => ⟨1, one_ne_zero, by simp⟩
      symm := by
        rintro a b ⟨c, hc, hbc⟩
        exact ⟨c⁻¹, inv_ne_zero hc, by rw [hbc, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      trans := by
        rintro a b c' ⟨d, hd, h1⟩ ⟨e, he, h2⟩
        exact ⟨e * d, mul_ne_zero he hd, by rw [h2, h1, smul_smul]⟩ }

/-- The projective plane `PG(2, 𝔽)` as nonzero vectors modulo scaling. -/
abbrev PG2 (𝔽 : Type*) [Field 𝔽] := Quotient (scaledRel (𝔽 := 𝔽))

/-- The projective point represented by a nonzero vector. -/
def PGmk {x : Fin 3 → 𝔽} (hx : x ≠ 0) : PG2 𝔽 :=
  @Quotient.mk _ (scaledRel (𝔽 := 𝔽)) ⟨x, hx⟩

/-- Two nonzero vectors represent the same projective point iff their cross product vanishes. -/
theorem PGmk_eq_iff_cross {x y : Fin 3 → 𝔽} (hx : x ≠ 0) (hy : y ≠ 0) :
    PGmk hx = PGmk hy ↔ x ⨯₃ y = 0 := by
  constructor
  · intro h
    have hrel := Quotient.eq.mp h
    obtain ⟨c, _hc, hyc⟩ := hrel
    have hyc' : y = c • x := hyc
    rw [hyc']
    simp [map_smul, cross_self]
  · intro h
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hy).mp h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact hx hc
    apply Quotient.sound
    exact ⟨c⁻¹, inv_ne_zero hc0, by
      show y = c⁻¹ • x
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- Dot product scaling: `(c • a) ⬝ᵥ (d • b) = (c * d) * (a ⬝ᵥ b)`. -/
theorem dot_smul_smul (c d : 𝔽) (a b : Fin 3 → 𝔽) :
    (c • a) ⬝ᵥ (d • b) = (c * d) * (a ⬝ᵥ b) := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cross product scaling: `(c • a) ⨯₃ (d • b) = (c * d) • (a ⨯₃ b)`. -/
theorem cross_smul_smul (c d : 𝔽) (a b : Fin 3 → 𝔽) :
    (c • a) ⨯₃ (d • b) = (c * d) • (a ⨯₃ b) := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Projective orthogonality, via chosen representatives. -/
noncomputable def orth (u w : PG2 𝔽) : Prop :=
  u.out.1 ⬝ᵥ w.out.1 = 0

/-- Orthogonality on representatives. -/
theorem orth_PGmk {x w : Fin 3 → 𝔽} (hx : x ≠ 0) (hw : w ≠ 0) :
    orth (PGmk hx) (PGmk hw) ↔ x ⬝ᵥ w = 0 := by
  obtain ⟨c, hc, hxc⟩ := Quotient.eq.mp (Quotient.out_eq' (PGmk hx))
  obtain ⟨d, hd, hyd⟩ := Quotient.eq.mp (Quotient.out_eq' (PGmk hw))
  have hxc' : x = c • (PGmk hx).out.1 := hxc
  have hyd' : w = d • (PGmk hw).out.1 := hyd
  constructor
  · intro h
    have hout : (PGmk hx).out.1 ⬝ᵥ (PGmk hw).out.1 = 0 := h
    rw [hxc', hyd', dot_smul_smul, hout, mul_zero]
  · intro h
    have hout : (PGmk hx).out.1 ⬝ᵥ (PGmk hw).out.1 = 0 := by
      have h2 : (c * d) * ((PGmk hx).out.1 ⬝ᵥ (PGmk hw).out.1) = 0 := by
        rw [← dot_smul_smul, ← hxc', ← hyd']
        exact h
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc hd)
    exact hout

open Classical in
/-- Cross product of projective points, with a fallback when parallel. -/
noncomputable def crossProj (fallback u w : PG2 𝔽) : PG2 𝔽 :=
  if h : u.out.1 ⨯₃ w.out.1 = 0 then fallback else PGmk h

/-- Reduction of `crossProj` on representatives with nonzero cross product. -/
theorem crossProj_PGmk {a b : Fin 3 → 𝔽} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a ⨯₃ b ≠ 0) (fb : PG2 𝔽) :
    crossProj fb (PGmk ha) (PGmk hb) = PGmk h := by
  obtain ⟨c, _hc, hac⟩ := Quotient.eq.mp (Quotient.out_eq' (PGmk ha))
  obtain ⟨d, _hd, hbd⟩ := Quotient.eq.mp (Quotient.out_eq' (PGmk hb))
  have hac' : a = c • (PGmk ha).out.1 := hac
  have hbd' : b = d • (PGmk hb).out.1 := hbd
  have hne : (PGmk ha).out.1 ⨯₃ (PGmk hb).out.1 ≠ 0 := by
    intro h0
    apply h
    rw [hac', hbd', cross_smul_smul, h0, smul_zero]
  unfold crossProj
  rw [dif_neg hne]
  have hsc : a ⨯₃ b = (c * d) • ((PGmk ha).out.1 ⨯₃ (PGmk hb).out.1) := by
    conv_lhs => rw [hac', hbd']
    rw [cross_smul_smul]
  apply (PGmk_eq_iff_cross hne h).mpr
  rw [hsc]
  simp [map_smul, cross_self]

/-- Fintype instance on `PG2 𝔽` for finite `𝔽`, via the quotient fintype. -/
noncomputable instance PG2.fintype [Fintype 𝔽] : Fintype (PG2 𝔽) := by
  classical
  exact Quotient.fintype (scaledRel (𝔽 := 𝔽))

open Classical in
/-- The block `B_w`: points `u ≠ v` orthogonal to `w` but not to `v`. -/
noncomputable def Bw [Fintype 𝔽] (v w : PG2 𝔽) : Finset (PG2 𝔽) :=
  Finset.univ.filter (fun u => u ≠ v ∧ orth u w ∧ ¬ orth u v)

/-- Membership in `Bw`. -/
theorem mem_Bw [Fintype 𝔽] {u v w : PG2 𝔽} :
    u ∈ Bw v w ↔ u ≠ v ∧ orth u w ∧ ¬ orth u v := by
  simp [Bw]

/-- The scaling relation is the vanishing of the cross product. -/
theorem scaledRel_iff_cross {a b : {x : Fin 3 → 𝔽 // x ≠ 0}} :
    (scaledRel (𝔽 := 𝔽)).r a b ↔ a.1 ⨯₃ b.1 = 0 := by
  rw [← PGmk_eq_iff_cross a.2 b.2]
  exact Quotient.eq.symm

/-- Decidable instance for the scaling relation, via the cross product criterion. -/
noncomputable instance instDecidableScaledRel [DecidableEq 𝔽] :
    DecidableRel (scaledRel (𝔽 := 𝔽)).r := by
  intro a b
  by_cases h : a.1 ⨯₃ b.1 = 0
  · exact isTrue (scaledRel_iff_cross.mpr h)
  · exact isFalse (fun hr => h (scaledRel_iff_cross.mp hr))

open Classical in
/-- Bipartite edges between two finsets, adjacency given by orthogonality. -/
noncomputable def bipEdges (B1 B2 : Finset (PG2 𝔽)) : Finset (PG2 𝔽 × PG2 𝔽) :=
  (B1 ×ˢ B2).filter (fun p => p.1 ≠ p.2 ∧ orth p.1 p.2)

/-- Membership in `bipEdges`. -/
theorem mem_bipEdges {B1 B2 : Finset (PG2 𝔽)} {p : PG2 𝔽 × PG2 𝔽} :
    p ∈ bipEdges B1 B2 ↔
      p.1 ∈ B1 ∧ p.2 ∈ B2 ∧ p.1 ≠ p.2 ∧ orth p.1 p.2 := by
  simp only [bipEdges, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- If the bipartite adjacency is given by an equiv, edges count `B1.card`. -/
theorem bipEdges_card_of_equiv {B1 B2 : Finset (PG2 𝔽)} (f : B1 ≃ B2)
    (hf : ∀ x : B1, ∀ y : B2, orth x.1 y.1 ↔ y = f x) (hdisj : Disjoint B1 B2) :
    (bipEdges B1 B2).card = B1.card := by
  refine (Finset.card_bij (fun x hx => (x, (f ⟨x, hx⟩).1)) ?_ ?_ ?_).symm
  · intro x hx
    simp only [bipEdges, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx, (f ⟨x, hx⟩).2⟩, ?_, (hf ⟨x, hx⟩ (f ⟨x, hx⟩)).mpr rfl⟩
    intro hne
    have h2 := (f ⟨x, hx⟩).2
    rw [← hne] at h2
    exact Finset.disjoint_left.mp hdisj hx h2
  · intro x₁ _ x₂ _ h
    exact (Prod.ext_iff.mp h).1
  · intro y hy
    simp only [bipEdges, Finset.mem_filter, Finset.mem_product] at hy
    obtain ⟨⟨hy1, hy2⟩, _hne, horth⟩ := hy
    refine ⟨y.1, hy1, ?_⟩
    show (y.1, (f ⟨y.1, hy1⟩).1) = y
    have h3 := (hf ⟨y.1, hy1⟩ ⟨y.2, hy2⟩).mp horth
    exact Prod.ext_iff.mpr ⟨rfl, (congrArg Subtype.val h3).symm⟩

/-- Dot product of `a` with an affine combination. -/
theorem dot_add_smul (a b c : Fin 3 → 𝔽) (s : 𝔽) :
    a ⬝ᵥ (b + s • c) = a ⬝ᵥ b + s * (a ⬝ᵥ c) := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Dot product with a difference of a scalar multiple. -/
theorem dot_sub_smul (a b c : Fin 3 → 𝔽) (s : 𝔽) :
    a ⬝ᵥ (b - s • c) = a ⬝ᵥ b - s * (a ⬝ᵥ c) := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cross product of two affine combinations of `pw` and `x`. -/
theorem cross_add_smul_self (pw x : Fin 3 → 𝔽) (c d : 𝔽) :
    (pw + c • x) ⨯₃ (pw + d • x) = (d - c) • (pw ⨯₃ x) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Crossing an affine combination with `x` itself. -/
theorem cross_add_smul_right (pw x : Fin 3 → 𝔽) (c : 𝔽) :
    (pw + c • x) ⨯₃ x = pw ⨯₃ x := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- `Bw_card` on representatives: `|(Bw (PGmk hx) (PGmk hy))| = |𝔽| - 1`
given `x` non-absolute and `y` orthogonal to `x`. -/
theorem Bw_card_rep [Fintype 𝔽] {x y : Fin 3 → 𝔽} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxx : x ⬝ᵥ x ≠ 0) (hyx : y ⬝ᵥ x = 0) :
    (Bw (PGmk hx) (PGmk hy)).card = Fintype.card 𝔽 - 1 := by
  classical
  have hxy : x ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hyx
  set pw : Fin 3 → 𝔽 := y ⨯₃ x with hpw_def
  have hpwv : pw ⨯₃ x ≠ 0 := by
    have hBAC : pw ⨯₃ x = -((x ⬝ᵥ x) • y) := by
      rw [hpw_def, cross_cross_bac_cab, hyx]
      simp
    rw [hBAC]
    exact neg_ne_zero.mpr (smul_ne_zero hxx hy)
  have hpw : pw ≠ 0 := by
    intro h0
    apply hpwv
    rw [h0]
    simp [map_smul, cross_self]
  have hdotpw_x : x ⬝ᵥ pw = 0 := dot_cross_self_right y x
  have hdotpw_y : y ⬝ᵥ pw = 0 := dot_cross_self_left y x
  have hne : ∀ c : 𝔽, c ≠ 0 → pw + c • x ≠ 0 := by
    intro c hc hsum
    have h2 := congrArg (fun z => x ⬝ᵥ z) hsum
    simp only [dotProduct_zero] at h2
    rw [dot_add_smul, hdotpw_x] at h2
    simp only [zero_add] at h2
    exact hc ((mul_eq_zero.mp h2).resolve_right hxx)
  have hfilter : (Finset.univ.filter (· ≠ (0 : 𝔽))).card = Fintype.card 𝔽 - 1 := by
    have herase : Finset.univ.filter (· ≠ (0 : 𝔽)) = Finset.univ.erase 0 := by
      ext c
      simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [← hfilter]
  refine (Finset.card_bij (fun c hc => PGmk (hne c (Finset.mem_filter.mp hc).2)) ?_ ?_ ?_).symm
  · intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    rw [mem_Bw]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hcross := (PGmk_eq_iff_cross (hne c hc0) hx).mp heq
      rw [cross_add_smul_right] at hcross
      exact hpwv hcross
    · rw [orth_PGmk]
      rw [dotProduct_comm, dot_add_smul, hdotpw_y, hyx]
      simp
    · rw [orth_PGmk, dotProduct_comm, dot_add_smul, hdotpw_x]
      simp [hc0, hxx]
  · intro c₁ hc₁ c₂ hc₂ h
    have hc₁0 : c₁ ≠ 0 := (Finset.mem_filter.mp hc₁).2
    have hc₂0 : c₂ ≠ 0 := (Finset.mem_filter.mp hc₂).2
    have hcross := (PGmk_eq_iff_cross (hne c₁ hc₁0) (hne c₂ hc₂0)).mp h
    rw [cross_add_smul_self] at hcross
    have hsub : c₂ - c₁ = 0 := by
      rcases smul_eq_zero.mp hcross with h | h
      · exact h
      · exact absurd h hpwv
    exact (sub_eq_zero.mp hsub).symm
  · intro u hu
    rw [mem_Bw] at hu
    obtain ⟨hu_ne, hu_w, hu_v⟩ := hu
    obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep u
    have hu_eq : PGmk u₀.2 = u := hu₀
    rw [← hu_eq] at hu_ne hu_w hu_v
    rw [← hu_eq]
    have h1 : u₀.1 ⬝ᵥ y = 0 := (orth_PGmk u₀.2 hy).mp hu_w
    have h2 : u₀.1 ⬝ᵥ x ≠ 0 := by
      intro hh
      exact hu_v ((orth_PGmk u₀.2 hx).mpr hh)
    have h3 : u₀.1 ⨯₃ x ≠ 0 := by
      intro hh
      exact hu_ne ((PGmk_eq_iff_cross u₀.2 hx).mpr hh)
    set t : 𝔽 := (u₀.1 ⬝ᵥ x) * (x ⬝ᵥ x)⁻¹ with ht_def
    have ht_ne : t ≠ 0 := mul_ne_zero h2 (inv_ne_zero hxx)
    set x0 : Fin 3 → 𝔽 := u₀.1 - t • x with hx0_def
    have hx0x : x0 ⬝ᵥ x = 0 := by
      rw [dotProduct_comm x0 x, hx0_def, dot_sub_smul, dotProduct_comm x u₀.1]
      have htxx : t * (x ⬝ᵥ x) = u₀.1 ⬝ᵥ x := by
        rw [ht_def, mul_assoc, inv_mul_cancel₀ hxx, mul_one]
      rw [dotProduct_comm x x, htxx, sub_self]
    have hx0y : x0 ⬝ᵥ y = 0 := by
      rw [dotProduct_comm, hx0_def, dot_sub_smul, hyx]
      have hyu : y ⬝ᵥ u₀.1 = 0 := by rw [dotProduct_comm]; exact h1
      rw [hyu]
      simp
    have hcross0 : x0 ⨯₃ pw = 0 := by
      have hanti : x0 ⨯₃ pw = -((y ⨯₃ x) ⨯₃ x0) := by
        rw [hpw_def, ← neg_cross]
      rw [hanti, cross_cross_bac_cab]
      have hyx0 : y ⬝ᵥ x0 = 0 := by rw [dotProduct_comm]; exact hx0y
      have hxx0 : x ⬝ᵥ x0 = 0 := by rw [dotProduct_comm]; exact hx0x
      rw [hyx0, hxx0]
      simp
    obtain ⟨μ, hμ⟩ := (cross_eq_zero_iff_parallel hpw).mp hcross0
    have hμ_ne : μ ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hμ
      apply h3
      have hu_exp : u₀.1 = t • x := by
        have : u₀.1 - t • x = 0 := hμ
        exact sub_eq_zero.mp this
      rw [hu_exp]
      simp [map_smul, cross_self]
    refine ⟨μ⁻¹ * t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mul_ne_zero (inv_ne_zero hμ_ne) ht_ne
    · show PGmk (hne (μ⁻¹ * t) (mul_ne_zero (inv_ne_zero hμ_ne) ht_ne)) = PGmk u₀.2
      rw [PGmk_eq_iff_cross]
      have hu_exp : u₀.1 = μ • (pw + (μ⁻¹ * t) • x) := by
        have h1' : u₀.1 = x0 + t • x := by rw [hx0_def]; simp
        rw [h1', hμ, smul_add, smul_smul]
        have hmulam : μ * (μ⁻¹ * t) = t := by
          rw [← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
        rw [hmulam]
      rw [hu_exp]
      simp [map_smul, cross_self]
      rw [smul_smul, smul_smul, mul_comm (μ⁻¹ * t) μ, ← smul_add, cross_anticomm',
        smul_zero]

/-- `Bw_card` on projective points: if `v` is non-absolute and orthogonal to `w`,
then `|Bw v w| = |𝔽| - 1`. -/
theorem Bw_card [Fintype 𝔽] {v w : PG2 𝔽} (hv : ¬ orth v v) (hvw : orth v w) :
    (Bw v w).card = Fintype.card 𝔽 - 1 := by
  obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep v
  obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep w
  have hv' : ¬ orth (PGmk v₀.2) (PGmk v₀.2) := by
    rw [← hv₀] at hv
    exact hv
  have hxy : (w₀.1 ⬝ᵥ v₀.1) = 0 := by
    have h2 : orth (PGmk v₀.2) (PGmk w₀.2) := by
      rw [← hw₀, ← hv₀] at hvw
      exact hvw
    have h3 := (orth_PGmk v₀.2 w₀.2).mp h2
    rw [dotProduct_comm] at h3
    exact h3
  rw [← hv₀, ← hw₀]
  have hvne : v₀.1 ⬝ᵥ v₀.1 ≠ 0 := by
    intro hh
    exact hv' ((orth_PGmk v₀.2 v₀.2).mpr hh)
  exact Bw_card_rep v₀.2 w₀.2 hvne hxy

/-- Dot product scaling on the right. -/
theorem dot_smul_right (a b : Fin 3 → 𝔽) (s : 𝔽) :
    a ⬝ᵥ (s • b) = s * (a ⬝ᵥ b) := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Dot product scaling on the left. -/
theorem dot_smul_left (a b : Fin 3 → 𝔽) (s : 𝔽) :
    (s • a) ⬝ᵥ b = s * (a ⬝ᵥ b) := by
  simp_rw [vec3_dotProduct]
  simp [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Common α-lemma: if `z` is orthogonal to both `w1, w2` (both orthogonal to `v`),
then `v ⨯₃ z = 0`. -/
theorem cross_w1w2_v_eq_zero {z v w1 w2 : Fin 3 → 𝔽} (hv : v ≠ 0)
    (hw1v : w1 ⬝ᵥ v = 0) (hw2v : w2 ⬝ᵥ v = 0)
    (hz1 : z ⬝ᵥ w1 = 0) (hz2 : z ⬝ᵥ w2 = 0) (hw1w2_ne : w1 ⨯₃ w2 ≠ 0) :
    v ⨯₃ z = 0 := by
  obtain ⟨α, hαeq⟩ : ∃ α, w1 ⨯₃ w2 = α • v := by
    have hz : (w1 ⨯₃ w2) ⨯₃ v = 0 := by
      rw [cross_cross_bac_cab, hw1v, hw2v]
      simp
    exact (cross_eq_zero_iff_parallel hv).mp hz
  have hαne : α ≠ 0 := by
    rintro rfl
    simp only [zero_smul] at hαeq
    exact hw1w2_ne hαeq
  have e2 : (w1 ⨯₃ w2) ⨯₃ z = α • (v ⨯₃ z) := by
    rw [hαeq]
    simp [map_smul]
  have e3 : (w1 ⨯₃ w2) ⨯₃ z = 0 := by
    rw [cross_cross_bac_cab]
    have g1 : w1 ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz1
    have g2 : w2 ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz2
    rw [g1, g2]
    simp
  rw [e2] at e3
  rcases smul_eq_zero.mp e3 with h | h
  · exact absurd h hαne
  · exact h

/-- Passo 3 on representatives: `y = x ⨯₃ w2` lands in the `w2`-block and is adjacent to `x`. -/
theorem crossMap_rep {x v w1 w2 : Fin 3 → 𝔽} (hx : x ≠ 0) (hv : v ≠ 0)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hxv_ne : x ⨯₃ v ≠ 0) (hxw1 : x ⬝ᵥ w1 = 0) (hxv : x ⬝ᵥ v ≠ 0)
    (hw1v : w1 ⬝ᵥ v = 0) (hw2v : w2 ⬝ᵥ v = 0) (hw12 : w2 ⬝ᵥ w1 ≠ 0)
    (hw1w2_ne : w1 ⨯₃ w2 ≠ 0) :
    (x ⨯₃ w2) ≠ 0 ∧ (x ⨯₃ w2) ⬝ᵥ w2 = 0 ∧ (x ⨯₃ w2) ⨯₃ v ≠ 0 ∧
      (x ⨯₃ w2) ⬝ᵥ v ≠ 0 ∧ x ⬝ᵥ (x ⨯₃ w2) = 0 ∧ x ⨯₃ (x ⨯₃ w2) ≠ 0 := by
  have h3a : x ⨯₃ w2 ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hw2).mp h0
    have h2 : x ⬝ᵥ w1 = c * (w2 ⬝ᵥ w1) := by rw [hc, dot_smul_left]
    rw [hxw1] at h2
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact h
      · exact absurd h hw12
    apply hx
    rw [hc, hc0]
    simp
  have h3b : (x ⨯₃ w2) ⬝ᵥ w2 = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self_right x w2
  have h3c : (x ⨯₃ w2) ⨯₃ v ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hv).mp h0
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact h3a hc
    have h2 : (x ⨯₃ w2) ⬝ᵥ x = c * (v ⬝ᵥ x) := by rw [hc, dot_smul_left]
    have h3 : (x ⨯₃ w2) ⬝ᵥ x = 0 := by
      rw [dotProduct_comm]
      exact dot_cross_self_left x w2
    rw [h3] at h2
    have hvx : v ⬝ᵥ x ≠ 0 := by rw [dotProduct_comm]; exact hxv
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact hc0 h
    · exact hvx h
  have h3d : (x ⨯₃ w2) ⬝ᵥ v ≠ 0 := by
    intro h0
    have hxp : x ⬝ᵥ (w2 ⨯₃ v) = 0 := by rwa [dot_cross_cycle] at h0
    have hw1v' : v ⬝ᵥ w1 = 0 := by rw [dotProduct_comm]; exact hw1v
    have hp2w1 : (w2 ⨯₃ v) ⨯₃ w1 = (w2 ⬝ᵥ w1) • v := by
      rw [cross_cross_bac_cab, hw1v']
      simp
    have hα : (w2 ⬝ᵥ w1) • (v ⨯₃ x) = 0 := by
      have e2 : ((w2 ⨯₃ v) ⨯₃ w1) ⨯₃ x = (w2 ⬝ᵥ w1) • (v ⨯₃ x) := by
        rw [hp2w1]
        simp [map_smul]
      have e3 : ((w2 ⨯₃ v) ⨯₃ w1) ⨯₃ x = 0 := by
        rw [cross_cross_bac_cab]
        have g1 : (w2 ⨯₃ v) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxp
        have g2 : w1 ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxw1
        rw [g1, g2]
        simp
      rw [e2] at e3
      exact e3
    have hvx0 : v ⨯₃ x = 0 := by
      rcases smul_eq_zero.mp hα with h | h
      · exact absurd h hw12
      · exact h
    apply hxv_ne
    have hsum := cross_anticomm' v x
    simpa [hvx0] using hsum
  have h3e_ne : x ⨯₃ (x ⨯₃ w2) ≠ 0 := by
    intro h0
    have h0' : (x ⨯₃ w2) ⨯₃ x = 0 := by
      have hsum := cross_anticomm' x (x ⨯₃ w2)
      simpa [h0] using hsum
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hx).mp h0'
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact h3a hc
    have hxw2 : x ⬝ᵥ w2 = 0 := by
      have h2 : (x ⨯₃ w2) ⬝ᵥ w2 = c * (x ⬝ᵥ w2) := by rw [hc, dot_smul_left]
      rw [h3b] at h2
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact absurd h hc0
      · exact h
    have hvx0 : v ⨯₃ x = 0 :=
      cross_w1w2_v_eq_zero hv hw1v hw2v hxw1 hxw2 hw1w2_ne
    apply hxv_ne
    have hsum := cross_anticomm' v x
    simpa [hvx0] using hsum
  exact ⟨h3a, h3b, h3c, h3d, dot_cross_self_left x w2, h3e_ne⟩

/-- Uniqueness on representatives: `z` orthogonal to `x` and `w2` is parallel to `x ⨯₃ w2`. -/
theorem crossMap_unique_rep {z x w2 : Fin 3 → 𝔽} (hzw2 : z ⬝ᵥ w2 = 0) (hzx : z ⬝ᵥ x = 0) :
    z ⨯₃ (x ⨯₃ w2) = 0 := by
  have hxz : x ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hzx
  rw [cross_cross_eq_smul_sub_smul', hzw2, hxz]
  simp

/-- Inverse on representatives: `(x ⨯₃ w2) ⨯₃ w1` is a multiple of `x`. -/
theorem crossMap_inverse_rep {x w1 w2 : Fin 3 → 𝔽} (hxw1 : x ⬝ᵥ w1 = 0) :
    (x ⨯₃ w2) ⨯₃ w1 = -((w2 ⬝ᵥ w1) • x) := by
  rw [cross_cross_bac_cab, hxw1]
  simp

/-- Projective orthogonality is symmetric. -/
theorem orth_comm {u w : PG2 𝔽} : orth u w ↔ orth w u := by
  show u.out.1 ⬝ᵥ w.out.1 = 0 ↔ w.out.1 ⬝ᵥ u.out.1 = 0
  rw [dotProduct_comm]

/-- Passo 3 at the projective level: `crossProj v · w2` maps `Bw v w1` into `Bw v w2`,
uniquely determines neighbors, is adjacent to `x`, and inverts by crossing with `w1`. -/
theorem crossProj_mem_unique [Fintype 𝔽] {v w1 w2 : PG2 𝔽}
    (hv : ¬ orth v v) (hvw1 : orth v w1) (hvw2 : orth v w2)
    (h12 : ¬ orth w1 w2) (hne : w1 ≠ w2) {x : PG2 𝔽} (hxmem : x ∈ Bw v w1) :
    crossProj v x w2 ∈ Bw v w2 ∧
      (∀ z : PG2 𝔽, z ∈ Bw v w2 → orth x z → z = crossProj v x w2) ∧
      orth x (crossProj v x w2) ∧
      crossProj v (crossProj v x w2) w1 = x := by
  classical
  obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep v
  obtain ⟨w₁₀, hw₁₀⟩ := Quotient.exists_rep w1
  obtain ⟨w₂₀, hw₂₀⟩ := Quotient.exists_rep w2
  have hvv : v₀.1 ⬝ᵥ v₀.1 ≠ 0 := by
    intro hh
    apply hv
    rw [← hv₀]
    exact (orth_PGmk v₀.2 v₀.2).mpr hh
  have hw1v : w₁₀.1 ⬝ᵥ v₀.1 = 0 := by
    have h2 : orth (PGmk v₀.2) (PGmk w₁₀.2) := by
      rw [← hv₀, ← hw₁₀] at hvw1
      exact hvw1
    have h3 := (orth_PGmk v₀.2 w₁₀.2).mp h2
    rw [dotProduct_comm] at h3
    exact h3
  have hw2v : w₂₀.1 ⬝ᵥ v₀.1 = 0 := by
    have h2 : orth (PGmk v₀.2) (PGmk w₂₀.2) := by
      rw [← hv₀, ← hw₂₀] at hvw2
      exact hvw2
    have h3 := (orth_PGmk v₀.2 w₂₀.2).mp h2
    rw [dotProduct_comm] at h3
    exact h3
  have hw12r : w₂₀.1 ⬝ᵥ w₁₀.1 ≠ 0 := by
    intro hh
    apply h12
    rw [← hw₁₀, ← hw₂₀]
    exact (orth_PGmk w₁₀.2 w₂₀.2).mpr (by rw [dotProduct_comm]; exact hh)
  have hw1w2_ne : w₁₀.1 ⨯₃ w₂₀.1 ≠ 0 := by
    intro hh
    apply hne
    rw [← hw₁₀, ← hw₂₀]
    exact (PGmk_eq_iff_cross w₁₀.2 w₂₀.2).mpr hh
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep x
  rw [mem_Bw] at hxmem
  obtain ⟨hxv_point, hxw1_pt, hxv_pt⟩ := hxmem
  rw [← hx₀] at hxv_point hxw1_pt hxv_pt
  have hxv_ne : x₀.1 ⨯₃ v₀.1 ≠ 0 := by
    intro hh
    apply hxv_point
    rw [← hv₀]
    exact (PGmk_eq_iff_cross x₀.2 v₀.2).mpr hh
  have hxw1 : x₀.1 ⬝ᵥ w₁₀.1 = 0 := by
    rw [← hw₁₀] at hxw1_pt
    have h2 : orth (PGmk x₀.2) (PGmk w₁₀.2) := hxw1_pt
    exact (orth_PGmk x₀.2 w₁₀.2).mp h2
  have hxv : x₀.1 ⬝ᵥ v₀.1 ≠ 0 := by
    intro hh
    apply hxv_pt
    rw [← hv₀]
    exact (orth_PGmk x₀.2 v₀.2).mpr hh
  obtain ⟨h3a, h3b, h3c, h3d, h3e_orth, h3e_ne⟩ :=
    crossMap_rep x₀.2 v₀.2 w₁₀.2 w₂₀.2 hxv_ne hxw1 hxv hw1v hw2v hw12r hw1w2_ne
  have hcp : crossProj v x w2 = PGmk h3a := by
    rw [← hx₀, ← hw₂₀]
    exact crossProj_PGmk x₀.2 w₂₀.2 h3a v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcp, mem_Bw]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply h3c
      exact (PGmk_eq_iff_cross h3a v₀.2).mp (heq.trans hv₀.symm)
    · rw [← hw₂₀]
      exact (orth_PGmk h3a w₂₀.2).mpr h3b
    · intro horth
      apply h3d
      rw [← hv₀] at horth
      exact (orth_PGmk h3a v₀.2).mp horth
  · intro z hzmem hzorth
    rw [mem_Bw] at hzmem
    obtain ⟨hz_v, hz_w2, hz_v'⟩ := hzmem
    obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep z
    rw [← hz₀] at hz_v hz_w2 hz_v'
    rw [← hx₀, ← hz₀] at hzorth
    have hz_w2r : z₀.1 ⬝ᵥ w₂₀.1 = 0 := by
      rw [← hw₂₀] at hz_w2
      exact (orth_PGmk z₀.2 w₂₀.2).mp hz_w2
    have hz_xr : z₀.1 ⬝ᵥ x₀.1 = 0 := by
      have h2 : orth (PGmk z₀.2) (PGmk x₀.2) := orth_comm.mp hzorth
      exact (orth_PGmk z₀.2 x₀.2).mp h2
    have huniq : z₀.1 ⨯₃ (x₀.1 ⨯₃ w₂₀.1) = 0 := crossMap_unique_rep hz_w2r hz_xr
    rw [hcp, ← hz₀]
    exact (PGmk_eq_iff_cross z₀.2 h3a).mpr huniq
  · rw [hcp, ← hx₀]
    exact (orth_PGmk x₀.2 h3a).mpr h3e_orth
  · have hinv_ne : (x₀.1 ⨯₃ w₂₀.1) ⨯₃ w₁₀.1 ≠ 0 := by
      rw [crossMap_inverse_rep hxw1]
      exact neg_ne_zero.mpr (smul_ne_zero hw12r x₀.2)
    have hcp2 : crossProj v (PGmk h3a) w1 = PGmk hinv_ne := by
      rw [← hw₁₀]
      exact crossProj_PGmk h3a w₁₀.2 hinv_ne v
    rw [hcp, hcp2, ← hx₀]
    apply (PGmk_eq_iff_cross hinv_ne x₀.2).mpr
    rw [crossMap_inverse_rep hxw1]
    simp [map_smul, cross_self]

/-- Passo 3: the `crossProj` equiv `Bw v w1 ≃ Bw v w2` and disjointness of the blocks. -/
theorem ERq_Bw_matching_equiv [Fintype 𝔽] {v w1 w2 : PG2 𝔽}
    (hv : ¬ orth v v) (hvw1 : orth v w1) (hvw2 : orth v w2)
    (h12 : ¬ orth w1 w2) (hne : w1 ≠ w2) :
    (∃ f : (Bw v w1) ≃ (Bw v w2), ∀ x y, orth x.1 y.1 ↔ y = f x) ∧
      Disjoint (Bw v w1) (Bw v w2) := by
  classical
  have h12' : ¬ orth w2 w1 := fun h => h12 (orth_comm.mp h)
  have hli : ∀ x : Bw v w1, crossProj v (crossProj v x.1 w2) w1 = x.1 :=
    fun x => (crossProj_mem_unique hv hvw1 hvw2 h12 hne x.2).2.2.2
  have hri : ∀ y : Bw v w2, crossProj v (crossProj v y.1 w1) w2 = y.1 :=
    fun y => (crossProj_mem_unique hv hvw2 hvw1 h12' (Ne.symm hne) y.2).2.2.2
  refine ⟨⟨Equiv.mk (fun x => ⟨crossProj v x.1 w2,
      (crossProj_mem_unique hv hvw1 hvw2 h12 hne x.2).1⟩)
    (fun y => ⟨crossProj v y.1 w1,
      (crossProj_mem_unique hv hvw2 hvw1 h12' (Ne.symm hne) y.2).1⟩)
    (fun x => Subtype.ext (hli x)) (fun y => Subtype.ext (hri y)), ?_⟩, ?_⟩
  · intro x y
    constructor
    · intro horth
      apply Subtype.ext
      exact (crossProj_mem_unique hv hvw1 hvw2 h12 hne x.2).2.1 y.1 y.2 horth
    · intro hyx
      rw [hyx]
      exact (crossProj_mem_unique hv hvw1 hvw2 h12 hne x.2).2.2.1
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep v
    obtain ⟨w₁₀, hw₁₀⟩ := Quotient.exists_rep w1
    obtain ⟨w₂₀, hw₂₀⟩ := Quotient.exists_rep w2
    obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep z
    have hw1v : w₁₀.1 ⬝ᵥ v₀.1 = 0 := by
      have h2 : orth (PGmk v₀.2) (PGmk w₁₀.2) := by
        have h3 := hvw1
        rw [← hv₀, ← hw₁₀] at h3
        exact h3
      have h4 := (orth_PGmk v₀.2 w₁₀.2).mp h2
      rw [dotProduct_comm] at h4
      exact h4
    have hw2v : w₂₀.1 ⬝ᵥ v₀.1 = 0 := by
      have h2 : orth (PGmk v₀.2) (PGmk w₂₀.2) := by
        have h3 := hvw2
        rw [← hv₀, ← hw₂₀] at h3
        exact h3
      have h4 := (orth_PGmk v₀.2 w₂₀.2).mp h2
      rw [dotProduct_comm] at h4
      exact h4
    have hw1w2_ne : w₁₀.1 ⨯₃ w₂₀.1 ≠ 0 := by
      intro hh
      apply hne
      rw [← hw₁₀, ← hw₂₀]
      exact (PGmk_eq_iff_cross w₁₀.2 w₂₀.2).mpr hh
    rw [mem_Bw] at hz1 hz2
    obtain ⟨hz_v, hz_w1, -⟩ := hz1
    obtain ⟨-, hz_w2, -⟩ := hz2
    have hz1r : z₀.1 ⬝ᵥ w₁₀.1 = 0 := by
      rw [← hz₀, ← hw₁₀] at hz_w1
      exact (orth_PGmk z₀.2 w₁₀.2).mp hz_w1
    have hz2r : z₀.1 ⬝ᵥ w₂₀.1 = 0 := by
      rw [← hz₀, ← hw₂₀] at hz_w2
      exact (orth_PGmk z₀.2 w₂₀.2).mp hz_w2
    have hv0 : v₀.2 = v₀.2 := rfl
    have hzv : v₀.1 ⨯₃ z₀.1 = 0 :=
      cross_w1w2_v_eq_zero v₀.2 hw1v hw2v hz1r hz2r hw1w2_ne
    apply hz_v
    rw [← hz₀, ← hv₀]
    apply (PGmk_eq_iff_cross z₀.2 v₀.2).mpr
    have hsum := cross_anticomm' v₀.1 z₀.1
    simpa [hzv] using hsum

/-- Corollary: the bipartite edges between `Bw v w1` and `Bw v w2` number `|𝔽| - 1`. -/
theorem bipEdges_card_eq [Fintype 𝔽] {v w1 w2 : PG2 𝔽}
    (hv : ¬ orth v v) (hvw1 : orth v w1) (hvw2 : orth v w2)
    (h12 : ¬ orth w1 w2) (hne : w1 ≠ w2) :
    (bipEdges (Bw v w1) (Bw v w2)).card = Fintype.card 𝔽 - 1 := by
  obtain ⟨⟨f, hf⟩, hdisj⟩ := ERq_Bw_matching_equiv hv hvw1 hvw2 h12 hne
  rw [bipEdges_card_of_equiv f hf hdisj]
  exact Bw_card hv hvw1

/-- Adjacency in the polarity graph: distinct orthogonal points. -/
def adjPG (u w : PG2 𝔽) : Prop := u ≠ w ∧ orth u w

open Classical in
/-- Neighbors of `w` different from `v`. -/
noncomputable def NPGw [Fintype 𝔽] (v w : PG2 𝔽) : Finset (PG2 𝔽) :=
  Finset.univ.filter (fun u => u ≠ v ∧ adjPG u w)

open Classical in
/-- Exact distance-2 neighborhood of `v`. -/
noncomputable def N2PG [Fintype 𝔽] (v : PG2 𝔽) : Finset (PG2 𝔽) :=
  Finset.univ.filter (fun u => u ≠ v ∧ ¬ adjPG u v ∧ ∃ t, adjPG t v ∧ adjPG u t)

open Classical in
/-- Membership in `NPGw`. -/
theorem mem_NPGw [Fintype 𝔽] {u v w : PG2 𝔽} :
    u ∈ NPGw v w ↔ u ≠ v ∧ adjPG u w := by
  simp [NPGw]

open Classical in
/-- Membership in `N2PG`. -/
theorem mem_N2PG [Fintype 𝔽] {u v : PG2 𝔽} :
    u ∈ N2PG v ↔ u ≠ v ∧ ¬ adjPG u v ∧ ∃ t, adjPG t v ∧ adjPG u t := by
  simp [N2PG]

open Classical in
/-- `Bw` as an intersection of neighborhoods: `Bw v w = N(v,w) ∩ N2(v)`. -/
theorem Bw_eq_N2_inter [Fintype 𝔽] {v w : PG2 𝔽}
    (hv : ¬ orth v v) (hvw : orth v w) :
    Bw v w = NPGw v w ∩ N2PG v := by
  classical
  have hwv : w ≠ v := by
    intro h
    apply hv
    exact h ▸ hvw
  ext u
  rw [mem_Bw, Finset.mem_inter, mem_NPGw, mem_N2PG]
  constructor
  · rintro ⟨huv, huw, huv2⟩
    have huw_ne : u ≠ w := by
      intro h
      apply huv2
      rw [h]
      exact orth_comm.mp hvw
    have hnav : ¬ adjPG u v := by
      rintro ⟨h1, h2⟩
      exact huv2 h2
    exact ⟨⟨huv, huw_ne, huw⟩, huv, hnav, w, ⟨hwv, orth_comm.mp hvw⟩, ⟨huw_ne, huw⟩⟩
  · rintro ⟨⟨huv, -, huw⟩, -, hnav, -⟩
    refine ⟨huv, huw, ?_⟩
    rintro horth
    exact hnav ⟨huv, horth⟩

end Projective

end Erdos159
