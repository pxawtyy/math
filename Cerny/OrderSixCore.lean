import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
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

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

/-!
# Order-6 Core Machinery & Complete Closure of `n = 7`
-/

namespace Cerny.OrderSixCore

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies
open Cerny.PreimageBlocking Cerny.PreimageOrbitGrowth

/-! ### 1. Flexible Cardinality-Stratified Orbit-Growth Assembly -/

section FlexAssembly

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Flexible Orbit-Growth Assembly:**
Replaces the blunt `|(Bad 0)_≥2| + 2 ≤ n` with a cardinality-by-cardinality cap. -/
theorem cerny_of_bounded_excess_orbit_flex [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0))
    (hcap : ∀ (s : ℕ) (T : Fin s → Finset Q),
      (∀ i, 2 ≤ (T i).card ∧ (T i).card < Fintype.card Q) →
      (∀ i j, (T i).card = (T j).card → i = j) →
      (∀ i, ∑ k : Fin (e + 1), (if T i ∈ Bad k then 1 else 0) ≤
        ((Bad 0).filter (fun X => X.card = (T i).card)).card) →
      ∑ i : Fin s, (∑ k : Fin (e + 1), if T i ∈ Bad k then 1 else 0) + 2 ≤ Fintype.card Q)
    (hext : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α,
        w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) ∧
        S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  let n := Fintype.card Q
  have hn2 : 2 ≤ n := by
    have h0 := hcap 0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simp at h0; exact h0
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
          · have hi0 : i = 0 := Fin.ext hi
            subst i; simp [T', ws']; change T 0 = A.preimage S u; exact hT0
          · have hcne : i.castSucc.1 ≠ 0 := hi
            dsimp only [T', ws']
            rw [dif_neg (by simp), dif_neg hcne, dif_neg hi]
            have h1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = (⟨i.1 - 1, by omega⟩ : Fin s).succ :=
              Fin.ext (by simp; omega)
            have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            rw [h1, h2]; exact hTstep ⟨i.1 - 1, by omega⟩
        · intro i
          by_cases hi : i.1 = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst i; simp [T']; rw [hT0]; exact hu_gt
          · have hcne : i.castSucc.1 ≠ 0 := hi
            dsimp only [T']
            rw [dif_neg hcne, dif_neg (by simp)]
            have h1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (s + 1)) = (⟨i.1 - 1, by omega⟩ : Fin s).succ :=
              Fin.ext (by simp; omega)
            have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            rw [h1, h2]; exact hTinc ⟨i.1 - 1, by omega⟩
        · intro i
          by_cases hi : i.1 = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst i; simp [ws', T', hT0]; rw [Finset.card_filter]; exact hu_len
          · have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            have hcastT : T' i.castSucc = T ⟨i.1 - 1, by omega⟩ := by
              dsimp only [T']; rw [dif_neg (by simpa using hi)]; exact congrArg T h2
            have hlen := hTlen ⟨i.1 - 1, by omega⟩
            have hcastEq : T (⟨i.1 - 1, by omega⟩ : Fin s).castSucc =
                T ⟨i.1 - 1, by omega⟩ := congrArg T h2
            rw [hcastEq] at hlen
            have hws : ws' i = ws ⟨i.1 - 1, by omega⟩ := by dsimp only [ws']; rw [dif_neg hi]
            rw [hcastT, hws]; exact hlen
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
  have hT_card_inj : ∀ i j : Fin s, (T i.castSucc).card = (T j.castSucc).card → i = j := by
    intro i j hEq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hEq (ne_of_lt (hT_mono i.1 j.1 (by omega) hlt))
    · exact Fin.ext heq
    · exact absurd hEq (ne_of_gt (hT_mono j.1 i.1 (by omega) hgt))
  have hT_ge2 : ∀ i : Fin s, 2 ≤ (T i.castSucc).card := by
    intro i
    by_cases hi0 : i.1 = 0
    · have : i.castSucc = 0 := Fin.ext hi0; rw [this, hT0]; exact hc₀_card
    · have hlt := hT_mono 0 i.1 (by omega) (by omega)
      change (T 0).card < (T i.castSucc).card at hlt
      rw [hT0] at hlt
      exact le_of_lt (lt_of_le_of_lt hc₀_card hlt)
  have hT_lt_n : ∀ i : Fin s, (T i.castSucc).card < n := by
    intro i
    have hlt := hT_mono i.1 s le_rfl i.2
    have hlast : T ⟨s, Nat.lt_succ_of_le le_rfl⟩ = Finset.univ := hTlast
    rw [hlast, Finset.card_univ] at hlt
    exact hlt
  have hs_le : s ≤ n - 2 := by
    have hgrow : ∀ k (hk : k ≤ s), 2 + k ≤ (T ⟨k, by omega⟩).card := by
      intro k
      induction k with
      | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (s + 1)) = 0 from rfl, hT0]; exact hc₀_card
      | succ k ihk =>
        intro hk; have h1 := ihk (by omega)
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
      have hlast : (⟨(Fin.last (s + 1)).1 - 1, by simp⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp)
      rw [hlast]; exact hTlast)
    (fun i => by
      by_cases hi : i.1 = 0
      · have hi' : i = 0 := Fin.ext hi; simp [T_full, ws_full, hi', hT0, S₁]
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
  -- Prove per-step orbit lower bound inside the matching cardinality fiber.
  have hc_le_same : ∀ i : Fin s,
      (∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0) ≤
        ((Bad 0).filter (fun X => X.card = (T i.castSucc).card)).card := by
    intro i
    let ci := ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0
    have hci_le : ci ≤ e + 1 := by
      calc ci ≤ ∑ _k : Fin (e + 1), 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
        _ = e + 1 := by simp
    by_cases h0 : ci = 0
    · change ci ≤ _; omega
    · have hmem : T i.castSucc ∈ Bad ⟨ci - 1, by omega⟩ := by
        by_contra hnot
        have hsub : Finset.univ.filter (fun k : Fin (e + 1) => T i.castSucc ∈ Bad k) ⊆
            Finset.univ.filter (fun k : Fin (e + 1) => k.1 < ci - 1) := by
          intro k hk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          by_contra hge
          exact hnot (hmono ⟨ci - 1, by omega⟩ k (Nat.le_of_not_gt hge) (Finset.mem_filter.mp hk).2)
        have hc_eq : ci = (Finset.univ.filter (fun k : Fin (e + 1) =>
            T i.castSucc ∈ Bad k)).card := by
          dsimp only [ci]; rw [Finset.card_filter]
        have hle1 : ci ≤ (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < ci - 1)).card := by
          calc ci = (Finset.univ.filter (fun k : Fin (e + 1) =>
                T i.castSucc ∈ Bad k)).card := hc_eq
            _ ≤ _ := Finset.card_le_card hsub
        have hle2 : (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < ci - 1)).card ≤ ci - 1 := by
          calc (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < ci - 1)).card
              ≤ (Finset.range (ci - 1)).card := by
                refine Finset.card_le_card_of_injOn
                  (s := Finset.univ.filter (fun k : Fin (e + 1) => k.1 < ci - 1))
                  (t := Finset.range (ci - 1)) (fun k : Fin (e + 1) => k.1) ?_ ?_
                · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                · intro x _ y _ h; exact Fin.ext h
            _ = ci - 1 := Finset.card_range _
        omega
      have hpres : ∀ w : List α, w.length ≤ ci - 1 →
          (A.preimage (T i.castSucc) w).card = (T i.castSucc).card :=
        fun w hw => (horbit ⟨ci - 1, by omega⟩ (T i.castSucc) hmem w hw).1
      have hgr := preimage_orbit_growth A hsync (by have := hT_ge2 i; omega) (hT_lt_n i) (ci - 1) hpres
      have hsub : preimageReach A (T i.castSucc) (ci - 1) ⊆
          (Bad 0).filter (fun X => X.card = (T i.castSucc).card) := by
        intro X hX; rw [mem_preimageReach_iff] at hX
        rcases hX with ⟨w, hw, rfl⟩
        have hsp := horbit ⟨ci - 1, by omega⟩ (T i.castSucc) hmem w hw
        exact Finset.mem_filter.mpr ⟨hsp.2, hsp.1⟩
      have hcard_le := Finset.card_le_card hsub
      change ci ≤ _; omega
  have hsum_c := hcap s (fun i => T i.castSucc) (fun i => ⟨hT_ge2 i, hT_lt_n i⟩) hT_card_inj hc_le_same
  have hsum_ws : ∑ i : Fin s, (ws i).length ≤
      s * (n - 1) + ∑ i : Fin s, ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0 := by
    calc ∑ i : Fin s, (ws i).length
        ≤ ∑ i : Fin s, ((n - 1) + ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0) :=
          Finset.sum_le_sum fun i _ => hTlen i
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hs' : s * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hs_le
  have harith : 1 + (n - 2) * (n - 1) + (n - 2) = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]; ring
  change 1 + ∑ i : Fin s, (ws i).length ≤ (n - 1) ^ 2
  omega

end FlexAssembly

/-! ### 2. 4-Atom Boolean Algebra Theorem for `|F| = 7` in Dimension `≤ 4` -/

section FourAtoms

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private lemma card_sdiff_univ_add (S : Finset Q) :
    (Finset.univ \ S).card + S.card = Fintype.card Q := by
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em' (q ∈ S)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- **4-Atom Characterization of Equality in `card_noncomp_01_le_pow` (`d = 4`):**
If `W ≤ (Q → ℚ)` has `finrank ℚ W ≤ 4`, `1 ∈ W`, and `F` is a complement-free family of `7`
proper nonempty subsets with `indQ S ∈ W`, then `W` is the Boolean algebra generated by `4`
nonempty pairwise disjoint atoms `A : Fin 4 → Finset Q` partitioning `Q`. -/
theorem four_atoms_of_card_seven [Nonempty Q]
    (W : Submodule ℚ (Q → ℚ)) (hdim : Module.finrank ℚ W ≤ 4)
    (h1 : (fun _ : Q => (1 : ℚ)) ∈ W)
    (F : Finset (Finset Q)) (hF7 : F.card = 7)
    (hproper : ∀ S ∈ F, 1 ≤ S.card ∧ S.card < Fintype.card Q)
    (hmem : ∀ S ∈ F, indQ S ∈ W)
    (hncomp : ∀ S ∈ F, Finset.univ \ S ∉ F) :
    ∃ A : Fin 4 → Finset Q,
      (∀ r : Fin 4, (A r).Nonempty) ∧
      (∀ r : Fin 4, indQ (A r) ∈ W) ∧
      (∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂)) ∧
      (∀ q : Q, ∃ r : Fin 4, q ∈ A r) ∧
      (∀ S ∈ F, ∃ mask : Finset (Fin 4), mask.Nonempty ∧ mask ≠ Finset.univ ∧
        S = mask.biUnion A) := by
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
    rcases Finset.mem_image.mp hSFc with ⟨S', hS'F, rfl⟩; exact hncomp S' hS'F hSF
  have hdisj2 : Disjoint (F ∪ Fc) T := by
    rw [Finset.disjoint_left]; intro S hS hST
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hST
    have hpropS : 1 ≤ S.card ∧ S.card < Fintype.card Q := by
      rcases Finset.mem_union.mp hS with h | h
      · exact hproper S h
      · rcases Finset.mem_image.mp h with ⟨S', hS', rfl⟩
        have h' := hproper S' hS'; have hadd := card_sdiff_univ_add S'; omega
    rcases hST with rfl | rfl <;> simp at hpropS
  have hT_card : T.card = 2 := by
    refine Finset.card_pair ?_
    intro hEq; have := congrArg Finset.card hEq; have hpos : 0 < Fintype.card Q := Fintype.card_pos
    simp at this; omega
  have hG_card : G.card = 16 := by
    dsimp only [G]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hFc_card, hT_card, hF7]
  obtain ⟨I, hIcard, hIinj⟩ := exists_injective_coords 4 W hdim
  have hinj : Set.InjOn (fun S : Finset Q => S ∩ I) (G : Set (Finset Q)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hdiff : indQ S₁ - indQ S₂ = 0 := by
      apply hIinj _ (W.sub_mem (hG_mem S₁ hS₁) (hG_mem S₂ hS₂))
      intro q hqI
      have hiff : q ∈ S₁ ↔ q ∈ S₂ := by
        have := Finset.ext_iff.mp hEq q; simpa [Finset.mem_inter, hqI] using this
      simp [indQ, hiff]
    ext q; have hq := congrFun hdiff q
    by_cases h1' : q ∈ S₁ <;> by_cases h2' : q ∈ S₂ <;> simp [indQ, h1', h2'] at hq ⊢
  have himg_sub : G.image (fun S => S ∩ I) ⊆ I.powerset := fun X hX => by
    rcases Finset.mem_image.mp hX with ⟨S, _, rfl⟩
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have himg_card : (G.image (fun S => S ∩ I)).card = 16 := by
    rw [Finset.card_image_of_injOn hinj, hG_card]
  have hI_eq4 : I.card = 4 := by
    have hle := Finset.card_le_card himg_sub
    rw [himg_card, Finset.card_powerset] at hle
    have : I.card ≤ 4 := hIcard
    rcases (by omega : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 ∨ I.card = 4) with
      h | h | h | h | h <;> rw [h] at hle ⊢ <;> omega
  have himg_eq : G.image (fun S => S ∩ I) = I.powerset :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_powerset, hI_eq4, himg_card]; norm_num)
  let eI : I ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_eq4])
  let q_of : Fin 4 → Q := fun r => (eI.symm r).1
  have hq_mem : ∀ r : Fin 4, q_of r ∈ I := fun r => (eI.symm r).2
  have hq_inj : Function.Injective q_of := fun r₁ r₂ h => eI.symm.injective (Subtype.ext h)
  have hA_ex : ∀ r : Fin 4, ∃ X ∈ G, X ∩ I = {q_of r} := by
    intro r
    have hmem_p : {q_of r} ∈ I.powerset :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hq_mem r))
    rw [← himg_eq] at hmem_p
    exact Finset.mem_image.mp hmem_p
  choose A hA_G hA_inter using hA_ex
  have hA_sum : ∑ r : Fin 4, indQ (A r) = fun _ => (1 : ℚ) := by
    have hW_mem : (∑ r : Fin 4, indQ (A r)) - (fun _ => (1 : ℚ)) ∈ W :=
      W.sub_mem (W.sum_mem fun r _ => hG_mem (A r) (hA_G r)) h1
    have hzero : (∑ r : Fin 4, indQ (A r)) - (fun _ => (1 : ℚ)) = 0 := by
      apply hIinj _ hW_mem
      intro q hqI
      let k := eI ⟨q, hqI⟩
      have hqk : q_of k = q := by dsimp only [q_of, k]; simp
      simp only [Pi.sub_apply, Finset.sum_apply]
      have hterm : ∀ r : Fin 4, indQ (A r) q = if r = k then 1 else 0 := fun r => by
        have hiff : q ∈ A r ↔ r = k := by
          have := Finset.ext_iff.mp (hA_inter r) q
          simp only [Finset.mem_inter, hqI, and_true, Finset.mem_singleton] at this
          rw [this, ← hqk]; exact ⟨fun h => hq_inj h.symm, fun h => by rw [h]⟩
        by_cases hr : r = k
        · subst r; simp [indQ, hiff]
        · simp [indQ, hiff, hr]
      simp_rw [hterm]; simp
    exact sub_eq_zero.mp hzero
  have hA_disj : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]; intro q h1q h2q
    have hsum := congrFun hA_sum q
    rw [Finset.sum_apply] at hsum
    have hge2 : (2 : ℚ) ≤ ∑ r : Fin 4, indQ (A r) q := by
      have hsub : ({r₁, r₂} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have h1' : (2 : ℚ) = ∑ r ∈ ({r₁, r₂} : Finset (Fin 4)), indQ (A r) q := by
        rw [Finset.sum_pair hne]; simp [indQ, h1q, h2q]; norm_num
      rw [h1']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by
        by_cases h : q ∈ A r <;> simp [indQ, h]
    linarith
  have hA_cov : ∀ q : Q, ∃ r : Fin 4, q ∈ A r := by
    intro q; by_contra hall; push_neg at hall
    have hsum := congrFun hA_sum q
    rw [Finset.sum_apply] at hsum
    have h0 : ∑ r : Fin 4, indQ (A r) q = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [indQ, hall r]
    linarith
  refine ⟨A, fun r => ⟨q_of r, (Finset.mem_inter.mp (hA_inter r ▸ Finset.mem_singleton_self _)).1⟩,
    fun r => hG_mem (A r) (hA_G r), hA_disj, hA_cov, ?_⟩
  intro S hSF
  let mask := Finset.univ.filter (fun r : Fin 4 => q_of r ∈ S)
  have hS_eq : S = mask.biUnion A := by
    have hdiff : indQ S - ∑ r ∈ mask, indQ (A r) = 0 := by
      apply hIinj _ (W.sub_mem (hmem S hSF) (W.sum_mem fun r _ => hG_mem (A r) (hA_G r)))
      intro q hqI
      let k := eI ⟨q, hqI⟩
      have hqk : q_of k = q := by dsimp only [q_of, k]; simp
      simp only [Pi.sub_apply, Finset.sum_apply]
      have hterm : ∀ r ∈ mask, indQ (A r) q = if r = k then 1 else 0 := fun r _ => by
        have hiff : q ∈ A r ↔ r = k := by
          have := Finset.ext_iff.mp (hA_inter r) q
          simp only [Finset.mem_inter, hqI, and_true, Finset.mem_singleton] at this
          rw [this, ← hqk]; exact ⟨fun h => hq_inj h.symm, fun h => by rw [h]⟩
        by_cases hr : r = k
        · subst r; simp [indQ, hiff]
        · simp [indQ, hiff, hr]
      rw [Finset.sum_congr rfl hterm]
      by_cases hqS : q ∈ S
      · have hk_m : k ∈ mask := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hqk ▸ hqS⟩
        simp [indQ, hqS, hk_m]
      · have hk_nm : k ∉ mask := fun h => hqS (hqk ▸ (Finset.mem_filter.mp h).2)
        simp [indQ, hqS, hk_nm]
    ext q
    have hq := congrFun hdiff q
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at hq
    obtain ⟨r₀, hr₀⟩ := hA_cov q
    have hsum_q : ∑ r ∈ mask, indQ (A r) q = if r₀ ∈ mask then 1 else 0 := by
      have hterm : ∀ r ∈ mask, indQ (A r) q = if r = r₀ then 1 else 0 := fun r _ => by
        by_cases hr : r = r₀
        · subst hr; simp [indQ, hr₀]
        · have hnq : q ∉ A r := by
            intro hqr; exact Finset.disjoint_left.mp (hA_disj r r₀ hr) hqr hr₀
          simp [indQ, hr, hnq]
      rw [Finset.sum_congr rfl hterm]; simp
    rw [hsum_q] at hq
    rw [Finset.mem_biUnion]
    constructor
    · intro hqS
      have hr₀m : r₀ ∈ mask := by
        by_contra hn; simp [indQ, hqS, hn] at hq
      exact ⟨r₀, hr₀m, hr₀⟩
    · rintro ⟨r, hrm, hrq⟩
      have hrr : r = r₀ := by
        by_contra hne; exact Finset.disjoint_left.mp (hA_disj r r₀ hne) hrq hr₀
      subst hrr
      by_contra hqS; simp [indQ, hqS, hrm] at hq
  refine ⟨mask, ?_, ?_, hS_eq⟩
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.biUnion_empty] at hS_eq
    have := (hproper S hSF).1; rw [hS_eq] at this; simp at this
  · intro huniv
    have hS_univ : S = Finset.univ := by
      rw [hS_eq, huniv]; ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hA_cov q
    have := (hproper S hSF).2; rw [hS_univ, Finset.card_univ] at this; omega

end FourAtoms

/-! ### 3. Structure of `V₆^perp` on a 6-Cycle and Complete Proof of `n = 7` -/

section OrderSixN7

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- On a 6-cycle `c : Fin 6 → Q`, orthogonality to the two standard `Φ₆` basis vectors
forces either period 3 or one of the two alternating patterns. -/
lemma v6_perp_cycle_cases (c : Fin 6 → Q) (S : Finset Q)
    (h01 : (if c 0 ∈ S then (1 : ℚ) else 0) + (if c 1 ∈ S then 1 else 0) =
      (if c 3 ∈ S then 1 else 0) + (if c 4 ∈ S then 1 else 0))
    (h12 : (if c 1 ∈ S then (1 : ℚ) else 0) + (if c 2 ∈ S then 1 else 0) =
      (if c 4 ∈ S then 1 else 0) + (if c 5 ∈ S then 1 else 0)) :
    ((c 0 ∈ S ↔ c 3 ∈ S) ∧ (c 1 ∈ S ↔ c 4 ∈ S) ∧ (c 2 ∈ S ↔ c 5 ∈ S)) ∨
    (c 0 ∈ S ∧ c 1 ∉ S ∧ c 2 ∈ S ∧ c 3 ∉ S ∧ c 4 ∈ S ∧ c 5 ∉ S) ∨
    (c 0 ∉ S ∧ c 1 ∈ S ∧ c 2 ∉ S ∧ c 3 ∈ S ∧ c 4 ∉ S ∧ c 5 ∈ S) := by
  by_cases b0 : c 0 ∈ S <;> by_cases b1 : c 1 ∈ S <;> by_cases b2 : c 2 ∈ S <;>
    by_cases b3 : c 3 ∈ S <;> by_cases b4 : c 4 ∈ S <;> by_cases b5 : c 5 ∈ S <;>
    simp only [b0, b1, b2, b3, b4, b5, ↓reduceIte] at h01 h12 <;>
    simp_all <;> norm_num at *

/-- **Complete Unconditional Order-6 Theorem for `n = 7`.** -/
theorem order_six_n7_complete [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hn7 : Fintype.card Q = 7) :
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
      · have hV3_eq : V₃ A a = Vp A a 3 := by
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
        have hV2p3 : V2p A a 3 ≠ ⊥ := by rwa [← hV6_eq]
        obtain ⟨c₀_st, hc_inj⟩ :=
          exists_two_prime_cycle_of_V2p_ne_bot A a 3 Nat.prime_three (by decide) hbij hord hV2p3
        let cyc : Fin 6 → Q := fun i => A.eval c₀_st (List.replicate i.1 a)
        let Cset : Finset Q := Finset.univ.image cyc
        have hC_card : Cset.card = 6 := by
          rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
        have hcompl1 : (Finset.univ \ Cset).card = 1 := by
          have := card_sdiff_univ_add Cset; omega
        obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hcompl1
        have hq₀_notC : q₀ ∉ Cset := by
          have hmem : q₀ ∈ Finset.univ \ Cset := hq₀_eq.symm ▸ Finset.mem_singleton_self q₀
          exact (Finset.mem_sdiff.mp hmem).2
        have hcov7 : ∀ q : Q, q = q₀ ∨ ∃ i : Fin 6, q = cyc i := by
          intro q
          by_cases hqC : q ∈ Cset
          · rcases Finset.mem_image.mp hqC with ⟨i, _, rfl⟩; exact Or.inr ⟨i, rfl⟩
          · left
            have hm : q ∈ Finset.univ \ Cset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqC⟩
            rw [hq₀_eq, Finset.mem_singleton] at hm; exact hm
        have hcyc_step : ∀ i : Fin 6, A.step (cyc i) a = cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by
          intro i
          have h1 : A.step (cyc i) a = A.eval c₀_st (List.replicate (i.1 + 1) a) := by
            dsimp only [cyc]; rw [List.replicate_succ', Aut.eval_append]; rfl
          rw [h1]; dsimp only [cyc]
          by_cases hi : i.1 + 1 = 6
          · rw [hi, Nat.mod_self, hord c₀_st]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
        have hq₀_fix : A.step q₀ a = q₀ := by
          rcases hcov7 (A.step q₀ a) with h | ⟨i, hi⟩
          · exact h
          · exfalso
            let j : Fin 6 := ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
            have hj : A.step (cyc j) a = cyc i := by
              rw [hcyc_step j]; congr 1; apply Fin.ext; dsimp only [j]; omega
            have hEq := hbij.1 (hi.trans hj.symm)
            exact hq₀_notC (hEq ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ j))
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
          intro x hx
          rw [Fin.sum_univ_four]
          simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            List.replicate_zero, R_nil, LinearMap.id_apply]
          norm_num
          have hc : x + R A (List.replicate 3 a) x = 0 := by rw [add_comm]; exact hcube x hx
          rw [← smul_add]; change (1 / 2 : ℚ) • (x + R A (List.replicate 3 a) x) = 0
          rw [hc, smul_zero]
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

        have hext_any : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
            ∃ w : List α, S.card < (A.preimage S w).card := by
          intro S hS1 hSlt
          obtain ⟨w, _, hw⟩ := master_balanced_version_B_span A hsync a hbij J 3 hspan c
            hc_nonneg hc0_pos hc_sum hann_c hS1 (by omega)
          exact ⟨w, hw⟩
        obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ := krylovChain_tsat A hbij J hspan hext_any
        have hext_from_det : ∀ (S : Finset Q) (b : α) (j_star : ℕ) (u : List α),
            b ≠ a → j_star ≤ J →
            (A.preimage S u).card = S.card →
            (A.preimage S (b :: List.replicate j_star a ++ u)).card ≠ S.card →
            (S.card < (A.preimage S (b :: List.replicate j_star a ++ u)).card) ∨
            ((Finset.univ \ S).card < (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card ∧
             S.card < (A.preimage S (b :: List.replicate (j_star + 3) a ++ u)).card) := by
          intro S b j_star u hb hj hu_eq hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right
            refine ⟨?_, ?_⟩
            · have h1 : (A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u)).card +
                  (A.preimage S (b :: List.replicate j_star a ++ u)).card = 7 := by
                have hEq : A.preimage (Finset.univ \ S) (b :: List.replicate j_star a ++ u) =
                    Finset.univ \ A.preimage S (b :: List.replicate j_star a ++ u) := by
                  ext p; simp [Aut.preimage]
                rw [hEq, ← hn7]; exact card_sdiff_univ_add _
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
            1 ≤ S.card ∧ S.card < 7 ∧
            ¬ ∃ w : List α, w.length ≤ 7 + k.1 - 1 ∧ S.card < (A.preimage S w).card)
        have hBad_perp : ∀ k : Fin 3, ∀ S ∈ Bad k,
            indQ S ∈ perpSubspace (krylovChain A a J (3 + k.1 - d₀)) ∧
            indQ S ∈ perpSubspace (lengthSpan A (3 + k.1)) ∧
            Finset.univ \ S ∉ Bad k := by
          intro k S hS
          have hm := (Finset.mem_filter.mp hS).2
          obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
            right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 (by omega))
          have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ 6 := by
            simp; dsimp only [J, d₀] at *; omega
          rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, hgt3⟩
          · exact absurd ⟨b :: List.replicate j_star a ++ u, by omega, hgt⟩ hm.2.2
          · have ht'_ge : (3 + k.1 - d₀) + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate (j_star + 3) a ++ u,
                by simp; dsimp only [J, d₀] at *; omega, hgt3⟩
            have hperpK := ht'_prev (by omega)
            have hperpL := mem_perp_lengthSpan_of_cube_neg A hbij hcube (L := 3 + k.1)
              (by simpa [show (3 + k.1) + 3 = 7 + k.1 - 1 by omega] using hm.2.2)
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
          have hρw : ρ A w ∈ krylovChain A a J (3 + k.1 - d₀) :=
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
          rintro ⟨u, hul, hug⟩
          change u.length ≤ 7 - 1 at hul
          change w.length ≤ k.1 at hw
          apply hm.2.2
          refine ⟨u ++ w, by simp; omega, ?_⟩
          rw [← Aut.preimage_append]; omega
        have hext_bad : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
            ∃ w : List α,
              w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin 3, (if S ∈ Bad k then 1 else 0) ∧
              S.card < (A.preimage S w).card := by
          intro S hS1 hSlt
          by_cases h0 : S ∉ Bad 0
          · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h0
            obtain ⟨w, hl, hg⟩ := h0 hS1 (by omega)
            exact ⟨w, by simp at hl; omega, hg⟩
          · push_neg at h0
            by_cases h1 : S ∉ Bad 1
            · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h1
              obtain ⟨w, hl, hg⟩ := h1 hS1 (by omega)
              have hge1 : 1 ≤ ∑ k : Fin 3, if S ∈ Bad k then 1 else 0 := by
                rw [Fin.sum_univ_three]; simp [h0]; split_ifs <;> omega
              exact ⟨w, by omega, hg⟩
            · push_neg at h1
              by_cases h2 : S ∉ Bad 2
              · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h2
                obtain ⟨w, hl, hg⟩ := h2 hS1 (by omega)
                have hge2 : 2 ≤ ∑ k : Fin 3, if S ∈ Bad k then 1 else 0 := by
                  rw [Fin.sum_univ_three]; simp [h0, h1]
                exact ⟨w, by omega, hg⟩
              · push_neg at h2
                obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
                  right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hS1 hSlt)
                have h3 : ∑ k : Fin 3, (if S ∈ Bad k then 1 else 0) = 3 := by
                  rw [Fin.sum_univ_three]; simp [h0, h1, h2]
                rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, hgt3⟩
                · exact ⟨b :: List.replicate j_star a ++ u, by rw [h3]; simp; dsimp only [J, d₀] at *; omega, hgt⟩
                · exact ⟨b :: List.replicate (j_star + 3) a ++ u, by rw [h3]; simp; dsimp only [J, d₀] at *; omega, hgt3⟩
        have hfinish_of_le5 : (Bad 0).card ≤ 5 →
            ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
          intro h5
          refine cerny_of_bounded_excess_orbit A hsync 2 Bad hmono horbit ?_ hext_bad
          have hle := Finset.card_le_card (Finset.filter_subset (fun X : Finset Q => 2 ≤ X.card) (Bad 0))
          omega

        let M₀ := krylovChain A a J (3 - d₀) ⊔ lengthSpan A 3
        have hBad0_M₀ : ∀ S ∈ Bad 0, indQ S ∈ perpSubspace M₀ := by
          intro S hS x hx
          rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
          have h1 := (hBad_perp 0 S hS).1 x₁ hx₁
          have h2 := (hBad_perp 0 S hS).2.1 x₂ hx₂
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
        have h1_M₀ : (fun _ : Q => (1 : ℚ)) ∈ perpSubspace M₀ := by
          intro x hx
          rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
          have h1 := ones_mem_perpSubspace_krylovChain A a J (3 - d₀) x₁ hx₁
          have h2_any : ∀ x₂ ∈ lengthSpan A 3, ∑ q : Q, x₂ q * 1 = 0 := by
            intro x₂ hx₂
            induction hx₂ using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨w, _, rfl⟩
              have := sum_ρ_subset A w Finset.univ
              rw [Aut.preimage_univ, sub_self] at this
              simpa using this
            | zero => simp
            | add y z _ _ ihy ihz =>
              calc ∑ q : Q, (y + z) q * 1
                  = (∑ q : Q, y q * 1) + (∑ q : Q, z q * 1) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun q _ => ?_
                    simp
                _ = 0 := by rw [ihy, ihz, add_zero]
            | smul r y _ ihy =>
              calc ∑ q : Q, (r • y) q * 1 = r * ∑ q : Q, y q * 1 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp
                _ = 0 := by rw [ihy, mul_zero]
          have h2 := h2_any x₂ hx₂
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
        by_cases hM4 : 4 ≤ Module.finrank ℚ M₀
        · apply hfinish_of_le5
          have hdp : Module.finrank ℚ (perpSubspace M₀) ≤ 3 := by
            have := finrank_perpSubspace_le M₀; omega
          have h3 := card_noncomp_01_le_pow (perpSubspace M₀) (by decide : 1 ≤ 3) hdp h1_M₀ (Bad 0)
            (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
            hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
          omega
        · by_cases hts : t_sat ≤ 3 - d₀
          · apply hfinish_of_le5
            have hemp : Bad 0 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro S hS; have hm := (Finset.mem_filter.mp hS).2
              obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
                right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 (by omega))
              rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, hgt3⟩
              · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u, by simp; dsimp only [J, d₀] at *; omega, hgt⟩
              · exact hm.2.2 ⟨b :: List.replicate (j_star + 3) a ++ u, by simp; dsimp only [J, d₀] at *; omega, hgt3⟩
            rw [hemp]; simp
          · have hM3 : Module.finrank ℚ M₀ = 3 := by
              have hge : 3 ≤ Module.finrank ℚ (krylovChain A a J (3 - d₀)) := by
                have := hgrow (3 - d₀) (by omega); dsimp only [d₀] at *; omega
              have hle := Submodule.finrank_mono (le_sup_left : krylovChain A a J (3 - d₀) ≤ M₀)
              have hle3 : Module.finrank ℚ M₀ ≤ 3 := by omega
              exact le_antisymm hle3 (le_trans hge hle)
            have hdp4 : Module.finrank ℚ (perpSubspace M₀) ≤ 4 := by
              have := finrank_perpSubspace_le M₀; omega
            let P : Fin 3 → Finset Q := fun r => {cyc ⟨r.1, by omega⟩, cyc ⟨r.1 + 3, by omega⟩}
            let W_per3 : Submodule ℚ (Q → ℚ) :=
              { carrier := {f | f (cyc 0) = f (cyc 3) ∧ f (cyc 1) = f (cyc 4) ∧ f (cyc 2) = f (cyc 5)}
                zero_mem' := ⟨rfl, rfl, rfl⟩
                add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
                smul_mem' := fun r _ ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ }
            have hV6_eq_exact : ∀ x : Q → ℚ,
                (x q₀ = 0 ∧ x (cyc 0) + x (cyc 3) = 0 ∧ x (cyc 1) + x (cyc 4) = 0 ∧
                  x (cyc 2) + x (cyc 5) = 0 ∧ x (cyc 0) - x (cyc 1) + x (cyc 2) = 0) →
                x ∈ V₆ A a := by
              let V6_amb : Submodule ℚ (Q → ℚ) :=
                { carrier := {x | x q₀ = 0 ∧ x (cyc 0) + x (cyc 3) = 0 ∧ x (cyc 1) + x (cyc 4) = 0 ∧
                    x (cyc 2) + x (cyc 5) = 0 ∧ x (cyc 0) - x (cyc 1) + x (cyc 2) = 0}
                  zero_mem' := by simp
                  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp; linarith [hx.2.1, hy.2.1],
                    by simp; linarith [hx.2.2.1, hy.2.2.1], by simp; linarith [hx.2.2.2.1, hy.2.2.2.1],
                    by simp; linarith [hx.2.2.2.2, hy.2.2.2.2]⟩
                  smul_mem' := fun r _ hx => ⟨by simp [hx.1], by simp; linear_combination r * hx.2.1,
                    by simp; linear_combination r * hx.2.2.1, by simp; linear_combination r * hx.2.2.2.1,
                    by simp; linear_combination r * hx.2.2.2.2⟩ }
              have hV6_le : V₆ A a ≤ V6_amb := by
                intro x hx
                have h6 : R A (List.replicate 2 a) x - R A [a] x + x = 0 := hx.2
                have h3 : R A (List.replicate 3 a) x + x = 0 := hcube x hx.1
                have hR1 : ∀ q, R A [a] x (A.step q a) = x q := fun q => by
                  simpa [Aut.eval] using R_bij_eval_at A hbij 1 x q
                have hR2 : ∀ q, R A (List.replicate 2 a) x (A.step (A.step q a) a) = x q := fun q => by
                  simpa [Aut.eval] using R_bij_eval_at A hbij 2 x q
                have hR3 : ∀ q, R A (List.replicate 3 a) x (A.eval q (List.replicate 3 a)) = x q :=
                  fun q => R_bij_eval_at A hbij 3 x q
                have hxq0 : x q₀ = 0 := by
                  have hq3 : A.eval q₀ (List.replicate 3 a) = q₀ := by
                    simp [List.replicate_succ, Aut.eval, hq₀_fix]
                  have hr := hR3 q₀; rw [hq3] at hr
                  have e := congrFun h3 q₀; simp only [Pi.add_apply, Pi.zero_apply, hr] at e; linarith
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
                exact ⟨hxq0, hanti_i 0, hanti_i 1, hanti_i 2, hrel⟩
              have hV6_amb_le2 : Module.finrank ℚ V6_amb ≤ 2 := by
                let φ : V6_amb →ₗ[ℚ] (Fin 2 → ℚ) :=
                  { toFun := fun x i => if i.1 = 0 then x.1 (cyc 0) else x.1 (cyc 2)
                    map_add' := fun _ _ => by ext i; fin_cases i <;> simp
                    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
                have hinj : Function.Injective φ := by
                  intro ⟨x, hx⟩ ⟨y, hy⟩ hEq
                  apply Subtype.ext; ext q
                  have h0 : x (cyc 0) = y (cyc 0) := congrFun hEq 0
                  have h2 : x (cyc 2) = y (cyc 2) := congrFun hEq 1
                  rcases hcov7 q with rfl | ⟨i, rfl⟩
                  · change x q = y q; rw [hx.1, hy.1]
                  · fin_cases i
                    · exact h0
                    · have h1 : x (cyc 1) = y (cyc 1) := by
                        linarith [hx.2.2.2.2, hy.2.2.2.2]
                      exact h1
                    · exact h2
                    · change x (cyc 3) = y (cyc 3); linarith [hx.2.1, hy.2.1]
                    · have h1 : x (cyc 1) = y (cyc 1) := by
                        linarith [hx.2.2.2.2, hy.2.2.2.2]
                      change x (cyc 4) = y (cyc 4)
                      linarith [hx.2.2.1, hy.2.2.1, h1]
                    · change x (cyc 5) = y (cyc 5); linarith [hx.2.2.2.1, hy.2.2.2.1]
                calc Module.finrank ℚ V6_amb = Module.finrank ℚ (LinearMap.range φ) :=
                      (LinearMap.finrank_range_of_inj hinj).symm
                  _ ≤ Module.finrank ℚ (Fin 2 → ℚ) := Submodule.finrank_le _
                  _ = 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
              have hle_dim := Submodule.finrank_mono hV6_le
              have hfr_eq : Module.finrank ℚ (V₆ A a) = 2 := by omega
              have hamb_eq : Module.finrank ℚ V6_amb = 2 := by omega
              have hEqV6 : V₆ A a = V6_amb :=
                Submodule.eq_of_le_of_finrank_eq hV6_le (by omega)
              intro x hx; rw [hEqV6]; exact hx
            have hBad0_v6 : ∀ S ∈ Bad 0,
                indQ S ∈ W_per3 ∨
                (cyc 0 ∈ S ∧ cyc 1 ∉ S ∧ cyc 2 ∈ S ∧ cyc 3 ∉ S ∧ cyc 4 ∈ S ∧ cyc 5 ∉ S) ∨
                (cyc 0 ∉ S ∧ cyc 1 ∈ S ∧ cyc 2 ∉ S ∧ cyc 3 ∈ S ∧ cyc 4 ∉ S ∧ cyc 5 ∈ S) := by
              intro S hS
              have hperp : ∀ x ∈ V₆ A a, ∑ q : Q, x q * indQ S q = 0 := fun x hx => by
                apply hBad0_M₀ S hS x
                have hxK0 : x ∈ krylovChain A a J 0 := by rw [krylovChain_zero_eq A a J hspan]; exact hx.1
                exact Submodule.mem_sup_left (krylovChain_mono A a J (Nat.zero_le _) hxK0)
              let b1 : Q → ℚ := fun q =>
                if q = cyc 0 ∨ q = cyc 1 then 1 else if q = cyc 3 ∨ q = cyc 4 then -1 else 0
              let b2 : Q → ℚ := fun q =>
                if q = cyc 1 ∨ q = cyc 2 then 1 else if q = cyc 4 ∨ q = cyc 5 then -1 else 0
              have hc_ne : ∀ i j : Fin 6, i ≠ j → cyc i ≠ cyc j := fun i j h hEq => h (hc_inj hEq)
              have hq0_ne : ∀ i : Fin 6, q₀ ≠ cyc i := fun i h =>
                hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ i))
              have hb1_mem : b1 ∈ V₆ A a := hV6_eq_exact b1 (by
                refine ⟨by simp [b1, hq0_ne], by simp [b1, hc_ne], by simp [b1, hc_ne],
                  by simp [b1, hc_ne], by simp [b1, hc_ne]⟩)
              have hb2_mem : b2 ∈ V₆ A a := hV6_eq_exact b2 (by
                refine ⟨by simp [b2, hq0_ne], by simp [b2, hc_ne], by simp [b2, hc_ne],
                  by simp [b2, hc_ne], by simp [b2, hc_ne]⟩)
              have hsum_all : ∀ f : Q → ℚ, ∑ q : Q, f q = f q₀ + ∑ i : Fin 6, f (cyc i) := by
                intro f
                have hdisj : Disjoint ({q₀} : Finset Q) Cset := Finset.disjoint_singleton_left.mpr hq₀_notC
                have hunion : ({q₀} : Finset Q) ∪ Cset = Finset.univ := by
                  ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
                  rcases hcov7 q with rfl | ⟨i, rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Finset.mem_image_of_mem cyc (Finset.mem_univ i))
                rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton,
                  Finset.sum_image (fun i _ j _ h => hc_inj h)]
              have e1 := hperp b1 hb1_mem
              have e2 := hperp b2 hb2_mem
              rw [hsum_all, Fin.sum_univ_six] at e1 e2
              have hcyc_inj : Function.Injective cyc := hc_inj
              have hcyc_eq : ∀ i j : Fin 6, cyc i = cyc j ↔ i = j :=
                fun i j => ⟨fun h => hcyc_inj h, fun h => congrArg cyc h⟩
              simp [b1, b2, hq0_ne, hcyc_eq, indQ] at e1 e2
              have h01 : (if cyc 0 ∈ S then (1 : ℚ) else 0) + (if cyc 1 ∈ S then 1 else 0) =
                  (if cyc 3 ∈ S then 1 else 0) + (if cyc 4 ∈ S then 1 else 0) := by
                split_ifs at e1 e2 ⊢ <;> linarith
              have h12 : (if cyc 1 ∈ S then (1 : ℚ) else 0) + (if cyc 2 ∈ S then 1 else 0) =
                  (if cyc 4 ∈ S then 1 else 0) + (if cyc 5 ∈ S then 1 else 0) := by
                split_ifs at e1 e2 ⊢ <;> linarith
              rcases v6_perp_cycle_cases cyc S h01 h12 with hper | halt1 | halt2
              · left; refine ⟨?_, ?_, ?_⟩
                · by_cases h0 : cyc 0 ∈ S <;> by_cases h3 : cyc 3 ∈ S <;>
                    simp_all [indQ]
                · by_cases h1 : cyc 1 ∈ S <;> by_cases h4 : cyc 4 ∈ S <;>
                    simp_all [indQ]
                · by_cases h2 : cyc 2 ∈ S <;> by_cases h5 : cyc 5 ∈ S <;>
                    simp_all [indQ]
              · right; left; exact halt1
              · right; right; exact halt2

            by_cases hle_per : perpSubspace M₀ ≤ W_per3
            · have hBad0_per : ∀ S ∈ Bad 0, indQ S ∈ W_per3 := fun S hS => hle_per (hBad0_M₀ S hS)
              by_cases hle5 : (Bad 0).card ≤ 5
              · exact hfinish_of_le5 hle5
              · have hWper_dim : Module.finrank ℚ W_per3 ≤ 4 := by
                  let φ : W_per3 →ₗ[ℚ] (Fin 4 → ℚ) :=
                    { toFun := fun f i => if i.1 = 0 then f.1 q₀ else if i.1 = 1 then f.1 (cyc 0)
                        else if i.1 = 2 then f.1 (cyc 1) else f.1 (cyc 2)
                      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
                      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
                  have hinj : Function.Injective φ := by
                    intro ⟨f, hf⟩ ⟨g, hg⟩ hEq
                    apply Subtype.ext; ext q
                    have hq : f q₀ = g q₀ := congrFun hEq 0
                    have h0 : f (cyc 0) = g (cyc 0) := congrFun hEq 1
                    have h1 : f (cyc 1) = g (cyc 1) := congrFun hEq 2
                    have h2 : f (cyc 2) = g (cyc 2) := congrFun hEq 3
                    rcases hcov7 q with rfl | ⟨i, rfl⟩
                    · change f q = g q; exact hq
                    · fin_cases i
                      · exact h0
                      · exact h1
                      · exact h2
                      · change f (cyc 3) = g (cyc 3); rw [← hf.1, ← hg.1, h0]
                      · change f (cyc 4) = g (cyc 4); rw [← hf.2.1, ← hg.2.1, h1]
                      · change f (cyc 5) = g (cyc 5); rw [← hf.2.2, ← hg.2.2, h2]
                  calc Module.finrank ℚ W_per3 = Module.finrank ℚ (LinearMap.range φ) :=
                        (LinearMap.finrank_range_of_inj hinj).symm
                    _ ≤ Module.finrank ℚ (Fin 4 → ℚ) := Submodule.finrank_le _
                    _ = 4 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
                have hperp_dim4 : Module.finrank ℚ (perpSubspace M₀) = 4 := by
                  by_contra hne4
                  have hle3 : Module.finrank ℚ (perpSubspace M₀) ≤ 3 := by omega
                  have h3 := card_noncomp_01_le_pow (perpSubspace M₀) (by decide : 1 ≤ 3) hle3 h1_M₀ (Bad 0)
                    (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
                    hBad0_M₀ (fun S hS => (hBad_perp 0 S hS).2.2)
                  omega
                have hle_dim := Submodule.finrank_mono hle_per
                have hperp_eq_per : perpSubspace M₀ = W_per3 :=
                  Submodule.eq_of_le_of_finrank_eq hle_per (by omega)
                have hex_w4 : ∃ w : List α, w.length ≤ 4 ∧
                    ∃ S ∈ W_per3, ∑ q : Q, ρ A w q * S q ≠ 0 := by
                  by_contra hall; push_neg at hall
                  have hL4_le : lengthSpan A 4 ≤ M₀ := by
                    rw [lengthSpan, Submodule.span_le]
                    rintro _ ⟨w, hw, rfl⟩
                    have hpp : perpSubspace (perpSubspace M₀) = M₀ := by
                      have hle : M₀ ≤ perpSubspace (perpSubspace M₀) := fun x hx f hf => by
                        have h0 := hf x hx
                        calc ∑ q : Q, f q * x q = ∑ q : Q, x q * f q :=
                              Finset.sum_congr rfl fun q _ => mul_comm _ _
                          _ = 0 := h0
                      apply (Submodule.eq_of_le_of_finrank_eq hle _).symm
                      have h1 := finrank_perpSubspace_le (perpSubspace M₀)
                      have h2 := Submodule.finrank_mono hle
                      omega
                    rw [← hpp]; intro f hf
                    have := hall w hw f (hperp_eq_per ▸ hf)
                    calc ∑ q : Q, f q * ρ A w q = ∑ q : Q, ρ A w q * f q :=
                          Finset.sum_congr rfl fun q _ => mul_comm _ _
                      _ = 0 := this
                  have hK_le : krylovChain A a J (4 - d₀) ≤ M₀ := by
                    rw [krylovChain, Submodule.span_le]
                    rintro _ ⟨b, j, u, _, hj, hu, rfl⟩
                    exact hL4_le (Submodule.subset_span ⟨b :: List.replicate j a ++ u,
                      by simp; dsimp only [J, d₀] at *; omega, rfl⟩)
                  have hgrow4 := hgrow (4 - d₀) (by
                    by_contra hlt
                    have hteq : t_sat = 3 - d₀ := by omega
                    exact hts (le_of_eq hteq))
                  have hle3 := Submodule.finrank_mono hK_le
                  dsimp only [d₀] at hgrow4 hle3; omega
                obtain ⟨w, hw_len, S_w, hS_w, hne_w⟩ := hex_w4
                let z : ℚ := ρ A w q₀
                let x : Fin 3 → ℚ := fun r => ρ A w (cyc ⟨r.1, by omega⟩) + ρ A w (cyc ⟨r.1 + 3, by omega⟩)
                have htot0 : z + x 0 + x 1 + x 2 = 0 := by
                  have h0 := sum_ρ_subset A w Finset.univ
                  rw [Aut.preimage_univ, sub_self] at h0
                  have hdisj : Disjoint ({q₀} : Finset Q) Cset := Finset.disjoint_singleton_left.mpr hq₀_notC
                  have hunion : ({q₀} : Finset Q) ∪ Cset = Finset.univ := by
                    ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
                    rcases hcov7 q with rfl | ⟨i, rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Finset.mem_image_of_mem cyc (Finset.mem_univ i))
                  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton,
                    Finset.sum_image (fun i _ j _ h => hc_inj h), Fin.sum_univ_six] at h0
                  dsimp only [z, x, cyc] at h0 ⊢
                  norm_num at h0 ⊢
                  ring_nf at h0 ⊢
                  exact h0
                have hnotall0 : z ≠ 0 ∨ x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
                  by_contra h0; push_neg at h0
                  apply hne_w
                  have hdisj : Disjoint ({q₀} : Finset Q) Cset := Finset.disjoint_singleton_left.mpr hq₀_notC
                  have hunion : ({q₀} : Finset Q) ∪ Cset = Finset.univ := by
                    ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
                    rcases hcov7 q with rfl | ⟨i, rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Finset.mem_image_of_mem cyc (Finset.mem_univ i))
                  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton,
                    Finset.sum_image (fun i _ j _ h => hc_inj h), Fin.sum_univ_six]
                  rcases hS_w with ⟨h03, h14, h25⟩
                  rw [← h03, ← h14, ← h25]
                  have hz0 : ρ A w q₀ = 0 := h0.1
                  have hx0 : ρ A w (cyc 0) + ρ A w (cyc 3) = 0 := h0.2.1
                  have hx1 : ρ A w (cyc 1) + ρ A w (cyc 4) = 0 := h0.2.2.1
                  have hx2 : ρ A w (cyc 2) + ρ A w (cyc 5) = 0 := h0.2.2.2
                  linear_combination hz0 * S_w q₀ + hx0 * S_w (cyc 0) + hx1 * S_w (cyc 1) + hx2 * S_w (cyc 2)

                have hBad0_shift_le : ∀ S ∈ Bad 0, ∀ k : Fin 3,
                    (if q₀ ∈ S then z else 0) +
                    (if cyc 0 ∈ S then x ⟨(3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0) +
                    (if cyc 1 ∈ S then x ⟨(4 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0) +
                    (if cyc 2 ∈ S then x ⟨(5 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0) ≤ 0 := by
                  intro S hS k
                  have hm := (Finset.mem_filter.mp hS).2
                  have hle_card : (A.preimage S (w ++ List.replicate k.1 a)).card ≤ S.card := by
                    by_contra hgt; exact hm.2.2 ⟨w ++ List.replicate k.1 a, by simp; omega, by omega⟩
                  have hsum_le : ∑ q ∈ S, ρ A (w ++ List.replicate k.1 a) q ≤ 0 := by
                    rw [sum_ρ_subset]; linarith [Nat.cast_le (α := ℚ).mpr hle_card]
                  have hρ_eq : ρ A (w ++ List.replicate k.1 a) = R A (List.replicate k.1 a) (ρ A w) :=
                    (ρ_append_replicate_a A hbij w k.1).symm
                  rw [hρ_eq] at hsum_le
                  have hperS := hBad0_per S hS
                  have h03 : cyc 0 ∈ S ↔ cyc 3 ∈ S := by
                    have := hperS.1; by_cases a1 : cyc 0 ∈ S <;> by_cases a2 : cyc 3 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  have h14 : cyc 1 ∈ S ↔ cyc 4 ∈ S := by
                    have := hperS.2.1; by_cases a1 : cyc 1 ∈ S <;> by_cases a2 : cyc 4 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  have h25 : cyc 2 ∈ S ↔ cyc 5 ∈ S := by
                    have := hperS.2.2; by_cases a1 : cyc 2 ∈ S <;> by_cases a2 : cyc 5 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  have hsum_S : ∑ q ∈ S, R A (List.replicate k.1 a) (ρ A w) q =
                      ∑ q : Q, if q ∈ S then R A (List.replicate k.1 a) (ρ A w) q else 0 := by
                    rw [← Finset.sum_filter]; congr 1; ext q; simp
                  have hdisj : Disjoint ({q₀} : Finset Q) Cset := Finset.disjoint_singleton_left.mpr hq₀_notC
                  have hunion : ({q₀} : Finset Q) ∪ Cset = Finset.univ := by
                    ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
                    rcases hcov7 q with rfl | ⟨i, rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Finset.mem_image_of_mem cyc (Finset.mem_univ i))
                  have hsum_le_orig := hsum_le
                  rw [hsum_S, ← hunion, Finset.sum_union hdisj, Finset.sum_singleton,
                    Finset.sum_image (fun i _ j _ h => hc_inj h), Fin.sum_univ_six] at hsum_le
                  have hRq0 : R A (List.replicate k.1 a) (ρ A w) q₀ = z := by
                    have hfix : A.eval q₀ (List.replicate k.1 a) = q₀ := by
                      induction k.1 with
                      | zero => rfl
                      | succ m ih => rw [List.replicate_succ', Aut.eval_append, ih]; exact hq₀_fix
                    have := R_bij_eval_at A hbij k.1 (ρ A w) q₀; rwa [hfix] at this
                  have hRcyc : ∀ i : Fin 6, R A (List.replicate k.1 a) (ρ A w) (cyc i) =
                      ρ A w (cyc ⟨(i.1 + 6 - k.1) % 6, Nat.mod_lt _ (by decide)⟩) := by
                    intro i
                    let j : Fin 6 := ⟨(i.1 + 6 - k.1) % 6, Nat.mod_lt _ (by decide)⟩
                    have hev : A.eval (cyc j) (List.replicate k.1 a) = cyc i := by
                      dsimp only [cyc, j]; rw [← Aut.eval_append, ← List.replicate_add]
                      have hmod : (i.1 + 6 - k.1) % 6 + k.1 = i.1 ∨ (i.1 + 6 - k.1) % 6 + k.1 = i.1 + 6 := by
                        have := i.2; have := k.2; omega
                      rcases hmod with h | h
                      · rw [h]
                      · rw [h, add_comm, List.replicate_add, Aut.eval_append, hord c₀_st]
                    have := R_bij_eval_at A hbij k.1 (ρ A w) (cyc j); rwa [hev] at this
                  have hsum_formula : ∑ q ∈ S, R A (List.replicate k.1 a) (ρ A w) q =
                      (if q₀ ∈ S then z else 0) +
                        ∑ r : Fin 3, if cyc ⟨r.1, by omega⟩ ∈ S then
                          x ⟨(r.1 + 3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
                    let t : Fin 6 → ℚ := fun i =>
                      if cyc i ∈ S then ρ A w (cyc ⟨(i.1 + 6 - k.1) % 6, Nat.mod_lt _ (by decide)⟩) else 0
                    have hpair : ∀ r : Fin 3,
                        t ⟨r.1, by omega⟩ + t ⟨r.1 + 3, by omega⟩ =
                          if cyc ⟨r.1, by omega⟩ ∈ S then
                            x ⟨(r.1 + 3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
                      intro r
                      by_cases hr : cyc ⟨r.1, by omega⟩ ∈ S
                      · have hr3 : cyc ⟨r.1 + 3, by omega⟩ ∈ S := by
                          fin_cases r
                          · simpa [h03] using hr
                          · simpa [h14] using hr
                          · simpa [h25] using hr
                        simp only [t, hr, hr3, ↓reduceIte]
                        let j : Fin 3 := ⟨(r.1 + 3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩
                        fin_cases r <;> fin_cases k <;> simp [j, x] <;> ring
                      · have hr3 : cyc ⟨r.1 + 3, by omega⟩ ∉ S := by
                          fin_cases r
                          · simpa [h03] using hr
                          · simpa [h14] using hr
                          · simpa [h25] using hr
                        simp [t, hr, hr3]
                    rw [hsum_S, ← hunion, Finset.sum_union hdisj, Finset.sum_singleton,
                      Finset.sum_image (fun i _ j _ h => hc_inj h), hRq0]
                    rw [Fin.sum_univ_six]
                    have hc0 : A.eval c₀_st (List.replicate 0 a) = cyc 0 := rfl
                    have hc1 : A.eval c₀_st (List.replicate 1 a) = cyc 1 := rfl
                    have hc2 : A.eval c₀_st (List.replicate 2 a) = cyc 2 := rfl
                    have hc3 : A.eval c₀_st (List.replicate 3 a) = cyc 3 := rfl
                    have hc4 : A.eval c₀_st (List.replicate 4 a) = cyc 4 := rfl
                    have hc5 : A.eval c₀_st (List.replicate 5 a) = cyc 5 := rfl
                    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
                      show ((3 : Fin 6) : ℕ) = 3 from rfl,
                      show ((4 : Fin 6) : ℕ) = 4 from rfl,
                      show ((5 : Fin 6) : ℕ) = 5 from rfl]
                    rw [hc0, hc1, hc2, hc3, hc4, hc5]
                    simp_rw [hRcyc]
                    have hp0 : t 0 + t 3 =
                        if cyc 0 ∈ S then x ⟨(3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
                      simpa using hpair 0
                    have hp1 : t 1 + t 4 =
                        if cyc 1 ∈ S then x ⟨(4 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
                      simpa using hpair 1
                    have hp2 : t 2 + t 5 =
                        if cyc 2 ∈ S then x ⟨(5 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
                      simpa using hpair 2
                    rw [Fin.sum_univ_three]
                    calc
                      _ = (if q₀ ∈ S then z else 0) +
                          ((t 0 + t 3) + (t 1 + t 4) + (t 2 + t 5)) := by
                            dsimp only [t]; ac_rfl
                      _ = _ := by
                        rw [hp0, hp1, hp2]
                        norm_num [Fin.sum_univ_three, add_assoc]
                  rw [hsum_formula] at hsum_le_orig
                  convert hsum_le_orig using 1 <;>
                    norm_num [Fin.sum_univ_three, add_assoc]
                have h_card_S : ∀ S ∈ Bad 0,
                    S.card = (if q₀ ∈ S then 1 else 0) + (if cyc 0 ∈ S then 2 else 0) +
                      (if cyc 1 ∈ S then 2 else 0) + (if cyc 2 ∈ S then 2 else 0) := by
                  intro S hS
                  have hperS := hBad0_per S hS
                  have h03 : cyc 0 ∈ S ↔ cyc 3 ∈ S := by
                    have := hperS.1; by_cases a1 : cyc 0 ∈ S <;> by_cases a2 : cyc 3 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  have h14 : cyc 1 ∈ S ↔ cyc 4 ∈ S := by
                    have := hperS.2.1; by_cases a1 : cyc 1 ∈ S <;> by_cases a2 : cyc 4 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  have h25 : cyc 2 ∈ S ↔ cyc 5 ∈ S := by
                    have := hperS.2.2; by_cases a1 : cyc 2 ∈ S <;> by_cases a2 : cyc 5 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                  let mask : Finset (Fin 3) :=
                    (if cyc 0 ∈ S then {0} else ∅) ∪
                    (if cyc 1 ∈ S then {1} else ∅) ∪
                    (if cyc 2 ∈ S then {2} else ∅)
                  have hmask_card : mask.card =
                      (if cyc 0 ∈ S then 1 else 0) + (if cyc 1 ∈ S then 1 else 0) +
                        (if cyc 2 ∈ S then 1 else 0) := by
                    by_cases b0 : cyc 0 ∈ S <;> by_cases b1 : cyc 1 ∈ S <;>
                      by_cases b2 : cyc 2 ∈ S <;> simp [mask, b0, b1, b2]
                  have hP_card : ∀ r : Fin 3, (P r).card = 2 := by
                    intro r
                    exact Finset.card_pair (fun h => by
                      have hv := congrArg Fin.val (hc_inj h)
                      dsimp at hv
                      omega)
                  have hP_disj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint P := by
                    intro r _ t _ hrt
                    change Disjoint (P r) (P t)
                    rw [Finset.disjoint_left]
                    intro q hqr hqt
                    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqr hqt
                    rcases hqr with hqr | hqr <;> rcases hqt with hqt | hqt
                    · have heq := hc_inj (hqr.symm.trans hqt)
                      have hv := congrArg Fin.val heq
                      exact hrt (Fin.ext hv)
                    · have heq := hc_inj (hqr.symm.trans hqt)
                      have hv := congrArg Fin.val heq
                      dsimp at hv
                      omega
                    · have heq := hc_inj (hqr.symm.trans hqt)
                      have hv := congrArg Fin.val heq
                      dsimp at hv
                      omega
                    · apply hrt
                      apply Fin.ext
                      have hv := congrArg Fin.val (hc_inj (hqr.symm.trans hqt))
                      dsimp at hv
                      omega
                  have hq0_not_bi : q₀ ∉ mask.biUnion P := by
                    intro hq
                    rcases Finset.mem_biUnion.mp hq with ⟨r, _, hr⟩
                    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with hr | hr
                    · exact hq₀_notC (hr ▸ Finset.mem_image_of_mem cyc
                        (Finset.mem_univ (⟨r.1, by omega⟩ : Fin 6)))
                    · exact hq₀_notC (hr ▸ Finset.mem_image_of_mem cyc
                        (Finset.mem_univ (⟨r.1 + 3, by omega⟩ : Fin 6)))
                  have hcyc_eq_iff : ∀ i j : Fin 6, cyc i = cyc j ↔ i = j :=
                    fun i j => ⟨fun h => hc_inj h, fun h => congrArg cyc h⟩
                  have hq0_ne_cyc : ∀ i : Fin 6, q₀ ≠ cyc i := by
                    intro i h
                    exact hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ i))
                  have hcyc_ne_q0 : ∀ i : Fin 6, cyc i ≠ q₀ :=
                    fun i h => hq0_ne_cyc i h.symm
                  have hmask_mem : ∀ r : Fin 3, r ∈ mask ↔ cyc ⟨r.1, by omega⟩ ∈ S := by
                    intro r
                    fin_cases r <;> simp [mask] <;> try split_ifs <;> simp <;> assumption
                  have hmemP : ∀ r : Fin 3,
                      cyc ⟨r.1, by omega⟩ ∈ S ↔ cyc ⟨r.1 + 3, by omega⟩ ∈ S := by
                    intro r
                    fin_cases r
                    · exact h03
                    · exact h14
                    · exact h25
                  have hbi_iff : ∀ r : Fin 3,
                      cyc ⟨r.1, by omega⟩ ∈ mask.biUnion P ↔ cyc ⟨r.1, by omega⟩ ∈ S := by
                    intro r
                    constructor
                    · intro h
                      rcases Finset.mem_biUnion.mp h with ⟨t, ht, hqt⟩
                      have htS : cyc ⟨t.1, by omega⟩ ∈ S := (hmask_mem t).mp ht
                      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqt
                      rcases hqt with hqt | hqt
                      · have heq := ( hcyc_eq_iff _ _).mp hqt
                        have hrt : r = t := by
                          apply Fin.ext
                          simpa using Fin.ext_iff.mp heq
                        simpa [hrt] using htS
                      · have heq := ( hcyc_eq_iff _ _).mp hqt
                        have hv := congrArg Fin.val heq
                        dsimp at hv
                        omega
                    · intro hr
                      exact Finset.mem_biUnion.mpr ⟨r, (hmask_mem r).mpr hr, by simp [P]⟩
                  have hpair_bi : ∀ r : Fin 3,
                      cyc ⟨r.1 + 3, by omega⟩ ∈ mask.biUnion P ↔
                        cyc ⟨r.1, by omega⟩ ∈ mask.biUnion P := by
                    intro r
                    constructor
                    · intro h
                      rcases Finset.mem_biUnion.mp h with ⟨t, ht, hqt⟩
                      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqt
                      rcases hqt with hqt | hqt
                      · have hv := congrArg Fin.val (hc_inj hqt)
                        dsimp at hv
                        omega
                      · have hrt : t = r := by
                          apply Fin.ext
                          have hv := congrArg Fin.val (hc_inj hqt)
                          dsimp at hv
                          omega
                        subst t
                        exact Finset.mem_biUnion.mpr ⟨r, ht, by simp [P]⟩
                    · intro h
                      rcases Finset.mem_biUnion.mp h with ⟨t, ht, hqt⟩
                      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqt
                      rcases hqt with hqt | hqt
                      · have hrt : t = r := by
                          apply Fin.ext
                          have hv := congrArg Fin.val (hc_inj hqt)
                          dsimp at hv
                          omega
                        subst t
                        exact Finset.mem_biUnion.mpr ⟨r, ht, by simp [P]⟩
                      · have hv := congrArg Fin.val (hc_inj hqt)
                        dsimp at hv
                        omega
                  have hcycle_mem : ∀ i : Fin 6,
                      cyc i ∈ S ↔ cyc i ∈ mask.biUnion P := by
                    intro i
                    let r : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
                    have hi_cases : i = (⟨r.1, by have := r.2; omega⟩ : Fin 6) ∨
                        i = ⟨r.1 + 3, by have := r.2; omega⟩ := by
                      have hdecomp := Nat.mod_add_div i.1 3
                      have hdiv : i.1 / 3 = 0 ∨ i.1 / 3 = 1 := by omega
                      rcases hdiv with hd | hd
                      · left; apply Fin.ext; dsimp only [r]; omega
                      · right; apply Fin.ext; dsimp only [r]; omega
                    rcases hi_cases with heq | heq
                    · rw [heq]; exact (hbi_iff r).symm
                    · rw [heq]
                      exact (hmemP r).symm.trans ((hbi_iff r).symm.trans (hpair_bi r).symm)
                  have hS_eq : S = (if q₀ ∈ S then {q₀} else ∅) ∪ mask.biUnion P := by
                    ext q
                    rcases hcov7 q with hq | ⟨i, hi⟩
                    · subst q
                      by_cases hqS : q₀ ∈ S <;> simp [hqS, hq0_not_bi, hq0_ne_cyc, hcyc_ne_q0]
                    · subst q
                      rw [hcycle_mem i]
                      by_cases hqS : q₀ ∈ S <;> simp [hqS, hcyc_ne_q0]
                  have hdisj_q : Disjoint (if q₀ ∈ S then {q₀} else ∅) (mask.biUnion P) := by
                    by_cases hq : q₀ ∈ S <;>
                      simp [hq, Finset.disjoint_singleton_left, hq0_not_bi]
                  have hP_disj_mask : ((mask : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint P := by
                    intro i hi j hj hij
                    exact hP_disj (x := i) (y := j)
                      (Finset.mem_univ i) (Finset.mem_univ j) hij
                  have hcard_bi : (mask.biUnion P).card = 2 * mask.card := by
                    rw [Finset.card_biUnion hP_disj_mask]
                    calc ∑ r ∈ mask, (P r).card = ∑ _r ∈ mask, 2 :=
                    Finset.sum_congr rfl fun r _ => hP_card r
                      _ = 2 * mask.card := by
                        simp [Finset.sum_const, smul_eq_mul]
                        omega
                  conv_lhs => rw [hS_eq]
                  rw [Finset.card_union_of_disjoint hdisj_q, hcard_bi, hmask_card]
                  by_cases hq : q₀ ∈ S <;> by_cases h0 : cyc 0 ∈ S <;>
                    by_cases h1 : cyc 1 ∈ S <;> by_cases h2 : cyc 2 ∈ S <;>
                    simp only [hq, h0, h1, h2, ↓reduceIte, zero_add,
                      Finset.card_singleton, Finset.card_empty] <;> ring
                have hpure : (0 < z ∧ x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ x 2 ≤ 0) ∨
                    (z < 0 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) := by
                  by_contra hnp
                  let tup : Finset Q → Bool × Bool × Bool × Bool :=
                    fun S => (decide (q₀ ∈ S), decide (cyc 0 ∈ S), decide (cyc 1 ∈ S), decide (cyc 2 ∈ S))
                  have htup_inj : Set.InjOn tup (Bad 0 : Set (Finset Q)) := by
                    intro S₁ hS₁ S₂ hS₂ hEq
                    have hq : q₀ ∈ S₁ ↔ q₀ ∈ S₂ := by simpa [tup] using congrArg Prod.fst hEq
                    have h0 : cyc 0 ∈ S₁ ↔ cyc 0 ∈ S₂ := by simpa [tup] using congrArg (fun t => t.2.1) hEq
                    have h1' : cyc 1 ∈ S₁ ↔ cyc 1 ∈ S₂ := by simpa [tup] using congrArg (fun t => t.2.2.1) hEq
                    have h2' : cyc 2 ∈ S₁ ↔ cyc 2 ∈ S₂ := by simpa [tup] using congrArg (fun t => t.2.2.2) hEq
                    have ha : ∀ {S}, S ∈ Bad 0 → (cyc 0 ∈ S ↔ cyc 3 ∈ S) ∧ (cyc 1 ∈ S ↔ cyc 4 ∈ S) ∧ (cyc 2 ∈ S ↔ cyc 5 ∈ S) := fun {S} hS => by
                      have hp := hBad0_per _ hS
                      refine ⟨?_, ?_, ?_⟩
                      · have := hp.1; by_cases a1 : cyc 0 ∈ S <;> by_cases a2 : cyc 3 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                      · have := hp.2.1; by_cases a1 : cyc 1 ∈ S <;> by_cases a2 : cyc 4 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                      · have := hp.2.2; by_cases a1 : cyc 2 ∈ S <;> by_cases a2 : cyc 5 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                    ext q; rcases hcov7 q with rfl | ⟨i, rfl⟩
                    · exact hq
                    · fin_cases i
                      · exact h0
                      · exact h1'
                      · exact h2'
                      · change cyc 3 ∈ S₁ ↔ cyc 3 ∈ S₂
                        simpa only [(ha hS₁).1, (ha hS₂).1] using h0
                      · change cyc 4 ∈ S₁ ↔ cyc 4 ∈ S₂
                        simpa only [(ha hS₁).2.1, (ha hS₂).2.1] using h1'
                      · change cyc 5 ∈ S₁ ↔ cyc 5 ∈ S₂
                        simpa only [(ha hS₁).2.2, (ha hS₂).2.2] using h2'
                  have hsub4 : (Bad 0).image tup ⊆
                      if 0 < z then {(false, true, true, false), (false, true, false, true),
                        (false, false, true, true), (false, true, true, true)}
                      else if z < 0 then {(true, false, false, false), (true, true, false, false),
                        (true, false, true, false), (true, false, false, true)}
                      else {(true, false, false, false), (false, true, true, true)} := by
                    intro t ht; rcases Finset.mem_image.mp ht with ⟨S, hS, rfl⟩
                    have h0 := hBad0_shift_le S hS 0
                    have h1 := hBad0_shift_le S hS 1
                    have h2 := hBad0_shift_le S hS 2
                    have hm := (Finset.mem_filter.mp hS).2
                    have hm7 : S.card < 7 := hm.2.1
                    have hcardne : S.card ≠ 7 := Nat.ne_of_lt hm7
                    have hcs := h_card_S S hS
                    norm_num [Fin.sum_univ_three, add_assoc] at h0 h1 h2
                    by_cases hzp : 0 < z
                    · simp only [hzp, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, tup]
                      have hpos_x : 0 < x 0 ∨ 0 < x 1 ∨ 0 < x 2 := by
                        by_contra hall; push_neg at hall
                        exact hnp (Or.inl ⟨hzp, hall.1, hall.2.1, hall.2.2⟩)
                      by_cases bq : q₀ ∈ S <;> by_cases b0 : cyc 0 ∈ S <;>
                        by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                        simp only [bq, b0, b1, b2, ↓reduceIte] at h0 h1 h2 hcs ⊢ <;>
                          (try omega) <;> (try simp) <;>
                          (exfalso; rcases hpos_x with h | h | h <;> linarith [htot0])
                    · by_cases hzn : z < 0
                      · simp only [hzp, hzn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, tup]
                        have hneg_x : x 0 < 0 ∨ x 1 < 0 ∨ x 2 < 0 := by
                          by_contra hall; push_neg at hall
                          exact hnp (Or.inr ⟨hzn, hall.1, hall.2.1, hall.2.2⟩)
                        by_cases bq : q₀ ∈ S <;> by_cases b0 : cyc 0 ∈ S <;>
                          by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                          simp only [bq, b0, b1, b2, ↓reduceIte] at h0 h1 h2 hcs ⊢ <;>
                            (try omega) <;> (try simp) <;>
                              (exfalso; rcases hneg_x with h | h | h <;> linarith [htot0])
                      · have hz0 : z = 0 := by linarith
                        simp only [hzp, hzn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, tup]
                        have hne_x : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
                          rcases hnotall0 with h | h | h | h
                          · exact absurd hz0 h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr h)
                        by_cases bq : q₀ ∈ S <;> by_cases b0 : cyc 0 ∈ S <;>
                          by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                          simp only [bq, b0, b1, b2, ↓reduceIte] at h0 h1 h2 hcs ⊢ <;>
                            (try omega) <;> (try simp) <;>
                              (exfalso; rcases hne_x with h | h | h <;>
                                rcases lt_or_gt_of_ne h with h' | h' <;> linarith [htot0])
                  have hc4 : (Bad 0).card ≤ 4 := by
                    rw [← Finset.card_image_of_injOn htup_inj]
                    refine le_trans (Finset.card_le_card hsub4) ?_
                    split_ifs <;> decide
                  omega

                rcases hpure with ⟨hzp, hx0, hx1, hx2⟩ | ⟨hzn, hx0, hx1, hx2⟩
                · have hq0_not : ∀ S ∈ Bad 0, q₀ ∉ S := by
                    intro S hS hqS
                    have h0 := hBad0_shift_le S hS 0
                    have h1 := hBad0_shift_le S hS 1
                    have h2 := hBad0_shift_le S hS 2
                    have hm := (Finset.mem_filter.mp hS).2
                    have hcs := h_card_S S hS
                    norm_num [Fin.sum_univ_three, add_assoc, hqS] at h0 h1 h2 hcs
                    by_cases b0 : cyc 0 ∈ S <;> by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                      simp only [b0, b1, b2, ↓reduceIte] at h0 h1 h2 hcs <;>
                      norm_num at hcs <;>
                      first | omega | linarith
                  have hcnt6 : ((Bad 0).filter (fun X => X.card = 6)).card ≤ 1 := by
                    have hsub : (Bad 0).filter (fun X => X.card = 6) ⊆ {Cset} := by
                      intro X hX; rw [Finset.mem_singleton]
                      have hXB := (Finset.mem_filter.mp hX).1
                      have hX6 := (Finset.mem_filter.mp hX).2
                      have hnq : q₀ ∉ X := hq0_not X hXB
                      have hXC : X ⊆ Cset := by
                        intro q hqX; rcases hcov7 q with rfl | ⟨i, rfl⟩
                        · exact absurd hqX hnq
                        · exact Finset.mem_image_of_mem cyc (Finset.mem_univ i)
                      exact Finset.eq_of_subset_of_card_le hXC (by omega)
                    exact le_trans (Finset.card_le_card hsub) (by simp)
                  have hcard_246 : ∀ S ∈ Bad 0, S.card = 2 ∨ S.card = 4 ∨ S.card = 6 := by
                    intro S hS
                    have hcs := h_card_S S hS
                    have hm := (Finset.mem_filter.mp hS).2
                    have hnq := hq0_not S hS
                    simp only [hnq, ↓reduceIte, zero_add] at hcs
                    by_cases b0 : cyc 0 ∈ S <;> by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                      simp only [b0, b1, b2, ↓reduceIte] at hcs <;> omega
                  have hex_b : ∃ b : α, A.step q₀ b ≠ q₀ := by
                    by_contra hall; push_neg at hall
                    have hpre1 : ∀ σ : α, A.preimage {q₀} [σ] = {q₀} := by
                      intro σ
                      have horb : orbit A a q₀ = {q₀} := by
                        ext x; simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                        constructor
                        · rintro ⟨k, rfl⟩
                          induction k with
                          | zero => rfl
                          | succ k ih =>
                             rw [List.replicate_succ', Aut.eval_append, ih]
                             simpa [Aut.eval] using hq₀_fix
                        · rintro rfl; exact ⟨0, rfl⟩
                      have hc1 : (A.preimage {q₀} [σ]).card = 1 := by
                        rw [← horb]; simpa [horb] using hbal.2 σ q₀
                      have hmem : q₀ ∈ A.preimage {q₀} [σ] := by simp [Aut.mem_preimage, hall σ]
                      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by simp [hc1])).symm
                    have hpre_all : ∀ w : List α, A.preimage {q₀} w = {q₀} := fun w => by
                      induction w with
                      | nil => exact A.preimage_nil {q₀}
                      | cons σ rest ih =>
                        rw [show σ :: rest = [σ] ++ rest from rfl, ← Aut.preimage_append, ih, hpre1 σ]
                    obtain ⟨w₀, hw₀⟩ := hsync
                    rw [Aut.isSyncWord_iff_preimage_univ] at hw₀
                    obtain ⟨c_s, hc_s⟩ := hw₀
                    have hq_cs : c_s = q₀ := by
                      have hmem : q₀ ∈ A.preimage {c_s} w₀ := hc_s ▸ Finset.mem_univ q₀
                      rw [Aut.mem_preimage, Finset.mem_singleton] at hmem
                      have hfix : ∀ w : List α, A.eval q₀ w = q₀ := fun w => by
                        induction w with
                        | nil => rfl
                        | cons σ rest ih => rw [Aut.eval_cons, hall σ, ih]
                      exact ((hfix w₀).symm.trans hmem).symm
                    have huniv : A.preimage {q₀} w₀ = Finset.univ := by rw [← hq_cs]; exact hc_s
                    rw [hpre_all w₀] at huniv
                    have := congrArg Finset.card huniv; rw [Finset.card_singleton, Finset.card_univ] at this; omega
                  obtain ⟨b, hb_q0⟩ := hex_b
                  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 6, A.step q₀ b = cyc j₀ := by
                    rcases hcov7 (A.step q₀ b) with h | h
                    · exact absurd h hb_q0
                    · exact h
                  let i₀ : Fin 3 := ⟨j₀.1 % 3, Nat.mod_lt _ (by decide)⟩
                  have hbq0_in_Pi0 : A.step q₀ b ∈ P i₀ := by
                    rw [hj₀]; dsimp only [P, i₀]
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_cases hlt : j₀.1 < 3
                    · left; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
                    · right; congr 1; apply Fin.ext; dsimp; omega
                  have hBad1_disj : ∀ S ∈ Bad 1, A.step q₀ b ∉ S := by
                    intro S hS hmem
                    have hpreB0 : A.preimage S [b] ∈ Bad 0 := (horbit 1 S hS [b] le_rfl).2
                    have hq0_in : q₀ ∈ A.preimage S [b] := by simpa [Aut.mem_preimage] using hmem
                    exact hq0_not _ hpreB0 hq0_in
                  have hBad1_not_i0 : ∀ S ∈ Bad 1, cyc ⟨i₀.1, by omega⟩ ∉ S := by
                    intro S hS hmem
                    apply hBad1_disj S hS
                    have hperS := hBad0_per S (hmono 0 1 (by decide) hS)
                    have hiff_aux : ∀ r : Fin 3,
                        cyc ⟨r.1, by omega⟩ ∈ S ↔ cyc ⟨r.1 + 3, by omega⟩ ∈ S := by
                      intro r
                      fin_cases r
                      · have := hperS.1; by_cases a1 : cyc 0 ∈ S <;> by_cases a2 : cyc 3 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                      · have := hperS.2.1; by_cases a1 : cyc 1 ∈ S <;> by_cases a2 : cyc 4 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                      · have := hperS.2.2; by_cases a1 : cyc 2 ∈ S <;> by_cases a2 : cyc 5 ∈ S <;> simp [indQ, a1, a2] at this ⊢
                    have hiff : cyc ⟨i₀.1, by omega⟩ ∈ S ↔ cyc ⟨i₀.1 + 3, by omega⟩ ∈ S :=
                      hiff_aux i₀
                    rcases Finset.mem_insert.mp hbq0_in_Pi0 with h | h
                    · rw [h]; exact hmem
                    · rw [Finset.mem_singleton.mp h]; exact hiff.mp hmem
                  have h_no_both : ¬ ((∃ S₄ ∈ Bad 1, S₄.card = 4) ∧ (∃ S₂ ∈ Bad 2, S₂.card = 2)) := by
                    rintro ⟨⟨S₄, hS₄, hS₄c⟩, ⟨S₂, hS₂, hS₂c⟩⟩
                    let i₁ : Fin 3 := ⟨(i₀.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
                    let i₂ : Fin 3 := ⟨(i₀.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
                    have hS₂_B1 := hmono 1 2 (by decide) hS₂
                    have hnot0 := hBad1_not_i0 S₂ hS₂_B1
                    have hpre_a : A.preimage S₂ [a] ∈ Bad 1 := by
                      have hm := (Finset.mem_filter.mp hS₂).2
                      have hcard := (horbit 2 S₂ hS₂ [a] (by simp)).1
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, ?_⟩
                      rintro ⟨u, hul, hug⟩; apply hm.2.2
                      refine ⟨u ++ [a], by simp; omega, ?_⟩; rw [← Aut.preimage_append]; omega
                    have hnot1 : cyc ⟨i₁.1, by omega⟩ ∉ S₂ := by
                      intro hm1; apply hBad1_not_i0 _ hpre_a
                      rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step]
                      have hper := hBad0_per S₂ (hmono 0 2 (by decide) hS₂)
                      have heq : cyc ⟨(i₀.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ ∈ S₂ := by
                        dsimp only [i₁] at hm1
                        by_cases hi0 : i₀.1 = 2
                        · have hm1' : cyc 0 ∈ S₂ := by simpa [hi0] using hm1
                          have := hper.1
                          have h03 : cyc 0 ∈ S₂ ↔ cyc 3 ∈ S₂ := by
                            by_cases a1 : cyc 0 ∈ S₂ <;> by_cases a2 : cyc 3 ∈ S₂ <;> simp [indQ, a1, a2] at this ⊢
                          simpa [hi0] using h03.mp hm1'
                        · have : (i₀.1 + 1) % 6 = (i₀.1 + 1) % 3 := by omega
                          simpa [this] using hm1
                      exact heq
                    have hcyc_eq_iff : ∀ i j : Fin 6, cyc i = cyc j ↔ i = j :=
                      fun i j => ⟨fun h => hc_inj h, fun h => congrArg cyc h⟩
                    have hS₂_eq_aux : ∀ r : Fin 3,
                        cyc ⟨r.1, by omega⟩ ∉ S₂ →
                        cyc ⟨(r.1 + 1) % 3, by omega⟩ ∉ S₂ →
                        S₂ = P ⟨(r.1 + 2) % 3, by omega⟩ := by
                      intro r hr0 hr1
                      have hper := hBad0_per S₂ (hmono 0 2 (by decide) hS₂)
                      have h03 : cyc 0 ∈ S₂ ↔ cyc 3 ∈ S₂ := by
                        have := hper.1; by_cases a1 : cyc 0 ∈ S₂ <;> by_cases a2 : cyc 3 ∈ S₂ <;> simp [indQ, a1, a2] at this ⊢
                      have h14 : cyc 1 ∈ S₂ ↔ cyc 4 ∈ S₂ := by
                        have := hper.2.1; by_cases a1 : cyc 1 ∈ S₂ <;> by_cases a2 : cyc 4 ∈ S₂ <;> simp [indQ, a1, a2] at this ⊢
                      have h25 : cyc 2 ∈ S₂ ↔ cyc 5 ∈ S₂ := by
                        have := hper.2.2; by_cases a1 : cyc 2 ∈ S₂ <;> by_cases a2 : cyc 5 ∈ S₂ <;> simp [indQ, a1, a2] at this ⊢
                      have hcs := h_card_S S₂ (hmono 0 2 (by decide) hS₂)
                      have hnq := hq0_not S₂ (hmono 0 2 (by decide) hS₂)
                      have hm1 : 1 ≤ S₂.card := (Finset.mem_filter.mp hS₂).2.1
                      have hi2_in : cyc ⟨(r.1 + 2) % 3, by omega⟩ ∈ S₂ := by
                        fin_cases r
                        · change cyc 0 ∉ S₂ at hr0
                          change cyc 1 ∉ S₂ at hr1
                          change cyc 2 ∈ S₂
                          simp only [hnq, hr0, hr1, ↓reduceIte] at hcs
                          by_cases h2 : cyc 2 ∈ S₂
                          · exact h2
                          · exfalso
                            have hc0 : S₂.card = 0 := by simpa [h2] using hcs
                            have hfalse : False := by omega
                            exact hfalse
                        · change cyc 1 ∉ S₂ at hr0
                          change cyc 2 ∉ S₂ at hr1
                          change cyc 0 ∈ S₂
                          simp only [hnq, hr0, hr1, ↓reduceIte] at hcs
                          by_cases h2 : cyc 0 ∈ S₂
                          · exact h2
                          · exfalso
                            have hc0 : S₂.card = 0 := by simpa [h2] using hcs
                            have hfalse : False := by omega
                            exact hfalse
                        · change cyc 2 ∉ S₂ at hr0
                          change cyc 0 ∉ S₂ at hr1
                          change cyc 1 ∈ S₂
                          simp only [hnq, hr0, hr1, ↓reduceIte] at hcs
                          by_cases h2 : cyc 1 ∈ S₂
                          · exact h2
                          · exfalso
                            have hc0 : S₂.card = 0 := by simpa [h2] using hcs
                            have hfalse : False := by omega
                            exact hfalse
                      ext q; rcases hcov7 q with rfl | ⟨k, rfl⟩
                      · simp only [hnq, false_iff, P, Finset.mem_insert, Finset.mem_singleton]
                        rintro (h | h) <;> exact hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                      · fin_cases r
                        · change cyc 0 ∉ S₂ at hr0
                          change cyc 1 ∉ S₂ at hr1
                          change cyc 2 ∈ S₂ at hi2_in
                          fin_cases k <;>
                            simp [P, hcyc_eq_iff, Fin.ext_iff, hr0, hr1, hi2_in,
                              h03, h03.symm, h14, h14.symm, h25, h25.symm] <;> (try norm_num)
                        · change cyc 1 ∉ S₂ at hr0
                          change cyc 2 ∉ S₂ at hr1
                          change cyc 0 ∈ S₂ at hi2_in
                          fin_cases k <;>
                            simp [P, hcyc_eq_iff, Fin.ext_iff, hr0, hr1, hi2_in,
                              h03, h03.symm, h14, h14.symm, h25, h25.symm] <;> (try norm_num)
                        · change cyc 2 ∉ S₂ at hr0
                          change cyc 0 ∉ S₂ at hr1
                          change cyc 1 ∈ S₂ at hi2_in
                          fin_cases k <;>
                            simp [P, hcyc_eq_iff, Fin.ext_iff, hr0, hr1, hi2_in,
                              h03, h03.symm, h14, h14.symm, h25, h25.symm] <;> (try norm_num)
                    have hS₂_eq : S₂ = P i₂ := hS₂_eq_aux i₀ hnot0 hnot1
                    have hpre_aa_aux : ∀ r : Fin 3,
                        A.preimage (P ⟨(r.1 + 2) % 3, by omega⟩) [a, a] = P r := by
                      intro r
                      ext q; simp only [Aut.mem_preimage, Aut.eval_cons, Aut.eval_nil]
                      rcases hcov7 q with rfl | ⟨k, rfl⟩
                      · simp only [hq₀_fix, P, Finset.mem_insert, Finset.mem_singleton]
                        constructor <;> rintro (h | h) <;>
                          exact absurd (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _)) hq₀_notC
                      · rw [hcyc_step, hcyc_step]
                        fin_cases r <;> fin_cases k <;>
                          (try norm_num [P, Fin.val_zero, Fin.val_one, Fin.val_two]) <;>
                          (try simp [hcyc_eq_iff, Fin.ext_iff]) <;> (try norm_num)
                    have hpre_aa : A.preimage S₂ [a, a] = P i₀ := by
                      rw [hS₂_eq]
                      exact hpre_aa_aux i₀

                    have horb_q0 : orbit A a q₀ = {q₀} := by
                      ext x; simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                      exact ⟨fun ⟨k, hk⟩ => by rw [← hk]; clear hk; induction k with
                        | zero => rfl
                        | succ k ih =>
                             rw [List.replicate_succ', Aut.eval_append, ih]
                             simpa [Aut.eval] using hq₀_fix,
                        fun h => ⟨0, h.symm⟩⟩
                    have hb_pre_q0_card : (A.preimage {q₀} [b]).card = 1 := by
                      rw [← horb_q0]; simpa [horb_q0] using hbal.2 b q₀
                    obtain ⟨c_st, hc_st_eq⟩ := Finset.card_eq_one.mp hb_pre_q0_card
                    have hc_st_ne_q0 : c_st ≠ q₀ := by
                      intro hEq
                      have hm : c_st ∈ A.preimage {q₀} [b] := hc_st_eq.symm ▸ Finset.mem_singleton_self c_st
                      exact hb_q0 (by simpa [Aut.mem_preimage, hEq] using hm)
                    obtain ⟨k_c, hk_c⟩ : ∃ k_c : Fin 6, c_st = cyc k_c := by
                      rcases hcov7 c_st with h | h
                      · exact absurd h hc_st_ne_q0
                      · exact h
                    let c_anti : Q := cyc ⟨(k_c.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩
                    have hb_pre_Pi0 : A.preimage (P i₀) [b] = {q₀, c_anti} := by
                      have hS₄_compl : Finset.univ \ S₄ = insert q₀ (P i₀) := by
                        have hnot0 := hBad1_not_i0 S₄ hS₄
                        have hnq := hq0_not S₄ (hmono 0 1 (by decide) hS₄)
                        have hper := hBad0_per S₄ (hmono 0 1 (by decide) hS₄)
                        have h03 : cyc 0 ∈ S₄ ↔ cyc 3 ∈ S₄ := by
                          have := hper.1; by_cases a1 : cyc 0 ∈ S₄ <;> by_cases a2 : cyc 3 ∈ S₄ <;> simp [indQ, a1, a2] at this ⊢
                        have h14 : cyc 1 ∈ S₄ ↔ cyc 4 ∈ S₄ := by
                          have := hper.2.1; by_cases a1 : cyc 1 ∈ S₄ <;> by_cases a2 : cyc 4 ∈ S₄ <;> simp [indQ, a1, a2] at this ⊢
                        have h25 : cyc 2 ∈ S₄ ↔ cyc 5 ∈ S₄ := by
                          have := hper.2.2; by_cases a1 : cyc 2 ∈ S₄ <;> by_cases a2 : cyc 5 ∈ S₄ <;> simp [indQ, a1, a2] at this ⊢
                        have hpair_aux : ∀ r : Fin 3,
                            cyc ⟨r.1, by omega⟩ ∈ S₄ ↔ cyc ⟨r.1 + 3, by omega⟩ ∈ S₄ := by
                          intro r
                          fin_cases r
                          · exact h03
                          · exact h14
                          · exact h25
                        have hsub : insert q₀ (P i₀) ⊆ Finset.univ \ S₄ := by
                          intro q hq; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ q, ?_⟩
                          simp only [Finset.mem_insert, P, Finset.mem_singleton] at hq
                          rcases hq with rfl | rfl | rfl
                          · exact hnq
                          · exact hnot0
                          · exact fun h => hnot0 ((hpair_aux i₀).mpr h)
                        have hc_ins : (insert q₀ (P i₀)).card = 3 := by
                          have h1 : q₀ ∉ P i₀ := by
                            simp only [P, Finset.mem_insert, Finset.mem_singleton]
                            rintro (h | h) <;> exact hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                          have h2 : (P i₀).card = 2 := Finset.card_pair (fun h => by
                            have := congrArg Fin.val (hc_inj h); dsimp at this; omega)
                          rw [Finset.card_insert_of_notMem h1, h2]
                        have hc_sd : (Finset.univ \ S₄).card = 3 := by
                          have := card_sdiff_univ_add S₄; omega
                        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                      have hbS₄_B0 : A.preimage S₄ [b] ∈ Bad 0 := (horbit 1 S₄ hS₄ [b] le_rfl).2
                      have hper_bS₄ := hBad0_per _ hbS₄_B0
                      have hbS₄_card : (A.preimage S₄ [b]).card = 4 := by
                        rw [(horbit 1 S₄ hS₄ [b] le_rfl).1, hS₄c]
                      have hpre_compl : A.preimage (insert q₀ (P i₀)) [b] = Finset.univ \ A.preimage S₄ [b] := by
                        rw [← hS₄_compl]; ext q; simp [Aut.mem_preimage]
                      have hpre_card3 : (A.preimage (insert q₀ (P i₀)) [b]).card = 3 := by
                        rw [hpre_compl]; have := card_sdiff_univ_add (A.preimage S₄ [b]); omega
                      have hq0_in_pre : q₀ ∈ A.preimage (insert q₀ (P i₀)) [b] := by
                        simp [Aut.mem_preimage, hbq0_in_Pi0]
                      have hc_in_pre : c_st ∈ A.preimage (insert q₀ (P i₀)) [b] := by
                        have hm : c_st ∈ A.preimage {q₀} [b] := hc_st_eq.symm ▸ Finset.mem_singleton_self c_st
                        simp only [Aut.mem_preimage, Finset.mem_singleton, Finset.mem_insert] at hm ⊢
                        exact Or.inl hm
                      have hcanti_in_pre : c_anti ∈ A.preimage (insert q₀ (P i₀)) [b] := by
                        rw [hpre_compl, Finset.mem_sdiff]
                        refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
                        have hnot_c : c_st ∉ A.preimage S₄ [b] := by
                          rw [hpre_compl] at hc_in_pre; exact (Finset.mem_sdiff.mp hc_in_pre).2
                        apply hnot_c; rw [hk_c]
                        dsimp only [c_anti] at hmem
                        have h03 : cyc 0 ∈ A.preimage S₄ [b] ↔ cyc 3 ∈ A.preimage S₄ [b] := by
                          have := hper_bS₄.1; by_cases a1 : cyc 0 ∈ A.preimage S₄ [b] <;>
                            by_cases a2 : cyc 3 ∈ A.preimage S₄ [b] <;> simp [indQ, a1, a2] at this ⊢
                        have h14 : cyc 1 ∈ A.preimage S₄ [b] ↔ cyc 4 ∈ A.preimage S₄ [b] := by
                          have := hper_bS₄.2.1; by_cases a1 : cyc 1 ∈ A.preimage S₄ [b] <;>
                            by_cases a2 : cyc 4 ∈ A.preimage S₄ [b] <;> simp [indQ, a1, a2] at this ⊢
                        have h25 : cyc 2 ∈ A.preimage S₄ [b] ↔ cyc 5 ∈ A.preimage S₄ [b] := by
                          have := hper_bS₄.2.2; by_cases a1 : cyc 2 ∈ A.preimage S₄ [b] <;>
                            by_cases a2 : cyc 5 ∈ A.preimage S₄ [b] <;> simp [indQ, a1, a2] at this ⊢
                        fin_cases k_c
                        · exact h03.mpr hmem
                        · exact h14.mpr hmem
                        · exact h25.mpr hmem
                        · exact h03.mp hmem
                        · exact h14.mp hmem
                        · exact h25.mp hmem
                      have hne_anti : c_anti ≠ q₀ := fun h =>
                        hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                      have hne_c_anti : c_st ≠ c_anti := by
                        rw [hk_c]; intro h; have := congrArg Fin.val (hc_inj h); dsimp [c_anti] at this; omega
                      have h3eq : A.preimage (insert q₀ (P i₀)) [b] = {q₀, c_st, c_anti} := by
                        have hsub : ({q₀, c_st, c_anti} : Finset Q) ⊆ A.preimage (insert q₀ (P i₀)) [b] := by
                          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                          rcases hx with rfl | rfl | rfl <;> assumption
                        have hc3 : ({q₀, c_st, c_anti} : Finset Q).card = 3 := by
                          rw [Finset.card_insert_of_notMem (by simp [hc_st_ne_q0.symm, hne_anti.symm]),
                            Finset.card_pair hne_c_anti]
                        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                      ext x
                      have hmem_ins : x ∈ A.preimage (insert q₀ (P i₀)) [b] ↔ x = q₀ ∨ x = c_st ∨ x = c_anti := by
                        rw [h3eq]; simp
                      have hmem_q0 : x ∈ A.preimage {q₀} [b] ↔ x = c_st := by
                        rw [hc_st_eq, Finset.mem_singleton]
                      have hq0_not_Pi0 : q₀ ∉ P i₀ := by
                        simp only [P, Finset.mem_insert, Finset.mem_singleton]
                        rintro (h | h) <;> exact hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                      simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton] at hmem_ins hmem_q0 ⊢
                      constructor
                      · intro hx
                        rcases hmem_ins.mp (Or.inr hx) with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact absurd (hmem_q0.mpr rfl ▸ hx) hq0_not_Pi0
                        · exact Or.inr rfl
                      · rintro (rfl | rfl)
                        · exact hbq0_in_Pi0
                        · rcases hmem_ins.mpr (Or.inr (Or.inr rfl)) with h | h
                          · exact absurd (hmem_q0.mp h) hne_c_anti.symm
                          · exact h
                    have hpre_baa : A.preimage S₂ [b, a, a] = {q₀, c_anti} := by
                      rw [show [b, a, a] = [b] ++ [a, a] from rfl, ← Aut.preimage_append, hpre_aa, hb_pre_Pi0]
                    obtain ⟨b', hb'a, hρb'_ne⟩ :=
                      exists_defect_letter_of_isSync A hsync a hbij (by omega)
                    have hletter_prop : ∀ (σ : α),
                        (A.preimage {q₀} [σ]).card = 1 ∧
                        ∀ i : Fin 6, (A.preimage {cyc i} [σ]).card +
                          (A.preimage {cyc ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩} [σ]).card = 2 := by
                      intro σ
                      have hρσ : ρ A [σ] ∈ K₀' A a := ρ_single_mem_K₀' A hbij σ
                      have h3 := hcube (ρ A [σ]) hρσ
                      have hR3 : ∀ q, R A (List.replicate 3 a) (ρ A [σ]) (A.eval q (List.replicate 3 a)) = ρ A [σ] q :=
                        fun q => R_bij_eval_at A hbij 3 (ρ A [σ]) q
                      constructor
                      · have hq3 : A.eval q₀ (List.replicate 3 a) = q₀ := by
                          simp [List.replicate_succ, Aut.eval, hq₀_fix]
                        have hr := hR3 q₀; rw [hq3] at hr
                        have e := congrFun h3 q₀; simp only [Pi.add_apply, Pi.zero_apply, hr] at e
                        have h0 : ρ A [σ] q₀ = 0 := by linarith
                        exact Nat.cast_injective (sub_eq_zero.mp h0)
                      · intro i
                        let i3 : Fin 6 := ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩
                        have hev : A.eval (cyc i) (List.replicate 3 a) = cyc i3 := by
                          dsimp only [cyc, i3]; rw [← Aut.eval_append, ← List.replicate_add]
                          by_cases hi : i.1 + 3 < 6
                          · rw [Nat.mod_eq_of_lt hi]
                          · have hdiv : (i.1 + 3) / 6 = 1 := by omega
                            have hmod := Nat.mod_add_div (i.1 + 3) 6
                            rw [hdiv] at hmod
                            norm_num at hmod
                            have hsub : (i.1 + 3) % 6 + 6 = i.1 + 3 := by omega
                            rw [← hsub, add_comm, List.replicate_add, Aut.eval_append, hord c₀_st]
                            have hmod6 : (6 + (i.1 + 3) % 6) % 6 = (i.1 + 3) % 6 := by
                              simpa [Nat.mul_one, Nat.add_comm,
                                Nat.mod_eq_of_lt (Nat.mod_lt (i.1 + 3) (y := 6) (by decide))] using
                                Nat.add_mul_mod_self_right ((i.1 + 3) % 6) 6 1
                            rw [hmod6]
                        have hr := hR3 (cyc i); rw [hev] at hr
                        have e := congrFun h3 (cyc i3); simp only [Pi.add_apply, Pi.zero_apply, hr] at e
                        have hsum : ((A.preimage {cyc i} [σ]).card : ℚ) - 1 +
                            (((A.preimage {cyc i3} [σ]).card : ℚ) - 1) = 0 := e
                        apply Nat.cast_injective (R := ℚ)
                        push_cast
                        linarith
                    have hqfix_all : ∀ n : ℕ, A.eval q₀ (List.replicate n a) = q₀ := by
                      intro n
                      induction n with
                      | zero => rfl
                      | succ n ih =>
                        rw [List.replicate_succ', Aut.eval_append, ih]
                        simpa [Aut.eval] using hq₀_fix
                    have hshift_iff (j : Fin 6) (r C : ℕ) (hr : r ≤ 6) :
                        (j.1 + r) % 6 = C % 6 ↔ j.1 = (C + 6 - r) % 6 := by
                      have hBr : Nat.ModEq 6 (C + 6 - r + r) C := by
                        have heq : C + 6 - r + r = C + 6 := by omega
                        rw [heq]
                        simpa [Nat.ModEq, Nat.add_mod] using Nat.mod_modEq C 6
                      constructor
                      · intro h
                        have hm : Nat.ModEq 6 (j.1 + r) C := h
                        have hc := Nat.ModEq.add_right_cancel' r (hm.trans hBr.symm)
                        simpa [Nat.ModEq, Nat.mod_eq_of_lt j.2] using hc
                      · intro h
                        have hm : Nat.ModEq 6 j.1 (C + 6 - r) := by
                          simpa [h, Nat.ModEq] using Nat.mod_modEq (C + 6 - r) 6
                        have hc := (hm.add_right r).trans hBr
                        simpa [Nat.ModEq] using hc
                    have hno_r_le4 : ∀ (σ : α) (r : ℕ), r ≤ 4 →
                        (A.preimage {cyc ⟨(k_c.1 + 9 - r) % 6, Nat.mod_lt _ (by decide)⟩} [σ]).card ≤ 1 := by
                      intro σ r hr
                      by_contra hge2; push_neg at hge2
                      let w_ext := σ :: List.replicate r a ++ [b, a, a]
                      have hlen : w_ext.length ≤ 8 := by simp [w_ext]; omega
                      have hS₂_no := (Finset.mem_filter.mp hS₂).2.2.2
                      apply hS₂_no; refine ⟨w_ext, by simpa using hlen, ?_⟩
                      have hpre_r : A.preimage {q₀, c_anti} (List.replicate r a) =
                          {q₀, cyc ⟨(k_c.1 + 9 - r) % 6, Nat.mod_lt _ (by decide)⟩} := by
                        ext q; simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton]
                        rcases hcov7 q with hq | ⟨j, hj⟩
                        · subst q
                          have hqfix : A.eval q₀ (List.replicate r a) = q₀ := hqfix_all r
                          simp [hqfix]
                        · subst q
                          have hj_ev : A.eval (cyc j) (List.replicate r a) =
                              cyc ⟨(j.1 + r) % 6, Nat.mod_lt _ (by decide)⟩ := by
                            dsimp only [cyc]; rw [← Aut.eval_append, ← List.replicate_add]
                            have hdiv : j.1 + r = ((j.1 + r) / 6) * 6 + (j.1 + r) % 6 :=
                              (Nat.div_add_mod' (j.1 + r) 6).symm
                            have hmul : ∀ t : ℕ, A.eval c₀_st (List.replicate (t * 6) a) = c₀_st := fun t => by
                              induction t with
                              | zero => simp
                              | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hord c₀_st]
                            conv_lhs => rw [hdiv, List.replicate_add, Aut.eval_append, hmul]
                          rw [hj_ev]
                          have hne1 : cyc ⟨(j.1 + r) % 6, Nat.mod_lt _ (by decide)⟩ ≠ q₀ := fun h =>
                            hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                          have hne2 : cyc j ≠ q₀ := fun h =>
                            hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                          have hiff_mod : (j.1 + r) % 6 = (k_c.1 + 3) % 6 ↔
                              j.1 = (k_c.1 + 9 - r) % 6 := by
                            simpa [show k_c.1 + 3 + 6 = k_c.1 + 9 by omega] using
                              hshift_iff j r (k_c.1 + 3) (hr := by omega)
                          simp only [hne1, hne2, false_or, c_anti]
                          constructor
                          · intro h
                            exact congrArg cyc (Fin.ext (hiff_mod.mp (congrArg Fin.val (hc_inj h))))
                          · intro h
                            exact congrArg cyc (Fin.ext (hiff_mod.mpr (congrArg Fin.val (hc_inj h))))
                      have hpre_full : A.preimage S₂ w_ext =
                          A.preimage {q₀} [σ] ∪
                            A.preimage {cyc ⟨(k_c.1 + 9 - r) % 6, Nat.mod_lt _ (by decide)⟩} [σ] := by
                        dsimp only [w_ext]
                        rw [show σ :: List.replicate r a ++ [b, a, a] =
                              [σ] ++ (List.replicate r a ++ [b, a, a]) from rfl,
                            ← Aut.preimage_append, ← Aut.preimage_append, hpre_baa, hpre_r]
                        ext q; simp [Aut.mem_preimage]
                      have hdisj : Disjoint (A.preimage {q₀} [σ])
                          (A.preimage {cyc ⟨(k_c.1 + 9 - r) % 6, Nat.mod_lt _ (by decide)⟩} [σ]) := by
                        rw [Finset.disjoint_left]; intro q h1 h2
                        simp only [Aut.mem_preimage, Finset.mem_singleton] at h1 h2
                        exact hq₀_notC ((h1.symm.trans h2) ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                      rw [hpre_full, Finset.card_union_of_disjoint hdisj, (hletter_prop σ).1, hS₂c]
                      omega

                    have hmod_add4 : ∀ k : Fin 6,
                        ((k.1 + 4) % 6 + 3) % 6 = (k.1 + 1) % 6 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod_add2 : ∀ k : Fin 6,
                        ((k.1 + 2) % 6 + 3) % 6 = (k.1 + 5) % 6 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod9 : ∀ k : Fin 6, (k.1 + 9) % 6 = (k.1 + 3) % 6 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod9sub1 : ∀ k : Fin 6, (k.1 + 9 - 1) % 6 = (k.1 + 2) % 6 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod9sub3 : ∀ k : Fin 6, (k.1 + 9 - 3) % 6 = k.1 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod9sub4 : ∀ k : Fin 6, (k.1 + 9 - 4) % 6 = (k.1 + 5) % 6 := by
                      intro k; fin_cases k <;> norm_num
                    have hmod_ne14 : ∀ k : Fin 6, (k.1 + 1) % 6 ≠ (k.1 + 4) % 6 := by
                      intro k; fin_cases k <;> decide
                    have hb'_unique : ∀ i : Fin 6,
                        (A.preimage {cyc i} [b']).card =
                          if i.1 = (k_c.1 + 4) % 6 then 2
                          else if i.1 = (k_c.1 + 1) % 6 then 0 else 1 := by
                      have hex_pos : ∃ i : Fin 6, 2 ≤ (A.preimage {cyc i} [b']).card := by
                        by_contra hall; push_neg at hall
                        apply hρb'_ne; ext q
                        rcases hcov7 q with rfl | ⟨i, rfl⟩
                        · simp [ρ, (hletter_prop b').1]
                        · have h1 := hall i
                          have h2 := hall ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩
                          have hs := (hletter_prop b').2 i
                          have : (A.preimage {cyc i} [b']).card = 1 := by omega
                          simp [ρ, this]
                      have hle1_other : ∀ i : Fin 6, i.1 ≠ (k_c.1 + 4) % 6 →
                          (A.preimage {cyc i} [b']).card ≤ 1 := by
                        intro i hi
                        let r := (k_c.1 + 9 - i.1) % 6
                        have hr_le : r ≤ 4 := by have := i.2; have := k_c.2; dsimp only [r]; omega
                        have hi_eq : (⟨(k_c.1 + 9 - r) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
                          apply Fin.ext
                          have hrB : Nat.ModEq 6 r (k_c.1 + 9 - i.1) := Nat.mod_modEq _ _
                          have hiB : i.1 + (k_c.1 + 9 - i.1) = k_c.1 + 9 := by omega
                          have hsum : Nat.ModEq 6 (r + i.1) (k_c.1 + 9) := by
                            simpa [Nat.add_comm, hiB] using hrB.add_left i.1
                          have hsub := Nat.ModEq.sub_right (a := r) (b := k_c.1 + 9)
                            (c := r + i.1) (by omega) (by omega) hsum.symm
                          simpa [Nat.ModEq, Nat.add_sub_cancel_right, Nat.mod_eq_of_lt i.2] using hsub
                        simpa [hi_eq] using hno_r_le4 b' r hr_le
                      obtain ⟨i_p, hi_p⟩ := hex_pos
                      have hip_eq : i_p.1 = (k_c.1 + 4) % 6 := by
                        by_contra hne; have := hle1_other i_p hne; omega
                      have h2_at : (A.preimage {cyc ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩} [b']).card = 2 := by
                        have hsum := (hletter_prop b').2 i_p
                        have hEq : (⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i_p :=
                          Fin.ext hip_eq.symm
                        rw [hEq]; omega
                      intro i
                      by_cases h1 : i.1 = (k_c.1 + 4) % 6
                      · simp only [h1, ↓reduceIte]
                        have hEq : i = ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
                        rw [hEq, h2_at]
                      · by_cases h2 : i.1 = (k_c.1 + 1) % 6
                        · simp only [h1, h2, hmod_ne14 k_c, ↓reduceIte]
                          have hsum := (hletter_prop b').2 ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩
                          have h3eq : (⟨((k_c.1 + 4) % 6 + 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
                            apply Fin.ext
                            simpa [h2] using hmod_add4 k_c
                          rw [h2_at, h3eq] at hsum
                          have hz : (A.preimage {cyc i} [b']).card = 0 := by omega
                          exact hz
                        · simp only [h1, h2, hmod_ne14 k_c, ↓reduceIte]
                          have ha := hle1_other i h1
                          have hi3_ne : ((i.1 + 3) % 6) ≠ (k_c.1 + 4) % 6 := by
                            have := i.2; have := k_c.2; omega
                          have hb := hle1_other ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩ hi3_ne
                          have hsum := (hletter_prop b').2 i
                          omega
                    have hb_canti_1 : (A.preimage {c_anti} [b]).card = 1 := by
                      have hle1 : (A.preimage {c_anti} [b]).card ≤ 1 := by
                        have h0 := hno_r_le4 b 0 (by decide)
                        have hEq : (⟨(k_c.1 + 9 - 0) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
                            ⟨(k_c.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩ := by
                          apply Fin.ext
                          simpa using hmod9 k_c
                        rw [hEq] at h0
                        simpa only [c_anti] using h0
                      have hle1_c : (A.preimage {cyc k_c} [b]).card ≤ 1 := by
                        have h3 := hno_r_le4 b 3 (by decide)
                        have hEq : (⟨(k_c.1 + 9 - 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = k_c := by
                          apply Fin.ext
                          simpa using hmod9sub3 k_c
                        rw [hEq] at h3
                        exact h3
                      have hsum := (hletter_prop b).2 k_c
                      change (A.preimage {cyc k_c} [b]).card + (A.preimage {c_anti} [b]).card = 2 at hsum
                      omega
                    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hb_canti_1
                    have hkill_pair : ∀ (w_u : List α) (u : Q), w_u.length ≤ 5 →
                        u ≠ c_st → u ≠ c_anti → A.preimage S₂ w_u = {c_st, u} → False := by
                      intro w_u u hw_len hu_c hu_anti hpre_u
                      have hS₂_no := (Finset.mem_filter.mp hS₂).2.2.2
                      apply hS₂_no
                      refine ⟨b' :: [a, a] ++ w_u, by simp; omega, ?_⟩
                      have hpre_a2 : A.preimage {c_st, u} [a, a] =
                          {cyc ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩,
                           A.eval u (List.replicate 4 a)} := by
                        ext q; simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton]
                        have h42 : ∀ x : Q, A.eval x [a, a] = c_st ↔
                            x = cyc ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩ := by
                          intro x
                          have h4_eq : A.eval (cyc ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩) [a, a] = c_st := by
                            rw [hk_c]; dsimp only [cyc]
                            change A.eval (A.eval c₀_st (List.replicate ((k_c.1 + 4) % 6) a)) (List.replicate 2 a) = _
                            rw [← Aut.eval_append, ← List.replicate_add]
                            have hmod : (k_c.1 + 4) % 6 + 2 = k_c.1 ∨ (k_c.1 + 4) % 6 + 2 = k_c.1 + 6 := by
                              have := k_c.2; omega
                            rcases hmod with h | h
                            · rw [h]
                            · rw [h, add_comm, List.replicate_add, Aut.eval_append, hord c₀_st]
                          constructor
                          · intro h; apply hbij.1; apply hbij.1; exact h.trans h4_eq.symm
                          · rintro rfl; exact h4_eq
                        have h4u : ∀ x : Q, A.eval x [a, a] = u ↔ x = A.eval u (List.replicate 4 a) := by
                          intro x
                          have h_back : A.eval (A.eval u (List.replicate 4 a)) [a, a] = u := by
                            change A.eval (A.eval u (List.replicate 4 a)) (List.replicate 2 a) = u
                            rw [← Aut.eval_append, ← List.replicate_add]; exact hord u
                          constructor
                          · intro h; apply hbij.1; apply hbij.1; exact h.trans h_back.symm
                          · rintro rfl; exact h_back
                        rw [h42 q, h4u q]
                      let c_plus : Q := cyc ⟨(k_c.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩
                      let u4 : Q := A.eval u (List.replicate 4 a)
                      have hu4_ne_plus : u4 ≠ c_plus := by
                        intro hEq; apply hu_c
                        have h1 := congrArg (fun x => A.eval x [a, a]) hEq
                        have hL : A.eval u4 [a, a] = u := by
                          dsimp only [u4]
                          change A.eval (A.eval u (List.replicate 4 a)) (List.replicate 2 a) = u
                          rw [← Aut.eval_append, ← List.replicate_add]; exact hord u
                        have hR : A.eval c_plus [a, a] = c_st := by
                          rw [hk_c]; dsimp only [c_plus, cyc]
                          change A.eval (A.eval c₀_st (List.replicate ((k_c.1 + 4) % 6) a)) (List.replicate 2 a) = _
                          rw [← Aut.eval_append, ← List.replicate_add]
                          have hmod : (k_c.1 + 4) % 6 + 2 = k_c.1 ∨ (k_c.1 + 4) % 6 + 2 = k_c.1 + 6 := by
                            have := k_c.2; omega
                          rcases hmod with h | h
                          · rw [h]
                          · rw [h, add_comm, List.replicate_add, Aut.eval_append, hord c₀_st]
                        rw [hL, hR] at h1; exact h1
                      have hu4_card : 1 ≤ (A.preimage {u4} [b']).card := by
                        rcases hcov7 u4 with h | ⟨j, hj⟩
                        · rw [h, (hletter_prop b').1]
                        · rw [hj, hb'_unique j]
                          have hj_ne : j.1 ≠ (k_c.1 + 1) % 6 := by
                            intro h1; apply hu_anti
                            have hL : A.eval u4 [a, a] = u := by
                              dsimp only [u4]
                              change A.eval (A.eval u (List.replicate 4 a)) (List.replicate 2 a) = u
                              rw [← Aut.eval_append, ← List.replicate_add]; exact hord u
                            rw [← hL, hj]
                            have hEqj : j = ⟨(k_c.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
                            rw [hEqj]; dsimp only [c_anti, cyc]
                            change A.eval (A.eval c₀_st (List.replicate ((k_c.1 + 1) % 6) a)) (List.replicate 2 a) = _
                            rw [← Aut.eval_append, ← List.replicate_add]
                            have hmod : (k_c.1 + 1) % 6 + 2 = (k_c.1 + 3) % 6 ∨
                                (k_c.1 + 1) % 6 + 2 = (k_c.1 + 3) % 6 + 6 := by have := k_c.2; omega
                            rcases hmod with h | h
                            · rw [h]
                            · rw [h, add_comm, List.replicate_add, Aut.eval_append, hord c₀_st]
                          split_ifs <;> omega
                      have hpre_full : A.preimage S₂ (b' :: [a, a] ++ w_u) =
                          A.preimage {c_plus} [b'] ∪ A.preimage {u4} [b'] := by
                        rw [show b' :: [a, a] ++ w_u = [b'] ++ ([a, a] ++ w_u) from rfl,
                          ← Aut.preimage_append, ← Aut.preimage_append, hpre_u, hpre_a2]
                        ext q; simp [Aut.mem_preimage, c_plus, u4]
                      have hdisj : Disjoint (A.preimage {c_plus} [b']) (A.preimage {u4} [b']) := by
                        rw [Finset.disjoint_left]; intro q h1 h2
                        simp only [Aut.mem_preimage, Finset.mem_singleton] at h1 h2
                        exact hu4_ne_plus (h2.symm.trans h1)
                      have hc_plus_2 : (A.preimage {c_plus} [b']).card = 2 := by
                        dsimp only [c_plus]; rw [hb'_unique]; simp
                      rw [hpre_full, Finset.card_union_of_disjoint hdisj, hc_plus_2, hS₂c]; omega
                    have hy_ne_c : y ≠ c_st := by
                      intro hEq
                      have h1 : y ∈ A.preimage {q₀} [b] := by
                        rw [hc_st_eq, ← hEq]
                        exact Finset.mem_singleton_self y
                      have h2 : y ∈ A.preimage {c_anti} [b] := hy_eq.symm ▸ Finset.mem_singleton_self y
                      simp only [Aut.mem_preimage, Finset.mem_singleton] at h1 h2
                      exact hq₀_notC ((h1.symm.trans h2) ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                    by_cases hy_anti : y = c_anti
                    · let c_prev : Q := cyc ⟨(k_c.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩
                      have hb_cprev_1 : (A.preimage {c_prev} [b]).card = 1 := by
                        have hle1 : (A.preimage {c_prev} [b]).card ≤ 1 := by
                          have h1 := hno_r_le4 b 1 (by decide)
                          have hEq : (⟨(k_c.1 + 9 - 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
                              ⟨(k_c.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩ := by
                            apply Fin.ext
                            simpa using hmod9sub1 k_c
                          rw [hEq] at h1
                          simpa only [c_prev] using h1
                        have hle1_opp : (A.preimage {cyc ⟨(k_c.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩} [b]).card ≤ 1 := by
                          have h4 := hno_r_le4 b 4 (by decide)
                          have hEq : (⟨(k_c.1 + 9 - 4) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
                              ⟨(k_c.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩ := by
                            apply Fin.ext
                            simpa using hmod9sub4 k_c
                          rw [hEq] at h4
                          exact h4
                        have hsum := (hletter_prop b).2 ⟨(k_c.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩
                        have h3eq : (⟨((k_c.1 + 2) % 6 + 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
                            ⟨(k_c.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩ := by
                          apply Fin.ext
                          simpa using hmod_add2 k_c
                        rw [h3eq] at hsum
                        change (A.preimage {cyc ⟨(k_c.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩} [b]).card ≤ 1 at hle1
                        change (A.preimage {cyc ⟨(k_c.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩} [b]).card = 1
                        omega
                      obtain ⟨z_st, hz_eq⟩ := Finset.card_eq_one.mp hb_cprev_1
                      have hz_ne_c : z_st ≠ c_st := by
                        intro hEq
                        have h1 : z_st ∈ A.preimage {q₀} [b] := by
                          rw [hc_st_eq, ← hEq]
                          exact Finset.mem_singleton_self z_st
                        have h2 : z_st ∈ A.preimage {c_prev} [b] := hz_eq.symm ▸ Finset.mem_singleton_self z_st
                        simp only [Aut.mem_preimage, Finset.mem_singleton] at h1 h2
                        exact hq₀_notC ((h1.symm.trans h2) ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                      have hz_ne_anti : z_st ≠ c_anti := by
                        intro hEq; rw [hEq] at hz_eq
                        have h1 : c_anti ∈ A.preimage {c_anti} [b] := by
                          rw [hy_eq, hy_anti]
                          exact Finset.mem_singleton_self c_anti
                        have h2 : c_anti ∈ A.preimage {c_prev} [b] := hz_eq.symm ▸ Finset.mem_singleton_self c_anti
                        simp only [Aut.mem_preimage, Finset.mem_singleton] at h1 h2
                        have hEq' := congrArg Fin.val (hc_inj (h1.symm.trans h2))
                        dsimp [c_anti, c_prev] at hEq'; have := k_c.2; omega
                      have hpre5 : A.preimage S₂ [b, a, b, a, a] = {c_st, z_st} := by
                        rw [show [b, a, b, a, a] = [b] ++ ([a] ++ [b, a, a]) from rfl,
                          ← Aut.preimage_append, ← Aut.preimage_append, hpre_baa]
                        have hpre_a1 : A.preimage {q₀, c_anti} [a] = {q₀, c_prev} := by
                          ext q; simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton]
                          rcases hcov7 q with rfl | ⟨j, rfl⟩
                          · simp [hq₀_fix]
                          · rw [Aut.eval_singleton, hcyc_step]
                            have hne1 : cyc ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ ≠ q₀ := fun h =>
                              hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                            have hne2 : cyc j ≠ q₀ := fun h =>
                              hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
                            have hiff : (j.1 + 1) % 6 = (k_c.1 + 3) % 6 ↔
                                j.1 = (k_c.1 + 2) % 6 := by
                              have hmod8 : (k_c.1 + 8) % 6 = (k_c.1 + 2) % 6 := by
                                simpa only [show k_c.1 + 9 - 1 = k_c.1 + 8 by omega] using
                                  hmod9sub1 k_c
                              simpa only [show k_c.1 + 3 + 6 - 1 = k_c.1 + 8 by omega, hmod8] using
                                hshift_iff j 1 (k_c.1 + 3) (hr := by decide)
                            simp only [hne1, hne2, false_or, c_anti, c_prev]
                            constructor
                            · intro h
                              exact congrArg cyc (Fin.ext (hiff.mp (congrArg Fin.val (hc_inj h))))
                            · intro h
                              exact congrArg cyc (Fin.ext (hiff.mpr (congrArg Fin.val (hc_inj h))))
                        rw [hpre_a1]
                        ext q
                        have h1 : q ∈ A.preimage {q₀} [b] ↔ q = c_st := by rw [hc_st_eq, Finset.mem_singleton]
                        have h2 : q ∈ A.preimage {c_prev} [b] ↔ q = z_st := by rw [hz_eq, Finset.mem_singleton]
                        simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                        rw [h1, h2]
                      exact hkill_pair [b, a, b, a, a] z_st (by simp) hz_ne_c hz_ne_anti hpre5
                    · have hpre4 : A.preimage S₂ [b, b, a, a] = {c_st, y} := by
                        rw [show [b, b, a, a] = [b] ++ [b, a, a] from rfl, ← Aut.preimage_append, hpre_baa]
                        ext q
                        have h1 : q ∈ A.preimage {q₀} [b] ↔ q = c_st := by rw [hc_st_eq, Finset.mem_singleton]
                        have h2 : q ∈ A.preimage {c_anti} [b] ↔ q = y := by rw [hy_eq, Finset.mem_singleton]
                        simp only [Aut.mem_preimage, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                        rw [h1, h2]
                      exact hkill_pair [b, b, a, a] y (by simp) hy_ne_c hy_anti hpre4

                  refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
                  intro s T hT_rng hT_inj hT_same
                  let c_of : Fin s → ℕ := fun i => ∑ k : Fin 3, if T i ∈ Bad k then 1 else 0
                  have hsum_246 : ∑ i : Fin s, c_of i =
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 2), c_of i) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 4), c_of i) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 6), c_of i) := by
                    have hzero_other : ∀ i : Fin s, (T i).card ≠ 2 → (T i).card ≠ 4 → (T i).card ≠ 6 →
                        c_of i = 0 := by
                      intro i h2 h4 h6
                      have hnot0 : T i ∉ Bad 0 := fun hB => by
                        rcases hcard_246 (T i) hB with h | h | h
                        · exact h2 h
                        · exact h4 h
                        · exact h6 h
                      have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
                      have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
                      dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
                    have hsub : Finset.univ.filter (fun i : Fin s => c_of i ≠ 0) ⊆
                        Finset.univ.filter (fun i : Fin s => (T i).card = 2) ∪
                        (Finset.univ.filter (fun i : Fin s => (T i).card = 4) ∪
                         Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
                      intro i hi
                      have hne := (Finset.mem_filter.mp hi).2
                      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                      by_contra hall; push_neg at hall
                      exact hne (hzero_other i hall.1 hall.2.1 hall.2.2)
                    rw [← Finset.sum_filter_ne_zero]
                    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin s => c_of i ≠ 0), c_of i =
                        ∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 2) ∪
                          (Finset.univ.filter (fun i : Fin s => (T i).card = 4) ∪
                           Finset.univ.filter (fun i : Fin s => (T i).card = 6)), c_of i := by
                      refine Finset.sum_subset hsub fun i _ hni => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni; exact hni
                    rw [hsum_eq]
                    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin s => (T i).card = 2))
                        (Finset.univ.filter (fun i : Fin s => (T i).card = 4) ∪
                         Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
                      rw [Finset.disjoint_left]; intro i h1 h2
                      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                      omega
                    have hd2 : Disjoint (Finset.univ.filter (fun i : Fin s => (T i).card = 4))
                        (Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
                      rw [Finset.disjoint_left]; intro i h1 h2
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
                    rw [Finset.sum_union hd1, Finset.sum_union hd2]; ring
                  have h6_le1 : ∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 6), c_of i ≤ 1 := by
                    by_cases hemp : (Finset.univ.filter (fun i : Fin s => (T i).card = 6)) = ∅
                    · rw [hemp]; simp
                    · obtain ⟨i6, hi6⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                      have hsing : Finset.univ.filter (fun i : Fin s => (T i).card = 6) = {i6} :=
                        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi6, fun j hj =>
                          hT_inj j i6 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi6).2.symm)⟩
                      rw [hsing, Finset.sum_singleton]
                      have hle := hT_same i6
                      rw [(Finset.mem_filter.mp hi6).2] at hle
                      exact le_trans hle hcnt6
                  have h24_le4 :
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 2), c_of i) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 4), c_of i) ≤ 4 := by
                    have hc_le3 : ∀ i : Fin s, c_of i ≤ 3 := fun i => by
                      dsimp only [c_of]; rw [Fin.sum_univ_three]; split_ifs <;> omega
                    have h4_le2 : ∀ i : Fin s, (T i).card = 4 → c_of i ≤ 2 := by
                      intro i hi4
                      have hnot2 : T i ∉ Bad 2 := by
                        intro hB2
                        have hB1 := hmono 1 2 (by decide) hB2
                        have hpre_a : A.preimage (T i) [a] ∈ Bad 1 := by
                          have hm := (Finset.mem_filter.mp hB2).2
                          have hcard := (horbit 2 (T i) hB2 [a] (by simp)).1
                          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, ?_⟩
                          rintro ⟨u, hul, hug⟩; apply hm.2.2
                          refine ⟨u ++ [a], by simp; omega, ?_⟩; rw [← Aut.preimage_append]; omega
                        have hnot0 := hBad1_not_i0 (T i) hB1
                        have hnot0_a := hBad1_not_i0 (A.preimage (T i) [a]) hpre_a
                        have hnq := hq0_not (T i) (hmono 0 2 (by decide) hB2)
                        have hper := hBad0_per (T i) (hmono 0 2 (by decide) hB2)
                        have hcs := h_card_S (T i) (hmono 0 2 (by decide) hB2)
                        rw [hi4] at hcs
                        have h03 : cyc 0 ∈ T i ↔ cyc 3 ∈ T i := by
                          have := hper.1; by_cases a1 : cyc 0 ∈ T i <;> by_cases a2 : cyc 3 ∈ T i <;> simp [indQ, a1, a2] at this ⊢
                        have h14 : cyc 1 ∈ T i ↔ cyc 4 ∈ T i := by
                          have := hper.2.1; by_cases a1 : cyc 1 ∈ T i <;> by_cases a2 : cyc 4 ∈ T i <;> simp [indQ, a1, a2] at this ⊢
                        have h25 : cyc 2 ∈ T i ↔ cyc 5 ∈ T i := by
                          have := hper.2.2; by_cases a1 : cyc 2 ∈ T i <;> by_cases a2 : cyc 5 ∈ T i <;> simp [indQ, a1, a2] at this ⊢
                        have hcontra : ∀ r : Fin 3,
                            cyc ⟨r.1, by omega⟩ ∉ T i →
                            cyc ⟨r.1, by omega⟩ ∉ A.preimage (T i) [a] → False := by
                          intro r hr0 hr1
                          rw [Aut.mem_preimage, Aut.eval_singleton, hcyc_step] at hr1
                          fin_cases r
                          · change cyc 0 ∉ T i at hr0
                            change cyc 1 ∉ T i at hr1
                            by_cases b0 : cyc 0 ∈ T i <;> by_cases b1 : cyc 1 ∈ T i <;>
                              by_cases b2 : cyc 2 ∈ T i <;>
                              simp [hnq, b0, b1, b2, h03, h03.symm, h14, h14.symm, h25, h25.symm] at hcs hr0 hr1 ⊢ <;>
                              norm_num at hcs <;> omega
                          · change cyc 1 ∉ T i at hr0
                            change cyc 2 ∉ T i at hr1
                            by_cases b0 : cyc 0 ∈ T i <;> by_cases b1 : cyc 1 ∈ T i <;>
                              by_cases b2 : cyc 2 ∈ T i <;>
                              simp [hnq, b0, b1, b2, h03, h03.symm, h14, h14.symm, h25, h25.symm] at hcs hr0 hr1 ⊢ <;>
                              norm_num at hcs <;> omega
                          · change cyc 2 ∉ T i at hr0
                            change cyc 3 ∉ T i at hr1
                            by_cases b0 : cyc 0 ∈ T i <;> by_cases b1 : cyc 1 ∈ T i <;>
                              by_cases b2 : cyc 2 ∈ T i <;>
                              simp [hnq, b0, b1, b2, h03, h03.symm, h14, h14.symm, h25, h25.symm] at hcs hr0 hr1 ⊢ <;>
                              norm_num at hcs <;> omega
                        exact hcontra i₀ hnot0 hnot0_a
                      dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot2]; split_ifs <;> omega
                    by_cases h4e : (Finset.univ.filter (fun i : Fin s => (T i).card = 4)) = ∅
                    · rw [h4e, Finset.sum_empty, add_zero]
                      by_cases h2e : (Finset.univ.filter (fun i : Fin s => (T i).card = 2)) = ∅
                      · rw [h2e]; simp
                      · obtain ⟨i2, hi2⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
                        have hsing : Finset.univ.filter (fun i : Fin s => (T i).card = 2) = {i2} :=
                          Finset.eq_singleton_iff_unique_mem.mpr ⟨hi2, fun j hj =>
                            hT_inj j i2 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi2).2.symm)⟩
                        rw [hsing, Finset.sum_singleton]; have := hc_le3 i2; omega
                    · obtain ⟨i4, hi4⟩ := Finset.nonempty_iff_ne_empty.mpr h4e
                      have hsing4 : Finset.univ.filter (fun i : Fin s => (T i).card = 4) = {i4} :=
                        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi4, fun j hj =>
                          hT_inj j i4 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi4).2.symm)⟩
                      rw [hsing4, Finset.sum_singleton]
                      by_cases h2e : (Finset.univ.filter (fun i : Fin s => (T i).card = 2)) = ∅
                      · rw [h2e, Finset.sum_empty, zero_add]
                        have := h4_le2 i4 (Finset.mem_filter.mp hi4).2; omega
                      · obtain ⟨i2, hi2⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
                        have hsing2 : Finset.univ.filter (fun i : Fin s => (T i).card = 2) = {i2} :=
                          Finset.eq_singleton_iff_unique_mem.mpr ⟨hi2, fun j hj =>
                            hT_inj j i2 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi2).2.symm)⟩
                        rw [hsing2, Finset.sum_singleton]
                        have hle4 := h4_le2 i4 (Finset.mem_filter.mp hi4).2
                        have hle2 := hc_le3 i2
                        by_cases h4B1 : T i4 ∈ Bad 1
                        · have h2nB2 : T i2 ∉ Bad 2 := fun hB2 =>
                            h_no_both ⟨⟨T i4, h4B1, (Finset.mem_filter.mp hi4).2⟩,
                              ⟨T i2, hB2, (Finset.mem_filter.mp hi2).2⟩⟩
                          have h2le2 : c_of i2 ≤ 2 := by
                            dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [h2nB2]; split_ifs <;> omega
                          omega
                        · have h4nB2 : T i4 ∉ Bad 2 := fun hB2 => h4B1 (hmono 1 2 (by decide) hB2)
                          have h4le1 : c_of i4 ≤ 1 := by
                            dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [h4B1, h4nB2]; split_ifs <;> omega
                          omega
                  change ∑ i : Fin s, c_of i + 2 ≤ Fintype.card Q
                  omega

                · have hq0_in : ∀ S ∈ Bad 0, q₀ ∈ S := by
                    intro S hS; by_contra hnq
                    have h0 := hBad0_shift_le S hS 0
                    have h1 := hBad0_shift_le S hS 1
                    have h2 := hBad0_shift_le S hS 2
                    have hm := (Finset.mem_filter.mp hS).2
                    have hcs := h_card_S S hS
                    norm_num [Fin.sum_univ_three, add_assoc, hnq] at h0 h1 h2
                    by_cases b0 : cyc 0 ∈ S <;> by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                      simp only [b0, b1, b2, hnq, ↓reduceIte] at h0 h1 h2 hcs <;>
                      first | omega | linarith
                  have hcard_135 : ∀ S ∈ Bad 0, S.card = 1 ∨ S.card = 3 ∨ S.card = 5 := by
                    intro S hS; have hcs := h_card_S S hS; have hm := (Finset.mem_filter.mp hS).2
                    have hqin := hq0_in S hS; simp only [hqin, ↓reduceIte] at hcs
                    by_cases b0 : cyc 0 ∈ S <;> by_cases b1 : cyc 1 ∈ S <;> by_cases b2 : cyc 2 ∈ S <;>
                      simp only [b0, b1, b2, ↓reduceIte] at hcs <;> omega
                  have hBad2_le1 : (Bad 2).card ≤ 1 := by
                    let m_2 := 5 - d₀
                    by_cases hts2 : t_sat ≤ m_2
                    · have hemp : Bad 2 = ∅ := by
                        rw [Finset.eq_empty_iff_forall_notMem]
                        intro S hS; have hm := (Finset.mem_filter.mp hS).2
                        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
                          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 (by omega))
                        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, hgt3⟩
                        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u,
                            by simp; dsimp only [J, m_2, d₀] at *; omega, hgt⟩
                        · exact hm.2.2 ⟨b :: List.replicate (j_star + 3) a ++ u,
                            by simp; dsimp only [J, m_2, d₀] at *; omega, hgt3⟩
                      rw [hemp]; simp
                    · have hdim2 : Module.finrank ℚ (perpSubspace (krylovChain A a J m_2)) ≤ 2 := by
                        have h1 := finrank_perpSubspace_le (krylovChain A a J m_2)
                        have h2 := hgrow m_2 (by omega); dsimp only [m_2, d₀] at h1 h2 ⊢; omega
                      simpa using card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_2))
                        (by decide : 1 ≤ 2) hdim2 (ones_mem_perpSubspace_krylovChain A a J m_2) (Bad 2)
                        (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, by omega⟩)
                        (fun S hS => (hBad_perp 2 S hS).1) (fun S hS => (hBad_perp 2 S hS).2.2)
                  refine cerny_of_bounded_excess_orbit_flex A hsync 2 Bad hmono horbit ?_ hext_bad
                  intro s T hT_rng hT_inj _
                  let c_of : Fin s → ℕ := fun i => ∑ k : Fin 3, if T i ∈ Bad k then 1 else 0
                  have hsum_35 : ∑ i : Fin s, c_of i =
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 3), c_of i) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 5), c_of i) := by
                    have hzero_other : ∀ i : Fin s, (T i).card ≠ 3 → (T i).card ≠ 5 → c_of i = 0 := by
                      intro i h3 h5
                      have hnot0 : T i ∉ Bad 0 := fun hB => by
                        have h2 := (hT_rng i).1
                        rcases hcard_135 (T i) hB with h | h | h <;> omega
                      have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
                      have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
                      dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
                    rw [← Finset.sum_filter_ne_zero]
                    have hsub : Finset.univ.filter (fun i : Fin s => c_of i ≠ 0) ⊆
                        Finset.univ.filter (fun i : Fin s => (T i).card = 3) ∪
                        Finset.univ.filter (fun i : Fin s => (T i).card = 5) := by
                      intro i hi; have hne := (Finset.mem_filter.mp hi).2
                      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                      by_contra hall; push_neg at hall; exact hne (hzero_other i hall.1 hall.2)
                    have hsum_eq := Finset.sum_subset hsub (fun i _ hni => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni; exact hni)
                    rw [hsum_eq]
                    have hd : Disjoint (Finset.univ.filter (fun i : Fin s => (T i).card = 3))
                        (Finset.univ.filter (fun i : Fin s => (T i).card = 5)) := by
                      rw [Finset.disjoint_left]; intro i h1 h2
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
                    rw [Finset.sum_union hd]
                  have hc_le3 : ∀ i : Fin s, c_of i ≤ 3 := fun i => by
                    dsimp only [c_of]; rw [Fin.sum_univ_three]; split_ifs <;> omega
                  have h35_le5 :
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 3), c_of i) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 5), c_of i) ≤ 5 := by
                    by_cases h3e : (Finset.univ.filter (fun i : Fin s => (T i).card = 3)) = ∅
                    · rw [h3e, Finset.sum_empty, zero_add]
                      by_cases h5e : (Finset.univ.filter (fun i : Fin s => (T i).card = 5)) = ∅
                      · rw [h5e]; simp
                      · obtain ⟨i5, hi5⟩ := Finset.nonempty_iff_ne_empty.mpr h5e
                        have hsing := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi5, fun j hj =>
                          hT_inj j i5 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi5).2.symm)⟩
                        rw [hsing, Finset.sum_singleton]; have := hc_le3 i5; omega
                    · obtain ⟨i3, hi3⟩ := Finset.nonempty_iff_ne_empty.mpr h3e
                      have hsing3 := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi3, fun j hj =>
                        hT_inj j i3 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi3).2.symm)⟩
                      rw [hsing3, Finset.sum_singleton]
                      by_cases h5e : (Finset.univ.filter (fun i : Fin s => (T i).card = 5)) = ∅
                      · rw [h5e, Finset.sum_empty, add_zero]; have := hc_le3 i3; omega
                      · obtain ⟨i5, hi5⟩ := Finset.nonempty_iff_ne_empty.mpr h5e
                        have hsing5 := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi5, fun j hj =>
                          hT_inj j i5 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi5).2.symm)⟩
                        rw [hsing5, Finset.sum_singleton]
                        have hne35 : T i3 ≠ T i5 := fun h => by
                          have h1 := (Finset.mem_filter.mp hi3).2; have h2 := (Finset.mem_filter.mp hi5).2
                          rw [h] at h1; omega
                        have hnot_both : ¬ (T i3 ∈ Bad 2 ∧ T i5 ∈ Bad 2) := by
                          rintro ⟨h1, h2⟩
                          have hsub : ({T i3, T i5} : Finset (Finset Q)) ⊆ Bad 2 := by
                            intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                            rcases hX with rfl | rfl <;> assumption
                          have := Finset.card_le_card hsub
                          rw [Finset.card_pair hne35] at this; omega
                        have hle3 := hc_le3 i3; have hle5 := hc_le3 i5
                        by_cases h3B2 : T i3 ∈ Bad 2
                        · have h5nB2 : T i5 ∉ Bad 2 := fun h => hnot_both ⟨h3B2, h⟩
                          have h5le2 : c_of i5 ≤ 2 := by
                            dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [h5nB2]; split_ifs <;> omega
                          omega
                        · have h3le2 : c_of i3 ≤ 2 := by
                            dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [h3B2]; split_ifs <;> omega
                          omega
                  change ∑ i : Fin s, c_of i + 2 ≤ Fintype.card Q
                  omega
            · apply hfinish_of_le5
              let W' := perpSubspace M₀ ⊓ W_per3
              have hW'_lt : W' < perpSubspace M₀ :=
                lt_of_le_of_ne inf_le_left (fun hEq => hle_per (hEq ▸ inf_le_right))
              have hW'_dim : Module.finrank ℚ W' ≤ 3 := by
                have := Submodule.finrank_lt_finrank_of_lt hW'_lt; omega
              have h1_W' : (fun _ : Q => (1 : ℚ)) ∈ W' := ⟨h1_M₀, ⟨rfl, rfl, rfl⟩⟩
              let Bad_per := (Bad 0).filter (fun S => indQ S ∈ W_per3)
              let Bad_alt := (Bad 0).filter (fun S => indQ S ∉ W_per3)
              have hsplit : Bad_per.card + Bad_alt.card = (Bad 0).card :=
                Finset.card_filter_add_card_filter_not _
              have hper_le3 : Bad_per.card ≤ 3 := by
                have hres := card_noncomp_01_le_pow W' (by decide : 1 ≤ 3) hW'_dim h1_W' Bad_per
                  (fun S hS => by
                    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
                    exact ⟨hm.1, by omega⟩)
                  (fun S hS => ⟨hBad0_M₀ S (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)
                  (fun S hS hSc => (hBad_perp 0 S (Finset.mem_filter.mp hS).1).2.2
                    (Finset.mem_filter.mp hSc).1)
                simpa using hres
              have hq0_ne_cyc : ∀ i : Fin 6, q₀ ≠ cyc i := by
                intro i h
                exact hq₀_notC (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ i))
              have hcyc_ne_q0 : ∀ i : Fin 6, cyc i ≠ q₀ :=
                fun i h => hq0_ne_cyc i h.symm
              have hcyc_eq_iff : ∀ i j : Fin 6, cyc i = cyc j ↔ i = j :=
                fun i j => ⟨fun h => hc_inj h, fun h => congrArg cyc h⟩
              let E₀ : Finset Q := {cyc 0, cyc 2, cyc 4}
              let E₁ : Finset Q := {cyc 1, cyc 3, cyc 5}
              have hE_compl0 : Finset.univ \ E₀ = insert q₀ E₁ := by
                ext q; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  E₀, E₁, Finset.mem_singleton]
                rcases hcov7 q with rfl | ⟨k, rfl⟩
                · simp [hq0_ne_cyc]
                · fin_cases k <;> simp [hcyc_eq_iff, Fin.ext_iff,
                    hcyc_ne_q0] <;> (try norm_num)
              have hE_compl1 : Finset.univ \ E₁ = insert q₀ E₀ := by
                ext q; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  E₀, E₁, Finset.mem_singleton]
                rcases hcov7 q with rfl | ⟨k, rfl⟩
                · simp [hq0_ne_cyc]
                · fin_cases k <;> simp [hcyc_eq_iff, Fin.ext_iff,
                    hcyc_ne_q0] <;> (try norm_num)
              have halt_sub : Bad_alt ⊆ {E₀, insert q₀ E₁, E₁, insert q₀ E₀} := by
                intro S hS
                have hSB := (Finset.mem_filter.mp hS).1
                have hnper := (Finset.mem_filter.mp hS).2
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases hBad0_v6 S hSB with hp | ha0 | ha1
                · exact absurd hp hnper
                · by_cases bq : q₀ ∈ S
                  · right; right; right
                    ext q; rcases hcov7 q with rfl | ⟨k, rfl⟩
                    · simp [bq]
                    · fin_cases k <;> simp [E₀, hcyc_eq_iff, Fin.ext_iff, ha0,
                        hcyc_ne_q0] <;> (try norm_num)
                  · left
                    ext q; rcases hcov7 q with rfl | ⟨k, rfl⟩
                    · simp [bq, E₀, hq0_ne_cyc]
                    · fin_cases k <;> simp [E₀, hcyc_eq_iff, Fin.ext_iff, ha0] <;> (try norm_num)
                · by_cases bq : q₀ ∈ S
                  · right; left
                    ext q; rcases hcov7 q with rfl | ⟨k, rfl⟩
                    · simp [bq]
                    · fin_cases k <;> simp [E₁, hcyc_eq_iff, Fin.ext_iff, ha1,
                        hcyc_ne_q0] <;> (try norm_num)
                  · right; right; left
                    ext q; rcases hcov7 q with rfl | ⟨k, rfl⟩
                    · simp [bq, E₁, hq0_ne_cyc]
                    · fin_cases k <;> simp [E₁, hcyc_eq_iff, Fin.ext_iff, ha1] <;> (try norm_num)
              have halt_le2 : Bad_alt.card ≤ 2 := by
                have hnc : ∀ X ∈ Bad_alt, Finset.univ \ X ∉ Bad_alt := fun X hX hXc =>
                  (hBad_perp 0 X (Finset.mem_filter.mp hX).1).2.2 (Finset.mem_filter.mp hXc).1
                have h1 : (Bad_alt ∩ ({E₀, insert q₀ E₁} : Finset (Finset Q))).card ≤ 1 := by
                  rw [Finset.card_le_one]; intro X hX Y hY
                  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hX hY
                  rcases hX.2 with rfl | rfl <;> rcases hY.2 with rfl | rfl
                  · rfl
                  · exact absurd (hE_compl0 ▸ hY.1) (hnc E₀ hX.1)
                  · exact absurd (hE_compl0 ▸ hX.1) (hnc E₀ hY.1)
                  · rfl
                have h2 : (Bad_alt ∩ ({E₁, insert q₀ E₀} : Finset (Finset Q))).card ≤ 1 := by
                  rw [Finset.card_le_one]; intro X hX Y hY
                  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hX hY
                  rcases hX.2 with rfl | rfl <;> rcases hY.2 with rfl | rfl
                  · rfl
                  · exact absurd (hE_compl1 ▸ hY.1) (hnc E₁ hX.1)
                  · exact absurd (hE_compl1 ▸ hX.1) (hnc E₁ hY.1)
                  · rfl
                have hcov_alt : Bad_alt ⊆
                    (Bad_alt ∩ ({E₀, insert q₀ E₁} : Finset (Finset Q))) ∪
                    (Bad_alt ∩ ({E₁, insert q₀ E₀} : Finset (Finset Q))) := by
                  intro S hS
                  have h4 := halt_sub hS
                  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
                    Finset.mem_singleton] at h4 ⊢
                  rcases h4 with rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨hS, Or.inl rfl⟩
                  · exact Or.inl ⟨hS, Or.inr rfl⟩
                  · exact Or.inr ⟨hS, Or.inl rfl⟩
                  · exact Or.inr ⟨hS, Or.inr rfl⟩
                have hle_u := le_trans (Finset.card_le_card hcov_alt) (Finset.card_union_le _ _)
                omega
              omega

end OrderSixN7

end Cerny.OrderSixCore











