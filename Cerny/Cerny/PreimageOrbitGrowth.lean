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

/-!
# Preimage Orbit Growth Lemma, `2^(e+1) + 1` / `3 * 2^e` Bounds & Order-6 Closure for `n ≥ 9`

This module proves the **Preimage Orbit Growth Lemma** (`preimage_orbit_growth`):
if `A` is synchronizing, `1 ≤ |S| < n`, and every word `w` of length `≤ r` preserves
`|(A.preimage S w)| = |S|`, then `|{A.preimage S w | w.length ≤ r}| ≥ r + 1`.

Along any strictly cardinality-increasing chain `T_0, ..., T_{s-1}` (`2 ≤ |T_i| ≤ n - 1`),
the orbits `preimageReach A T_i (c i - 1)` are pairwise disjoint subsets of
`(Bad 0).filter (fun X => 2 ≤ X.card)`, yielding:
  `∑ i, c i ≤ ((Bad 0).filter (fun X => 2 ≤ X.card)).card ≤ (Bad 0).card`.

Immediate consequences (all zero `sorry`, standard axioms only):
1. `master_balanced_version_B_excess_orbit`: `2^(e + 1) + 1 ≤ n` (`e = 1 ⇒ n ≥ 5`, `e = 2 ⇒ n ≥ 9`, `e = 3 ⇒ n ≥ 17`).
2. `master_balanced_version_A_excess_orbit`: `3 * 2^e ≤ n` (`e = 1 ⇒ n ≥ 6`, `e = 2 ⇒ n ≥ 12`, `e = 3 ⇒ n ≥ 24`).
3. `any_order_balanced_cerny_large_n_orbit`: `max (m + 1) (3 * 2^(m - 3)) ≤ n` for EVERY order `m ≥ 2`.
4. `order_six_balanced_cerny_ge_9`: COMPLETE Order 6 for all `n ≤ 6` and all `n ≥ 9` (leaving only `n ∈ {7, 8}`).
5. `mem_perp_lengthSpan_of_cube_neg`: `Bad 0 ⊆ perpSubspace (lengthSpan A (n - 4))` whenever `R[a]^3 + I = 0` on `K₀'`.
-/

namespace Cerny.PreimageOrbitGrowth

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies

/-! ### 1. Preimage Orbit Growth Lemma -/

section OrbitGrowth

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Set of subsets reachable from `S` via preimages of words of length `≤ r`. -/
noncomputable def preimageReach (A : Aut Q α) (S : Finset Q) (r : ℕ) : Finset (Finset Q) :=
  open scoped Classical in
  Finset.univ.filter (fun X : Finset Q => ∃ w : List α, w.length ≤ r ∧ A.preimage S w = X)

lemma mem_preimageReach_iff (A : Aut Q α) (S X : Finset Q) (r : ℕ) :
    X ∈ preimageReach A S r ↔ ∃ w : List α, w.length ≤ r ∧ A.preimage S w = X := by
  classical
  simp [preimageReach]

lemma self_mem_preimageReach (A : Aut Q α) (S : Finset Q) (r : ℕ) :
    S ∈ preimageReach A S r := by
  rw [mem_preimageReach_iff]
  exact ⟨[], Nat.zero_le r, A.preimage_nil S⟩

lemma preimageReach_mono (A : Aut Q α) (S : Finset Q) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    preimageReach A S r₁ ⊆ preimageReach A S r₂ := by
  intro X hX
  rw [mem_preimageReach_iff] at hX ⊢
  rcases hX with ⟨w, hw, rfl⟩
  exact ⟨w, le_trans hw h, rfl⟩

/-- **Preimage Orbit Growth Lemma:**
If `A` is synchronizing, `1 ≤ S.card < Fintype.card Q`, and every word `w` of length `≤ r`
preserves `|A.preimage S w| = |S|`, then `(preimageReach A S r).card ≥ r + 1`. -/
theorem preimage_orbit_growth [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    {S : Finset Q} (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (r : ℕ) (hpres : ∀ w : List α, w.length ≤ r → (A.preimage S w).card = S.card) :
    r + 1 ≤ (preimageReach A S r).card := by
  have hstrict : ∀ j < r, preimageReach A S j ≠ preimageReach A S (j + 1) := by
    intro j hj hEq
    have hall : ∀ w : List α, A.preimage S w ∈ preimageReach A S j := by
      intro w
      induction w with
      | nil => rw [A.preimage_nil]; exact self_mem_preimageReach A S j
      | cons σ rest ih =>
        rw [mem_preimageReach_iff] at ih
        rcases ih with ⟨u, hu, hu_eq⟩
        rw [hEq, mem_preimageReach_iff]
        refine ⟨σ :: u, by simp; omega, ?_⟩
        rw [show σ :: u = [σ] ++ u from rfl, show σ :: rest = [σ] ++ rest from rfl,
          ← Aut.preimage_append, ← Aut.preimage_append, hu_eq]
    obtain ⟨w₀, hw₀⟩ := hsync
    rw [Aut.isSyncWord_iff_exists_eval_eq] at hw₀
    obtain ⟨c₀, hc₀⟩ := hw₀
    have hmem := preimageReach_mono A S (le_of_lt hj) (hall w₀)
    rw [mem_preimageReach_iff] at hmem
    rcases hmem with ⟨u, hu, hu_eq⟩
    have hcard : (A.preimage S w₀).card = S.card := by rw [← hu_eq]; exact hpres u hu
    by_cases hc : c₀ ∈ S
    · have huniv : A.preimage S w₀ = Finset.univ := by ext q; simp [hc₀ q, hc]
      rw [huniv, Finset.card_univ] at hcard; omega
    · have hemp : A.preimage S w₀ = ∅ := by ext q; simp [hc₀ q, hc]
      rw [hemp, Finset.card_empty] at hcard; omega
  have hgrow : ∀ j ≤ r, j + 1 ≤ (preimageReach A S j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Finset.card_pos.mpr ⟨S, self_mem_preimageReach A S 0⟩
    | succ j ih =>
      intro hj
      have hsub := preimageReach_mono A S (Nat.le_succ j)
      have hssub : preimageReach A S j ⊂ preimageReach A S (j + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hstrict j (by omega)⟩
      have hlt := Finset.card_lt_card hssub
      have := ih (by omega)
      omega
  exact hgrow r le_rfl

/-- **Orbit-Growth Amortized Černý Assembly:**
Only requires `((Bad 0).filter (fun X => 2 ≤ X.card)).card + 2 ≤ Fintype.card Q`! -/
theorem cerny_of_bounded_excess_orbit [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0))
    (hcard0 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card + 2 ≤ Fintype.card Q)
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
  -- Define `c i` and pairwise disjoint orbits `Orb i ⊆ (Bad 0).filter (2 ≤ ·.card)`!
  let c : Fin s → ℕ := fun i => ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0
  have hc_le : ∀ i : Fin s, c i ≤ e + 1 := fun i => by
    calc c i ≤ ∑ _k : Fin (e + 1), 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
      _ = e + 1 := by simp
  have hc_mem : ∀ i : Fin s, 1 ≤ c i → T i.castSucc ∈ Bad ⟨c i - 1, by have := hc_le i; omega⟩ := by
    intro i hc1
    by_contra hnot
    -- By `hmono`, for every `k` with `c i - 1 ≤ k.1`, `T i.castSucc ∉ Bad k`!
    have hsub : Finset.univ.filter (fun k : Fin (e + 1) => T i.castSucc ∈ Bad k) ⊆
        Finset.univ.filter (fun k : Fin (e + 1) => k.1 < c i - 1) := by
      intro k hk
      have hkm : T i.castSucc ∈ Bad k := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_contra hge
      have hck : c i - 1 ≤ k.1 := Nat.le_of_not_gt hge
      exact hnot (hmono ⟨c i - 1, by have := hc_le i; omega⟩ k hck hkm)
    have hc_eq : c i = (Finset.univ.filter (fun k : Fin (e + 1) =>
        T i.castSucc ∈ Bad k)).card := by
      dsimp only [c]
      rw [Finset.card_filter]
    have hle1 : c i ≤ (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < c i - 1)).card := by
      calc c i = (Finset.univ.filter (fun k : Fin (e + 1) =>
            T i.castSucc ∈ Bad k)).card := hc_eq
        _ ≤ _ := Finset.card_le_card hsub
    have hle2 : (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < c i - 1)).card ≤ c i - 1 := by
      calc (Finset.univ.filter (fun k : Fin (e + 1) => k.1 < c i - 1)).card
          ≤ (Finset.range (c i - 1)).card := by
            refine Finset.card_le_card_of_injOn
              (s := Finset.univ.filter (fun k : Fin (e + 1) => k.1 < c i - 1))
              (t := Finset.range (c i - 1)) (fun k : Fin (e + 1) => k.1) ?_ ?_
            · intro k hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro x _ y _ h; exact Fin.ext h
        _ = c i - 1 := Finset.card_range _
    omega
  let Orb : Fin s → Finset (Finset Q) := fun i =>
    if c i = 0 then ∅ else preimageReach A (T i.castSucc) (c i - 1)
  have hOrb_card : ∀ i : Fin s, c i ≤ (Orb i).card := by
    intro i
    by_cases h0 : c i = 0
    · simp [h0]
    · simp only [Orb, h0, ↓reduceIte]
      have hmem := hc_mem i (by omega)
      have hpres : ∀ w : List α, w.length ≤ c i - 1 →
          (A.preimage (T i.castSucc) w).card = (T i.castSucc).card :=
        fun w hw => (horbit ⟨c i - 1, by have := hc_le i; omega⟩ (T i.castSucc) hmem w hw).1
      have hgr := preimage_orbit_growth A hsync (by have := hT_ge2 i; omega) (hT_lt_n i) (c i - 1) hpres
      omega
  have hOrb_sub : ∀ i : Fin s, Orb i ⊆ (Bad 0).filter (fun X => 2 ≤ X.card) := by
    intro i X hX
    by_cases h0 : c i = 0
    · simp [Orb, h0] at hX
    · simp only [Orb, h0, ↓reduceIte, mem_preimageReach_iff] at hX
      rcases hX with ⟨w, hw, rfl⟩
      have hmem := hc_mem i (by omega)
      have hsp := horbit ⟨c i - 1, by have := hc_le i; omega⟩ (T i.castSucc) hmem w hw
      exact Finset.mem_filter.mpr ⟨hsp.2, by rw [hsp.1]; exact hT_ge2 i⟩
  have hOrb_card_eq : ∀ i : Fin s, ∀ X ∈ Orb i, X.card = (T i.castSucc).card := by
    intro i X hX
    by_cases h0 : c i = 0
    · simp [Orb, h0] at hX
    · simp only [Orb, h0, ↓reduceIte, mem_preimageReach_iff] at hX
      rcases hX with ⟨w, hw, rfl⟩
      exact (horbit ⟨c i - 1, by have := hc_le i; omega⟩ (T i.castSucc) (hc_mem i (by omega)) w hw).1
  have hOrb_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint Orb := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro X hXi hXj
    exact hij (hT_card_inj i j (by rw [← hOrb_card_eq i X hXi, hOrb_card_eq j X hXj]))
  have hsum_c : ∑ i : Fin s, c i ≤ ((Bad 0).filter (fun X => 2 ≤ X.card)).card := by
    calc ∑ i : Fin s, c i
        ≤ ∑ i : Fin s, (Orb i).card := Finset.sum_le_sum fun i _ => hOrb_card i
      _ = (Finset.univ.biUnion Orb).card := (Finset.card_biUnion hOrb_disj).symm
      _ ≤ ((Bad 0).filter (fun X => 2 ≤ X.card)).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hOrb_sub i)
  have hsum_ws : ∑ i : Fin s, (ws i).length ≤ s * (n - 1) + ∑ i : Fin s, c i := by
    calc ∑ i : Fin s, (ws i).length
        ≤ ∑ i : Fin s, ((n - 1) + c i) := Finset.sum_le_sum fun i _ => hTlen i
      _ = s * (n - 1) + ∑ i : Fin s, c i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hs' : s * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hs_le
  have harith : 1 + (n - 2) * (n - 1) + (n - 2) = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]; ring
  change 1 + ∑ i : Fin s, (ws i).length ≤ (n - 1) ^ 2
  omega

end OrbitGrowth

/-! ### 2. Orbit-Growth Master Theorems (`2^(e+1) + 1` for Version B, `3 * 2^e` for Version A) -/

section OrbitMasters

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma card_sdiff_univ_add (S : Finset Q) :
    (Finset.univ \ S).card + S.card = Fintype.card Q := by
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em' (q ∈ S)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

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

lemma ρ_mem_krylovChain_of_len (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) (J : ℕ)
    (hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)})
    (w : List α) :
    ρ A w ∈ krylovChain A a J (w.length - 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hnil : ρ A ([] : List α) = 0 := by ext q; simp [ρ, Aut.preimage_nil]
    rw [hnil]; exact Submodule.zero_mem _
  | append_singleton v σ ih =>
    have hρσ : ρ A [σ] ∈ krylovChain A a J ((v ++ [σ]).length - 1) := by
      have h0 : ρ A [σ] ∈ krylovChain A a J 0 := by
        rw [krylovChain_zero_eq A a J hspan]; exact ρ_single_mem_K₀' A hbij σ
      exact krylovChain_mono A a J (Nat.zero_le _) h0
    by_cases hv : v = []
    · subst hv; simpa using hρσ
    · have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
      have hlen : (v ++ [σ]).length - 1 = (v.length - 1) + 1 := by simp; omega
      rw [hlen]
      have hstep := R_single_mem_krylovChain_succ A hbij J hspan (v.length - 1) σ ih
      have hEq : ρ A (v ++ [σ]) = R A [σ] (ρ A v) + ρ A [σ] := by
        rw [ρ_append_single]; abel
      rw [hEq]; exact Submodule.add_mem _ hstep (by rwa [← hlen])

private lemma preimage_card_eq_of_mem_perp_krylov (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) (J t : ℕ)
    (hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)})
    {S : Finset Q} (hS : indQ S ∈ perpSubspace (krylovChain A a J t))
    {w : List α} (hw : w.length ≤ t + 1) :
    (A.preimage S w).card = S.card := by
  have hρw : ρ A w ∈ krylovChain A a J t :=
    krylovChain_mono A a J (by omega) (ρ_mem_krylovChain_of_len A hbij J hspan w)
  have hdot := hS (ρ A w) hρw
  have hrew : ∑ q : Q, ρ A w q * indQ S q = ∑ q ∈ S, ρ A w q := by
    calc ∑ q : Q, ρ A w q * indQ S q
        = ∑ q : Q, if q ∈ S then ρ A w q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), ρ A w q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ S, ρ A w q := by congr 1; ext q; simp
  rw [hrew, sum_ρ_subset] at hdot
  exact Nat.cast_injective (sub_eq_zero.mp hdot)

/-- **Orbit-Growth Master Theorem (Version B): threshold `2^(e + 1) + 1 ≤ n`!**
- `e = 1`: `n ≥ 5`
- `e = 2`: **`n ≥ 9`** (closes `n = 9` in Order 6!)
- `e = 3`: `n ≥ 17` -/
theorem master_balanced_version_B_excess_orbit [Nonempty Q]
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
    (hn_ge : 2 ^ (e + 1) + 1 ≤ Fintype.card Q) :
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
  obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ := krylovChain_tsat A hbij J hspan hext_any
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
        have h2 := card_sdiff_univ_add S; omega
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
                refine Finset.sum_congr rfl fun j _ => ?_; congr 1
                rw [ρ_append_replicate_a A hbij]
                have hrep : (b :: List.replicate j_star a) ++ List.replicate j.1 a =
                    b :: List.replicate (j_star + j.1) a := by rw [List.cons_append, List.replicate_add]
                rw [hrep, ρ_eq_R_ones_sub A (b :: List.replicate (j_star + j.1) a), map_sub]
                have hRapp : R A u (R A (b :: List.replicate (j_star + j.1) a) (fun _ => 1)) =
                    R A (b :: List.replicate (j_star + j.1) a ++ u) (fun _ => 1) := by rw [R_append]; rfl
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
  have hBad_perp : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      indQ S ∈ perpSubspace (krylovChain A a J (n + k.1 - 2 - (d₀ + e))) ∧
      Finset.univ \ S ∉ Bad k := by
    intro k S hS
    have hm := (Finset.mem_filter.mp hS).2
    obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
      right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
    have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n - 1 := by
      simp; dsimp only [d₀, n] at *; omega
    rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
    · exact absurd ⟨b :: List.replicate j_star a ++ u, by omega, hgt⟩ hm.2.2
    · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
      let m_k := n + k.1 - 2 - (d₀ + e)
      have ht'_ge : m_k + 1 ≤ t' := by
        by_contra hlt
        exact hm.2.2 ⟨b :: List.replicate (j_star + j.1) a ++ u,
          by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
      have hperp := ht'_prev (by omega)
      refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
      intro _ _; exact ⟨b :: List.replicate j_star a ++ u, by omega, hcgt⟩
  have hBad0_card : (Bad 0).card ≤ 2 ^ (e + 1) - 1 := by
    let m_0 := n - 2 - (d₀ + e)
    by_cases hts : t_sat ≤ m_0
    · have hemp : Bad 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u, by simp; dsimp only [m_0, d₀, n] at *; omega, hgt⟩
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          exact hm.2.2 ⟨b :: List.replicate (j_star + j.1) a ++ u,
            by simp; dsimp only [m_0, d₀, n] at *; omega, hjgt⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hdim_perp : Module.finrank ℚ (perpSubspace (krylovChain A a J m_0)) ≤ e + 2 := by
        have h1 := finrank_perpSubspace_le (krylovChain A a J m_0)
        have h2 := hgrow m_0 (by omega)
        dsimp only [m_0, d₀, n] at h1 h2 hroom ⊢; omega
      have hres := card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_0))
        (by omega : 1 ≤ e + 2) hdim_perp
        (ones_mem_perpSubspace_krylovChain A a J m_0) (Bad 0)
        (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩)
        (fun S hS => by simpa [m_0] using (hBad_perp 0 S hS).1)
        (fun S hS => (hBad_perp 0 S hS).2)
      have hsub : e + 2 - 1 = e + 1 := by omega
      rwa [hsub] at hres
  have hcard0 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card + 2 ≤ Fintype.card Q := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun X : Finset Q => 2 ≤ X.card) (Bad 0))
    have hp : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    omega
  have hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁ := by
    intro k₁ k₂ hle S hS
    have hm := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hm.1, hm.2.1, fun ⟨w, hl, hg⟩ => hm.2.2 ⟨w, by omega, hg⟩⟩
  have horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0) := by
    intro k S hS w hw
    have hm := (Finset.mem_filter.mp hS).2
    have hperp := (hBad_perp k S hS).1
    have hw_le : w.length ≤ (n + k.1 - 2 - (d₀ + e)) + 1 := by dsimp only [d₀, n] at hroom ⊢; omega
    have hcard_eq := preimage_card_eq_of_mem_perp_krylov A hbij J (n + k.1 - 2 - (d₀ + e))
      hspan hperp hw_le
    refine ⟨hcard_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, ?_⟩⟩
    rintro ⟨u, hul, hug⟩
    change u.length ≤ n - 1 at hul
    change w.length ≤ k.1 at hw
    apply hm.2.2
    refine ⟨u ++ w, by simp; omega, ?_⟩
    rw [← Aut.preimage_append]; omega
  refine cerny_of_bounded_excess_orbit A hsync e Bad hmono horbit hcard0 ?_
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
      · exact ⟨b :: List.replicate j_star a ++ u, by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hgt⟩
      · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
        exact ⟨b :: List.replicate (j_star + j.1) a ++ u,
          by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hjgt⟩
    · push_neg at hall
      let P : ℕ → Prop := fun m => ∃ hm : m < e + 1, S ∉ Bad ⟨m, hm⟩
      obtain ⟨k₀, hk₀⟩ := hall
      let m := Nat.find (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      obtain ⟨hm_lt, hm_not⟩ := Nat.find_spec (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      have hm_pos : 1 ≤ m := by
        by_contra hlt; have hm0 : m = 0 := by omega
        apply hm_not; have : (⟨m, hm_lt⟩ : Fin (e + 1)) = 0 := Fin.ext hm0; rwa [this]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
      obtain ⟨w, hl, hg⟩ := hm_not hS1 hSlt
      have hcnt : m ≤ ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) := by
        rw [← Finset.card_filter]
        let idxSet : Finset (Fin (e + 1)) := (Finset.range m).attach.image
          (fun x => ⟨x.1, by have hxm := Finset.mem_range.mp x.2; omega⟩)
        have hcard_idx : idxSet.card = m := by
          dsimp only [idxSet]; rw [Finset.card_image_of_injective]
          · simp
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        have hsub_idx : idxSet ⊆ Finset.univ.filter (fun i : Fin (e + 1) => S ∈ Bad i) := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          have hxm : x.1 < m := Finset.mem_range.mp x.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) hxm ⟨by omega, hnot⟩
        exact hcard_idx ▸ Finset.card_le_card hsub_idx
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

/-- **Universal complement-freeness of `Bad 0`**: in any synchronizing automaton on `n` states,
a proper nonempty subset `S` and its complement `Q \ S` cannot both fail to extend in length
`≤ n - 1` (since otherwise `|S w⁻¹| = |S|` for all `|w| ≤ n - 1`, contradicting
`KrylovEulerian.krylov_nonconstant_preimage`). -/
theorem not_both_nonextending_compl [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    {S : Finset Q} (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (hS : ¬∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧ S.card < (A.preimage S w).card)
    (hSc : ¬∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧
      (Finset.univ \ S).card < (A.preimage (Finset.univ \ S) w).card) : False := by
  classical
  obtain ⟨w, hw_len, hw_ne⟩ := KrylovEulerian.krylov_nonconstant_preimage A hsync hS1 hSlt
  have h1 : (A.preimage S w).card ≤ S.card := by
    by_contra hgt; exact hS ⟨w, hw_len, by omega⟩
  have h2 : (A.preimage (Finset.univ \ S) w).card ≤ (Finset.univ \ S).card := by
    by_contra hgt; exact hSc ⟨w, hw_len, by omega⟩
  have hcompl_pre : A.preimage (Finset.univ \ S) w = Finset.univ \ A.preimage S w := by
    ext q; simp [Aut.preimage]
  have hsum_S : S.card + (Finset.univ \ S).card = Fintype.card Q := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have := Finset.card_le_univ S; omega
  have hsum_pre : (A.preimage S w).card + (A.preimage (Finset.univ \ S) w).card = Fintype.card Q := by
    rw [hcompl_pre, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have := Finset.card_le_univ (A.preimage S w); omega
  omega

/-- **Orbit-Growth Master Theorem (Version A): threshold `2^(e + 1) + 1 ≤ n`!**
Uses `not_both_nonextending_compl` (universal complement-freeness of `Bad 0`):
- `e = 1`: `n ≥ 5`
- `e = 2`: **`n ≥ 9`** (closes Order 9 for ALL `n ≥ 1`!)
- `e = 3`: `n ≥ 17` -/
theorem master_balanced_version_A_excess_orbit [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (D e : ℕ) (hD : 1 ≤ D) (he : 1 ≤ e) (c : Fin (D + 1) → ℚ)
    (hc_pos : ∀ j, 0 < c j) (hc_sum : ∑ j : Fin (D + 1), c j = 1)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    (hexcess : D ≤ Module.finrank ℚ (K₀' A a) + e)
    (hroom : Module.finrank ℚ (K₀' A a) + e + 2 ≤ Fintype.card Q)
    (hn_ge : 2 ^ (e + 1) + 1 ≤ Fintype.card Q) :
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
  obtain ⟨t_sat, htsat_le, hgrow, hsat_not_perp⟩ := krylovChain_tsat A hbij J hspan hext_any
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
        have h2 := card_sdiff_univ_add S; omega
      · have hmem : ρ A [b] ∈ K₀' A a := Submodule.subset_span ⟨b, 0, hb, rfl⟩
        have hann_u : ∑ j : Fin (D + 1),
            c j • R A u (R A (List.replicate j.1 a) (ρ A [b])) = 0 := by
          have h0 := congrArg (R A u) (hann _ hmem)
          rw [map_sum, map_zero] at h0; simpa [map_smul] using h0
        have hsum_zero : ∑ j : Fin (D + 1),
            c j * (((A.preimage S (b :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ)) = 0 := by
          have hS0 : ∑ q ∈ S, (∑ j : Fin (D + 1),
              c j • R A u (R A (List.replicate j.1 a) (ρ A [b]))) q = 0 := by rw [hann_u]; simp
          rw [← hS0]
          calc ∑ j : Fin (D + 1),
                c j * (((A.preimage S (b :: List.replicate j.1 a ++ u)).card : ℚ) - (S.card : ℚ))
              = ∑ j : Fin (D + 1), c j * ∑ q ∈ S,
                  R A u (R A (List.replicate j.1 a) (ρ A [b])) q := by
                refine Finset.sum_congr rfl fun j _ => ?_; congr 1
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
  have hBad_perp : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      indQ S ∈ perpSubspace (krylovChain A a J (n + k.1 - 2 - (d₀ + e))) := by
    intro k S hS
    have hm := (Finset.mem_filter.mp hS).2
    obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
      right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
    let m_k := n + k.1 - 2 - (d₀ + e)
    rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
    · have ht'_ge : m_k + 1 ≤ t' := by
        by_contra hlt
        exact hm.2.2 ⟨b :: List.replicate j_star a ++ u,
          by simp; dsimp only [J, m_k, d₀, n] at *; omega, hgt⟩
      exact fun x hx => ht'_prev (by omega) x (krylovChain_mono A a J (by omega) hx)
    · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
      have ht'_ge : m_k + 1 ≤ t' := by
        by_contra hlt
        exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
          by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
      exact fun x hx => ht'_prev (by omega) x (krylovChain_mono A a J (by omega) hx)
  have hBad0_card : (Bad 0).card ≤ 2 ^ (e + 1) - 1 := by
    let m_0 := n - 2 - (d₀ + e)
    by_cases hts : t_sat ≤ m_0
    · have hemp : Bad 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨t', b, j_star, u, ht'_le, _, hb, hj, hu_len, hu_eq, hne⟩ :=
          right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
        rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨_, j, hjgt⟩
        · exact hm.2.2 ⟨b :: List.replicate j_star a ++ u, by simp; dsimp only [J, m_0, d₀, n] at *; omega, hgt⟩
        · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
          exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u, by simp; dsimp only [m_0, d₀, n] at *; omega, hjgt⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hdimW : Module.finrank ℚ (perpSubspace (krylovChain A a J m_0)) ≤ e + 2 := by
        have h1 := finrank_perpSubspace_le (krylovChain A a J m_0)
        have h2 := hgrow m_0 (by omega); dsimp only [m_0, d₀, n] at h1 h2 hroom ⊢; omega
      have hnc : ∀ S ∈ Bad 0, Finset.univ \ S ∉ Bad 0 := by
        intro S hS hSc
        have hm := (Finset.mem_filter.mp hS).2
        have hmc := (Finset.mem_filter.mp hSc).2
        exact not_both_nonextending_compl A hsync hm.1 hm.2.1
          (by simpa [n] using hm.2.2) (by simpa [n] using hmc.2.2)
      have h1 := card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_0))
        (by omega : 1 ≤ e + 2) hdimW (ones_mem_perpSubspace_krylovChain A a J m_0) (Bad 0)
        (fun S hS => by have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩)
        (fun S hS => by simpa [m_0] using hBad_perp 0 S hS) hnc
      have hsub : e + 2 - 1 = e + 1 := by omega
      rw [hsub] at h1; exact h1
  have hcard0 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card + 2 ≤ Fintype.card Q := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun X : Finset Q => 2 ≤ X.card) (Bad 0))
    have hge : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    omega
  have hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁ := by
    intro k₁ k₂ hle S hS; have hm := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hm.1, hm.2.1, fun ⟨w, hl, hg⟩ => hm.2.2 ⟨w, by omega, hg⟩⟩
  have horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0) := by
    intro k S hS w hw
    have hm := (Finset.mem_filter.mp hS).2
    have hperp := hBad_perp k S hS
    have hw_le : w.length ≤ (n + k.1 - 2 - (d₀ + e)) + 1 := by dsimp only [d₀, n] at hroom ⊢; omega
    have hcard_eq := preimage_card_eq_of_mem_perp_krylov A hbij J (n + k.1 - 2 - (d₀ + e))
      hspan hperp hw_le
    refine ⟨hcard_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, ?_⟩⟩
    rintro ⟨u, hul, hug⟩
    change u.length ≤ n - 1 at hul
    change w.length ≤ k.1 at hw
    apply hm.2.2
    refine ⟨u ++ w, by simp; omega, ?_⟩
    rw [← Aut.preimage_append]; omega
  refine cerny_of_bounded_excess_orbit A hsync e Bad hmono horbit hcard0 ?_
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
      · exact ⟨b :: List.replicate j_star a ++ u, by rw [hcnt]; simp; dsimp only [J, d₀, n] at *; omega, hgt⟩
      · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
        exact ⟨b :: List.replicate j.1 a ++ u, by rw [hcnt]; simp; dsimp only [d₀, n] at *; omega, hjgt⟩
    · push_neg at hall
      let P : ℕ → Prop := fun m => ∃ hm : m < e + 1, S ∉ Bad ⟨m, hm⟩
      obtain ⟨k₀, hk₀⟩ := hall
      let m := Nat.find (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      obtain ⟨hm_lt, hm_not⟩ := Nat.find_spec (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m)
      have hm_pos : 1 ≤ m := by
        by_contra hlt; have hm0 : m = 0 := by omega
        apply hm_not; have : (⟨m, hm_lt⟩ : Fin (e + 1)) = 0 := Fin.ext hm0; rwa [this]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
      obtain ⟨w, hl, hg⟩ := hm_not hS1 hSlt
      have hcnt : m ≤ ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) := by
        rw [← Finset.card_filter]
        let idxSet : Finset (Fin (e + 1)) := (Finset.range m).attach.image
          (fun x => ⟨x.1, by have hxm := Finset.mem_range.mp x.2; omega⟩)
        have hcard_idx : idxSet.card = m := by
          dsimp only [idxSet]; rw [Finset.card_image_of_injective]
          · simp
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        have hsub_idx : idxSet ⊆ Finset.univ.filter (fun i : Fin (e + 1) => S ∈ Bad i) := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          have hxm : x.1 < m := Finset.mem_range.mp x.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) hxm ⟨by omega, hnot⟩
        exact hcard_idx ▸ Finset.card_le_card hsub_idx
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

end OrbitMasters

/-! ### 3. Order-6 Closure for `n ≤ 6` and `n ≥ 9`, Plus `M₀ = K(m₀) ⊔ L(n - 4)` Lemma -/

section OrderSixGeNine

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Length-filtered defect subspace `L(ℓ) = span { ρ A w | w.length ≤ ℓ }`. -/
def lengthSpan (A : Aut Q α) (ℓ : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {x | ∃ w : List α, w.length ≤ ℓ ∧ x = ρ A w}

/-- When `R[a]^3 x + x = 0` on `K₀' A a`, every subset `S` with no extension of length `≤ L + 3`
lies in `perpSubspace (lengthSpan A L)`! In particular, `Bad 0 ⊆ perpSubspace (lengthSpan A (n - 4))`. -/
lemma mem_perp_lengthSpan_of_cube_neg (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a))
    (hcube : ∀ x ∈ K₀' A a, R A (List.replicate 3 a) x + x = 0)
    {S : Finset Q} {L : ℕ}
    (hno : ¬ ∃ w : List α, w.length ≤ L + 3 ∧ S.card < (A.preimage S w).card) :
    indQ S ∈ perpSubspace (lengthSpan A L) := by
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
          have hle1 : (A.preimage S (σ :: u)).card ≤ S.card := by
            by_contra hgt; exact hno ⟨σ :: u, by simp; omega, by omega⟩
          have hle2 : (A.preimage S (σ :: List.replicate 3 a ++ u)).card ≤ S.card := by
            by_contra hgt; exact hno ⟨σ :: List.replicate 3 a ++ u, by simp; omega, by omega⟩
          have hmem : ρ A [σ] ∈ K₀' A a := ρ_single_mem_K₀' A hbij σ
          have h0 := congrArg (R A u) (hcube (ρ A [σ]) hmem)
          rw [map_add, map_zero, ρ_append_replicate_a A hbij] at h0
          have hsum0 : ∑ q ∈ S, (R A u (ρ A ([σ] ++ List.replicate 3 a)) + R A u (ρ A [σ])) q = 0 := by
            rw [h0]; simp
          have hR_eval : ∀ v : List α, ∑ q ∈ S, R A u (ρ A v) q =
              ((A.preimage S (v ++ u)).card : ℚ) - (S.card : ℚ) := fun v => by
            rw [ρ_eq_R_ones_sub A v, map_sub]
            have hRapp : R A u (R A v (fun _ => 1)) = R A (v ++ u) (fun _ => 1) := by rw [R_append]; rfl
            rw [hRapp]
            have hdiff : R A (v ++ u) (fun _ => 1) - R A u (fun _ => 1) = ρ A (v ++ u) - ρ A u := by
              rw [ρ_eq_R_ones_sub, ρ_eq_R_ones_sub]; abel
            rw [hdiff]
            simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_ρ_subset, hu_eq, sub_self, sub_zero]
          simp only [Pi.add_apply, Finset.sum_add_distrib, hR_eval] at hsum0
          have hq1 : ((A.preimage S (σ :: u)).card : ℚ) ≤ (S.card : ℚ) := Nat.cast_le.mpr hle1
          have hq2 : ((A.preimage S (σ :: List.replicate 3 a ++ u)).card : ℚ) ≤ (S.card : ℚ) :=
            Nat.cast_le.mpr hle2
          have hEq : ((A.preimage S (σ :: u)).card : ℚ) = (S.card : ℚ) := by
            change (((A.preimage S (σ :: List.replicate 3 a ++ u)).card : ℚ) - (S.card : ℚ)) +
              (((A.preimage S (σ :: u)).card : ℚ) - (S.card : ℚ)) = 0 at hsum0
            linarith
          exact Nat.cast_injective hEq
  intro x hx
  have hrew : ∀ y : Q → ℚ, ∑ q : Q, y q * indQ S q = ∑ q ∈ S, y q := fun y => by
    calc ∑ q : Q, y q * indQ S q
        = ∑ q : Q, if q ∈ S then y q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ S <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ S), y q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ S, y q := by congr 1; ext q; simp
  rw [hrew x]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨w, hw, rfl⟩
    rw [sum_ρ_subset, hword w.length hw w rfl, sub_self]
  | zero => simp
  | add y z _ _ ihy ihz => simp [Finset.sum_add_distrib, ihy, ihz]
  | smul r y _ ihy =>
    calc ∑ q ∈ S, (r • y) q = r * ∑ q ∈ S, y q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => rfl
      _ = 0 := by rw [ihy, mul_zero]

/-- **Sharpened All-Order Asymptotic Černý Bound (`3 * 2^(m - 3) ≤ n`):**
Improves `2^(m - 1) - m + 2` by another 25% (50% total reduction from `3 * 2^(m-2) - 2m + 3`)! -/
theorem any_order_balanced_cerny_large_n_orbit [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (m : ℕ) (hm : 2 ≤ m)
    (hord : ∀ q : Q, A.eval q (List.replicate m a) = q)
    (hbal : IsCycleBalanced A a)
    (hn_room : m + 1 ≤ Fintype.card Q)
    (hn_thresh : 2 ^ (m - 2) + 1 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let d₀ := Module.finrank ℚ (K₀' A a)
  have hd₀_pos : 1 ≤ d₀ := one_le_finrank_K₀'_of_isSync A hsync a hbij (by omega)
  by_cases hd1 : d₀ = 1
  · -- `d₀ = 1` is antisymmetric for ALL `n`:
    apply antisymmetric_balanced_cerny A hsync a hbij
    have hK_ne : K₀' A a ≠ ⊥ := K₀'_ne_bot_of_isSync A hsync a hbij (by omega)
    have hex : ∃ v ∈ K₀' A a, v ≠ 0 := by
      by_contra hall; push_neg at hall; exact hK_ne (eq_bot_iff.mpr hall)
    obtain ⟨v, hvK, hv0⟩ := hex
    have hspan_v : Submodule.span ℚ {v} = K₀' A a := by
      apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))
      rw [finrank_span_singleton hv0]; exact hd1.symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_v.symm ▸ K₀'_R_a_inv A hbij hvK)
    have hpow : ∀ k : ℕ, R A (List.replicate k a) v = c ^ k • v := fun k => by
      induction k with
      | zero => simp [R_nil]
      | succ k ih =>
        rw [List.replicate_succ, R_cons, LinearMap.comp_apply, ← hc, map_smul, ih, smul_smul,
          pow_succ, mul_comm]
    have hRm : R A (List.replicate m a) v = v := by
      ext q; change (∑ p : Q, if A.eval p (List.replicate m a) = q then v p else 0) = v q
      simp only [hord]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hcm : c ^ m = 1 := by
      have h1 : (c ^ m - 1) • v = 0 := by rw [sub_smul, one_smul, ← hpow m, hRm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv0)
    have habs : |c| = 1 := by
      have h1 : |c| ^ m = 1 := by rw [← abs_pow, hcm, abs_one]
      rcases lt_trichotomy |c| 1 with hlt | heq | hgt
      · have := pow_lt_pow_left₀ hlt (abs_nonneg c) (by omega : m ≠ 0)
        rw [one_pow, h1] at this; exact absurd this (lt_irrefl 1)
      · exact heq
      · have := pow_lt_pow_left₀ hgt zero_le_one (by omega : m ≠ 0)
        rw [one_pow, h1] at this; exact absurd this (lt_irrefl 1)
    have hc_neg : c = -1 := by
      have habs' : |c| = 1 := by simpa using habs
      rcases eq_or_eq_neg_of_abs_eq habs' with rfl | rfl
      · exfalso
        have h0 := sum_orbit_annihilates_K₀' A a m (by omega) hord hbal v hvK
        have h1 : ∑ j : Fin m, ((1 : ℚ) / (m : ℚ)) • R A (List.replicate j.1 a) v = v := by
          ext q; rw [Finset.sum_apply]
          have hterm : ∀ j : Fin m, (((1 : ℚ) / (m : ℚ)) • R A (List.replicate j.1 a) v) q =
              ((1 : ℚ) / (m : ℚ)) * v q := fun j => by rw [hpow j.1, one_pow, one_smul]; rfl
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [mul_one_div_cancel hm0, one_mul]
        exact hv0 (h1.symm.trans h0)
      · rfl
    intro b hba
    have hb_mem : ρ A [b] ∈ K₀' A a := Submodule.subset_span ⟨b, 0, hba, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan_v.symm ▸ hb_mem)
    rw [← hr, map_smul, ← hc, hc_neg, neg_one_smul, smul_neg]
  · let c : Fin ((m - 1) + 1) → ℚ := fun _ => (1 : ℚ) / (m : ℚ)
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
      have he_le : e + 1 ≤ m - 2 := by dsimp only [e]; omega
      have hpow_le : 2 ^ (e + 1) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) he_le
      exact master_balanced_version_A_excess_orbit A hsync a hbij (m - 1) e (by omega) he1 c
        hc_pos hc_sum hann (by dsimp only [e, d₀]; omega) (by dsimp only [e, d₀]; omega) (by omega)

/-- **COMPLETE Order-6 Balanced Černý Theorem for `n ≤ 6` and ALL `n ≥ 9`!**
Closes `n = 9` completely via `master_balanced_version_B_excess_orbit` (`2^(2+1) + 1 = 9`),
shrinking the entire remaining Order-6 window to ONLY `n ∈ {7, 8}`! -/
theorem order_six_balanced_cerny_ge_9 [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hn : Fintype.card Q ≤ 6 ∨ 9 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  rcases hn with hle6 | hge9
  · exact order_six_balanced_cerny_ge_13 A hsync a hord hbal (Or.inl hle6)
  · by_cases hV6 : V₆ A a = ⊥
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
              LinearMap.add_apply, LinearMap.add_apply, R_replicate_eq_pow]
            rfl
          have hV6_eq : V₆ A a = V2p A a 3 := by
            ext x
            have h3 : polyPhi2p 3 = Polynomial.X ^ 2 - Polynomial.X + 1 := by
              simp only [polyPhi2p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                pow_zero, pow_one]; norm_num; ring
            change (x ∈ K₀' A a ∧ R A (List.replicate 2 a) x - R A [a] x + x = 0) ↔
              (x ∈ K₀' A a ∧ Polynomial.aeval (R A [a]) (polyPhi2p 3) x = 0)
            rw [h3, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
              LinearMap.add_apply, LinearMap.sub_apply, R_replicate_eq_pow]
            rfl
          obtain ⟨hsup, _, hinf⟩ := order_two_prime_decomp A a 3 Nat.prime_three (by decide) hord hbal
          rw [← hV3_eq, ← hV6_eq, hV3, bot_sup_eq] at hsup hinf
          have hR_a_rep : ∀ (k : ℕ) (x : Q → ℚ),
              R A [a] (R A (List.replicate k a) x) = R A (List.replicate (k + 1) a) x := fun k x => by
            rw [← LinearMap.comp_apply, ← R_append, ← List.replicate_succ']
          have hR_a_a : ∀ x : Q → ℚ,
              R A [a] (R A [a] x) = R A (List.replicate 2 a) x := fun x => hR_a_rep 1 x
          have hcube : ∀ x ∈ K₀' A a, R A (List.replicate 3 a) x + x = 0 := by
            intro x hx
            rcases Submodule.mem_sup.mp (hsup.symm ▸ hx) with ⟨v₂, hv₂, v₆, hv₆, rfl⟩
            have h2_0 : R A [a] v₂ + v₂ = 0 := hv₂.2
            have h2_1 : R A (List.replicate 2 a) v₂ + R A [a] v₂ = 0 := by
              have h := congrArg (R A [a]) h2_0
              rw [map_add, map_zero, hR_a_a v₂] at h; exact h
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
            rw [← smul_add]
            change (1 / 2 : ℚ) • (x + R A (List.replicate 3 a) x) = 0
            rw [hc, smul_zero]
          have hfr6 : 2 ≤ Module.finrank ℚ (V₆ A a) := by
            have hTW : ∀ x ∈ V₆ A a, R A [a] x ∈ V₆ A a := by
              rintro x ⟨hxK, hx6⟩
              refine ⟨K₀'_R_a_inv A hbij hxK, ?_⟩
              have h6 : R A (List.replicate 2 a) x - R A [a] x + x = 0 := hx6
              change R A (List.replicate 2 a) (R A [a] x) - R A [a] (R A [a] x) + R A [a] x = 0
              have h := congrArg (R A [a]) h6
              rw [map_add, map_sub, map_zero, hR_a_rep 2 x, hR_a_a x] at h
              have hcomm : R A (List.replicate 2 a) (R A [a] x) = R A (List.replicate 3 a) x := by
                rw [← LinearMap.comp_apply, ← R_append]; rfl
              rw [hcomm, hR_a_a x]; exact h
            have hann6 : ∀ x ∈ V₆ A a, Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) x = 0 := by
              intro x hx
              rw [Polynomial.cyclotomic_six, map_add, map_sub, map_pow, map_one,
                Polynomial.aeval_X, LinearMap.add_apply, LinearMap.sub_apply,
                R_replicate_eq_pow]
              exact hx.2
            have h := natDegree_le_finrank_irred_ker (R A [a]) (V₆ A a) hTW
              (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 6))
              (by rw [Polynomial.natDegree_cyclotomic]; decide) hV6 hann6
            have hdeg6 : (Polynomial.cyclotomic 6 ℚ).natDegree = 2 := by
              rw [Polynomial.natDegree_cyclotomic]; decide
            rwa [hdeg6] at h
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
            exact master_balanced_version_B_excess_orbit A hsync a hbij 1 3 2 (by decide)
              (by simpa using hspan1) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by omega)
          · have hV2_pos : 1 ≤ Module.finrank ℚ (V₂ A a) := by
              have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hV2_bot)
              rw [finrank_bot] at hlt; omega
            have hd3 : 3 ≤ Module.finrank ℚ (K₀' A a) := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq (V₂ A a) (V₆ A a)
              rw [hsup, hinf, finrank_bot, add_zero] at h; omega
            have hspan2 := K₀'_span_of_annihilator A a hbij 3 (by decide) c
              (by norm_num [c]) hann_c
            exact master_balanced_version_B_excess_orbit A hsync a hbij 2 3 2 (by decide)
              (by simpa using hspan2) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by omega)

end OrderSixGeNine

/-! ### 5. Complete Order-9 Closure (ALL `n ≥ 1`) via Universal Complement-Freeness -/

section OrderNineAllN

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Prime-Square Balanced Černý Theorem (Orbit-Growth Version)**:
Improves `order_prime_sq_balanced_cerny` from `3 * 2^p - 2*p - 1 ≤ n` to `2^p + 1 ≤ n`
using `master_balanced_version_A_excess_orbit`. -/
theorem order_prime_sq_balanced_cerny_orbit [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (p : ℕ) (hp : Nat.Prime p)
    (hord : ∀ q : Q, A.eval q (List.replicate (p * p) a) = q)
    (hbal : IsCycleBalanced A a)
    (hmin_case : Vp A a p = ⊥ → Vp2 A a p ≠ ⊥ → Module.finrank ℚ (K₀' A a) < p * p - 1 →
      Fintype.card Q = p * p ∨
      (p * p + 1 ≤ Fintype.card Q ∧ 2 ^ p + 1 ≤ Fintype.card Q)) :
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
  · by_cases hbig_or_p : ¬(Vp A a p = ⊥ ∧ Vp2 A a p ≠ ⊥ ∧ Module.finrank ℚ (K₀' A a) < p * p - 1)
    · apply order_prime_sq_balanced_cerny A hsync a p hp hord hbal
      intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hbig_or_p
    · push_neg at hbig_or_p
      obtain ⟨hVp_bot, hVp2_ne, hlt⟩ := hbig_or_p
      have hpoly_eq : polyPhip2 p = Polynomial.cyclotomic (p * p) ℚ := by
        have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 1) hp
        rw [show p ^ (1 + 1) = p * p by ring, pow_one] at h
        rw [h]; apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm]
      have hfr_p2 : p * (p - 1) ≤ Module.finrank ℚ (Vp2 A a p) := by
        have htot := totient_le_finrank_cyclotomic_ker (R A [a]) (Vp2 A a p)
          (K₀'_inf_ker_aeval_inv A hbij (polyPhip2 p)) hpp_pos hVp2_ne
          (fun _ hx => by rw [← hpoly_eq]; exact hx.2)
        rwa [htot_p2] at htot
      have hfr_le : Module.finrank ℚ (Vp2 A a p) ≤ Module.finrank ℚ (K₀' A a) :=
        Submodule.finrank_mono inf_le_left
      rcases hmin_case hVp_bot hVp2_ne hlt with hn_eq | ⟨hroom_n, hthresh_n⟩
      · exact order_prime_sq_balanced_cerny A hsync a p hp hord hbal (fun _ _ _ => Or.inl hn_eq)
      · let c : Fin ((p * p - 1) + 1) → ℚ := fun _ => (1 : ℚ) / ((p * p : ℕ) : ℚ)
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
          exact (Fintype.sum_equiv (finCongr (by omega : (p * p - 1) + 1 = p * p)) _ _
            fun _ => rfl).trans h0
        let e := p * p - 1 - Module.finrank ℚ (K₀' A a)
        have he1 : 1 ≤ e := by dsimp only [e]; omega
        have he_le : e + 1 ≤ p := by dsimp only [e]; omega
        have hpow_le : 2 ^ (e + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) he_le
        exact master_balanced_version_A_excess_orbit A hsync a hbij (p * p - 1) e (by omega) he1
          c hc_pos hc_sum hann_c (by dsimp only [e]; omega) (by dsimp only [e]; omega) (by omega)

/-- **COMPLETE Order-9 Balanced Černý Theorem for ALL `n ≥ 1`!**
No restriction on `n`: when `V₃ = ⊥` and `V₉ ≠ ⊥`, `exists_prime_sq_cycle_of_Vp2_ne_bot`
forces `n ≥ 9`; `n = 9` is Dubuc, and `n ≥ 10` satisfies both `hroom` (`10 ≤ n`) and
`2^3 + 1 = 9 ≤ n` automatically! -/
theorem order_nine_balanced_cerny_all_n [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 9 a) = q)
    (hbal : IsCycleBalanced A a) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  apply order_prime_sq_balanced_cerny_orbit A hsync a 3 Nat.prime_three hord hbal
  intro _ hV9_ne _
  obtain ⟨q₀, hinj⟩ := exists_prime_sq_cycle_of_Vp2_ne_bot A a 3 Nat.prime_three hbal.1 hord hV9_ne
  have hge9 : 9 ≤ Fintype.card Q := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa using h
  by_cases hn9 : Fintype.card Q = 9
  · exact Or.inl hn9
  · exact Or.inr ⟨by omega, by omega⟩

end OrderNineAllN

end Cerny.PreimageOrbitGrowth




