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
# Preimage Blocking Lemma & Sharpened Amortized Balanced Bounds

This module proves the **Same-Cardinality Preimage Blocking Lemma**
(`exists_same_card_pred_in_prev_bad`): for any cycle-balanced synchronizing automaton,
every `S ∈ Bad_k` (`k ≥ 1`) admits `S' ∈ Bad_{k-1}` with `S' ≠ S` and `|S'| = |S|`.

Along any strictly cardinality-increasing chain `T_0, ..., T_{s-1}`, this yields
`|I_{k-1}| + |I_k| ≤ |Bad_{k-1}|` for every `k ≥ 1`, cutting the total amortized penalty
from `∑_k |Bad_k|` down to `∑_{k even} |Bad_k|`:
- Version B (`e = 1`): `n ≥ 5` (giving a ~50-line complete proof of Order 4 without the
  831-line `n = 5` case analysis!).
- Version B (`e = 2`): `n ≥ 10` (closing Order 6 for all `n ≤ 6` and all `n ≥ 10`, leaving
  only `n ∈ {7, 8, 9}`!).
- Version A (arbitrary `e ≥ 1`): `n ≥ 2^(e + 2) - e - 1` (33% reduction over `3 * 2^(e+1) - 2e - 3`).
- Asymptotic all-order bound: `n ≥ max (m + 1) (2^(m - 1) - m + 2)`.
-/

namespace Cerny.PreimageBlocking

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies

/-! ### 1. Same-Cardinality Preimage Blocking Lemma -/

section PreimageBlockingLemma

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

lemma K₀'_inf_ker_aeval_inv {Q α : Type*} [Fintype Q] [DecidableEq Q]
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

private lemma orbit_refl (A : Aut Q α) (a : α) (q : Q) : q ∈ orbit A a q := by
  classical
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨0, rfl⟩

private lemma orbit_symm (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) {q r : Q}
    (hr : r ∈ orbit A a q) : q ∈ orbit A a r := by
  classical
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  obtain ⟨k, hk⟩ := hr
  have hbij_m : ∀ m : ℕ, Function.Bijective (fun x => A.eval x (List.replicate m a)) := fun m => by
    induction m with
    | zero => exact Function.bijective_id
    | succ m ih =>
      have : (fun x => A.eval x (List.replicate (m + 1) a)) =
          (fun x => A.eval x (List.replicate m a)) ∘ (fun x => A.step x a) := by
        ext x; rw [List.replicate_succ]; rfl
      rw [this]; exact ih.comp hbij
  have hnotinj : ¬ Function.Injective
      (fun i : Fin (Fintype.card Q + 1) => A.eval q (List.replicate i.1 a)) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at this; omega
  unfold Function.Injective at hnotinj; push_neg at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ A.eval q (List.replicate d a) = q := by
    have hcancel : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
        A.eval q (List.replicate k₁ a) = A.eval q (List.replicate k₂ a) →
        A.eval q (List.replicate (k₂ - k₁) a) = q := by
      intro k₁ k₂ hlt hEq
      apply (hbij_m k₁).1
      dsimp only
      rw [← Aut.eval_append, ← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hEq.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hij_eq⟩
    · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hij_eq.symm⟩
  obtain ⟨d, hd1, hd_eq⟩ := hex_d
  have hmul : ∀ t : ℕ, A.eval q (List.replicate (t * d) a) = q := fun t => by
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.succ_mul, List.replicate_add, Aut.eval_append, iht, hd_eq]
  have hle : k ≤ (k + 1) * d := by nlinarith
  refine ⟨(k + 1) * d - k, ?_⟩
  rw [← hk, ← Aut.eval_append, ← List.replicate_add, Nat.add_sub_cancel' hle, hmul]

private lemma orbit_trans (A : Aut Q α) (a : α) {p q r : Q}
    (hpq : q ∈ orbit A a p) (hqr : r ∈ orbit A a q) : r ∈ orbit A a p := by
  classical
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hpq hqr ⊢
  obtain ⟨k₁, hk₁⟩ := hpq
  obtain ⟨k₂, hk₂⟩ := hqr
  exact ⟨k₁ + k₂, by rw [List.replicate_add, Aut.eval_append, hk₁, hk₂]⟩

private lemma orbit_eq_of_mem (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) {q r : Q}
    (hr : r ∈ orbit A a q) : orbit A a r = orbit A a q := by
  ext x
  exact ⟨fun hx => orbit_trans A a hr hx,
    fun hx => orbit_trans A a (orbit_symm A hbij hr) hx⟩

private lemma card_preimage_eq_of_a_inv (A : Aut Q α) {a : α}
    (hbal : IsCycleBalanced A a) {S : Finset Q}
    (hinv : A.preimage S [a] = S) (b : α) :
    (A.preimage S [b]).card = S.card := by
  classical
  have hstep_mem : ∀ q ∈ S, A.step q a ∈ S := by
    intro q hq
    have h1 : q ∈ A.preimage S [a] := hinv.symm ▸ hq
    simpa [Aut.mem_preimage] using h1
  have horb_sub : ∀ q ∈ S, orbit A a q ⊆ S := by
    intro q hq r hr
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨k, rfl⟩ := hr
    induction k with
    | zero => simpa using hq
    | succ k ihk =>
      rw [List.replicate_succ', Aut.eval_append]
      exact hstep_mem _ ihk
  let Orbs : Finset (Finset Q) := S.image (orbit A a)
  have hOrbs_disj : (Orbs : Set (Finset Q)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨q₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    rw [← orbit_eq_of_mem A hbal.1 hx₁, orbit_eq_of_mem A hbal.1 hx₂]
  have hS_eq : S = Orbs.biUnion id := by
    ext q
    simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hq; exact ⟨orbit A a q, ⟨q, hq, rfl⟩, orbit_refl A a q⟩
    · rintro ⟨_, ⟨p, hpS, rfl⟩, hqp⟩; exact horb_sub p hpS hqp
  have hpre_eq : A.preimage S [b] = Orbs.biUnion (fun O => A.preimage O [b]) := by
    ext q
    simp only [Aut.mem_preimage, Finset.mem_biUnion]
    rw [hS_eq, Finset.mem_biUnion]
    simp only [id_eq]
  have hpre_disj : (Orbs : Set (Finset Q)).PairwiseDisjoint (fun O => A.preimage O [b]) := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    exact Finset.disjoint_left.mp (hOrbs_disj hO₁ hO₂ hne)
      ((Aut.mem_preimage A).mp hq₁) ((Aut.mem_preimage A).mp hq₂)
  rw [hpre_eq, Finset.card_biUnion hpre_disj]
  conv_rhs => rw [hS_eq, Finset.card_biUnion hOrbs_disj]
  refine Finset.sum_congr rfl fun O hO => ?_
  rcases Finset.mem_image.mp hO with ⟨q, _, rfl⟩
  exact hbal.2 b q

/-- **Same-Cardinality Preimage Blocking Lemma:**
For any cycle-balanced synchronizing automaton and any proper nonempty subset `S`
requiring extension length `> L` (`L ≥ 1`), there exists `S' ≠ S` of the exact same
cardinality requiring extension length `> L - 1`. -/
theorem exists_same_card_pred_in_prev_bad [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) {a : α} (hbal : IsCycleBalanced A a)
    {L : ℕ} (hL : 1 ≤ L) {S : Finset Q} (hS1 : 1 ≤ S.card) (hSlt : S.card < Fintype.card Q)
    (hno : ¬ ∃ w : List α, w.length ≤ L ∧ S.card < (A.preimage S w).card) :
    ∃ S' : Finset Q, S' ≠ S ∧ S'.card = S.card ∧
      ¬ ∃ w : List α, w.length ≤ L - 1 ∧ S'.card < (A.preimage S' w).card := by
  have hpred_ok : ∀ (σ : α), A.preimage S [σ] ≠ S → (A.preimage S [σ]).card = S.card →
      ∃ S' : Finset Q, S' ≠ S ∧ S'.card = S.card ∧
        ¬ ∃ w : List α, w.length ≤ L - 1 ∧ S'.card < (A.preimage S' w).card := by
    intro σ hne hcard
    refine ⟨A.preimage S [σ], hne, hcard, ?_⟩
    rintro ⟨w, hwl, hwg⟩
    apply hno
    refine ⟨w ++ [σ], by simp; omega, ?_⟩
    rw [← Aut.preimage_append]
    omega
  by_cases ha_inv : A.preimage S [a] = S
  · have hex_b : ∃ b : α, A.preimage S [b] ≠ S := by
      by_contra hall; push_neg at hall
      have hfix_all : ∀ w : List α, A.preimage S w = S := fun w => by
        induction w with
        | nil => exact A.preimage_nil S
        | cons σ rest ih =>
          rw [show σ :: rest = [σ] ++ rest from rfl, ← Aut.preimage_append, ih, hall σ]
      obtain ⟨w₀, hw₀⟩ := hsync
      rw [Aut.isSyncWord_iff_exists_eval_eq] at hw₀
      obtain ⟨c₀, hc₀⟩ := hw₀
      have hEq := hfix_all w₀
      by_cases hc : c₀ ∈ S
      · have huniv : A.preimage S w₀ = Finset.univ := by ext q; simp [hc₀ q, hc]
        rw [huniv] at hEq
        have := congrArg Finset.card hEq; rw [Finset.card_univ] at this; omega
      · have hemp : A.preimage S w₀ = ∅ := by ext q; simp [hc₀ q, hc]
        rw [hemp] at hEq
        have := congrArg Finset.card hEq; rw [Finset.card_empty] at this; omega
    obtain ⟨b, hb_ne⟩ := hex_b
    exact hpred_ok b hb_ne (card_preimage_eq_of_a_inv A hbal ha_inv b)
  · have hcard_a : (A.preimage S [a]).card = S.card := by
      refine Finset.card_bij (fun q _ => A.step q a)
        (fun q hq => by simpa [Aut.mem_preimage] using hq)
        (fun _ _ _ _ h => hbal.1.1 h) ?_
      intro r hr
      obtain ⟨q, hq⟩ := hbal.1.2 r
      exact ⟨q, by simp [Aut.mem_preimage, hq, hr], hq⟩
    exact hpred_ok a ha_inv hcard_a

end PreimageBlockingLemma

/-! ### 2. Paired-Sum Bound & Sharpened Amortized Assembly -/

section BlockingAssembly

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- If `f k ≤ g k` and `f k + f (k+1) ≤ g k` for all `k`, then `∑ k, f k ≤ ∑_{k even} g k`. -/
lemma sum_paired_le_even : ∀ (e : ℕ) (f g : Fin (e + 1) → ℕ),
    (∀ k : Fin (e + 1), f k ≤ g k) →
    (∀ k : Fin e, f k.castSucc + f k.succ ≤ g k.castSucc) →
    ∑ k : Fin (e + 1), f k ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0), g k := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro f g hle hpair
    rcases e with _ | _ | e'
    · rw [Fin.sum_univ_one]
      have h0 : Finset.univ.filter (fun k : Fin 1 => k.1 % 2 = 0) = {0} := by
        ext k; rw [Fin.eq_zero k]; simp
      rw [h0, Finset.sum_singleton]; exact hle 0
    · rw [Fin.sum_univ_two]
      have h0 : Finset.univ.filter (fun k : Fin 2 => k.1 % 2 = 0) = {0} := by
        ext k; fin_cases k <;> simp
      rw [h0, Finset.sum_singleton]
      exact hpair 0
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      let f' : Fin (e' + 1) → ℕ := fun k => f k.succ.succ
      let g' : Fin (e' + 1) → ℕ := fun k => g k.succ.succ
      have hih := ih e' (by omega) f' g' (fun k => hle k.succ.succ) (fun k => hpair k.succ.succ)
      have h01 : f 0 + f (0 : Fin (e' + 2)).succ ≤ g 0 := by
        simpa using hpair 0
      have hfilt_eq :
          Finset.univ.filter (fun k : Fin (e' + 3) => k.1 % 2 = 0) =
            insert 0 ((Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0)).image
              (fun k : Fin (e' + 1) => k.succ.succ)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hk
          by_cases hk0 : k.1 = 0
          · left; exact Fin.ext hk0
          · right
            have heven : Even k.1 := Nat.even_iff.mpr hk
            obtain ⟨t, ht⟩ := heven
            have hk2 : 2 ≤ k.1 := by
              rw [ht]
              have ht_pos : 1 ≤ t := by
                by_contra h
                have ht0 : t = 0 := by omega
                subst t
                exact False.elim (hk0 (by simpa using ht))
              omega
            have hsub_even : Even (k.1 - 2) := by
              have heven : Even k.1 := Nat.even_iff.mpr hk
              obtain ⟨t, ht⟩ := heven
              rw [ht]
              exact ⟨t - 1, by omega⟩
            refine ⟨⟨k.1 - 2, by omega⟩, Nat.even_iff.mp hsub_even, Fin.ext (by simp; omega)⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · simp
          · simp; omega
      have h0_not : (0 : Fin (e' + 3)) ∉
          (Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0)).image
            (fun k : Fin (e' + 1) => k.succ.succ) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j _ hEq
        have := congrArg Fin.val hEq; simp at this
      rw [hfilt_eq, Finset.sum_insert h0_not, Finset.sum_image (fun x _ y _ h =>
        Fin.succ_injective _ (Fin.succ_injective _ h))]
      change f 0 + (f (0 : Fin (e' + 2)).succ + ∑ k : Fin (e' + 1), f' k) ≤
        g 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0), g' k
      omega

/-- **Tight Amortized Assembly with Preimage Blocking:**
Only needs `∑_{k even} |Bad k| + 2 ≤ Fintype.card Q`! -/
theorem cerny_of_bounded_excess_blocking [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hblock : ∀ k : Fin e, ∀ S ∈ Bad k.succ,
      ∃ S' ∈ Bad k.castSucc, S' ≠ S ∧ S'.card = S.card)
    (hcard_even : ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0),
        (Bad k).card + 2 ≤ Fintype.card Q)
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
            subst i
            simp [T', ws']
            change T 0 = A.preimage S u
            exact hT0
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
            subst i
            simp [T']
            rw [hT0]
            exact hu_gt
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
            subst i
            simp [ws', T', hT0]
            rw [Finset.card_filter]
            exact hu_len
          · have hi0 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
            have hcne : i.castSucc.1 ≠ 0 := hi
            have h2 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.1 - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
            have hcastT : T' i.castSucc = T ⟨i.1 - 1, by omega⟩ := by
              dsimp only [T']
              rw [dif_neg (by simpa using hi)]
              exact congrArg T h2
            have hlen := hTlen ⟨i.1 - 1, by omega⟩
            have hcastEq : T (⟨i.1 - 1, by omega⟩ : Fin s).castSucc =
                T ⟨i.1 - 1, by omega⟩ := congrArg T h2
            rw [hcastEq] at hlen
            have hws : ws' i = ws ⟨i.1 - 1, by omega⟩ := by
              dsimp only [ws']
              rw [dif_neg hi]
            rw [hcastT, hws]
            exact hlen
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
  have hT_inj : Function.Injective (fun i : Fin s => T i.castSucc) :=
    fun i j h => hT_card_inj i j (congrArg Finset.card h)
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
  let I : Fin (e + 1) → Finset (Fin s) := fun k =>
    Finset.univ.filter (fun i : Fin s => T i.castSucc ∈ Bad k)
  have hI_le : ∀ k : Fin (e + 1), (I k).card ≤ (Bad k).card := fun k => by
    calc (I k).card = ((I k).image (fun i : Fin s => T i.castSucc)).card :=
          (Finset.card_image_of_injective _ hT_inj).symm
      _ ≤ (Bad k).card := Finset.card_le_card fun X hX => by
          rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
  have hI_pair : ∀ k : Fin e, (I k.castSucc).card + (I k.succ).card ≤ (Bad k.castSucc).card := by
    intro k
    let Aset := (I k.castSucc).image (fun i : Fin s => T i.castSucc)
    have hA_card : Aset.card = (I k.castSucc).card := Finset.card_image_of_injective _ hT_inj
    have hA_sub : Aset ⊆ Bad k.castSucc := fun X hX => by
      rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    let shadow : Fin s → Finset Q := fun i =>
      if h : T i.castSucc ∈ Bad k.succ then
        (hblock k (T i.castSucc) h).choose
      else ∅
    have hshadow_spec : ∀ i ∈ I k.succ,
        shadow i ∈ Bad k.castSucc ∧ shadow i ≠ T i.castSucc ∧
          (shadow i).card = (T i.castSucc).card := by
      intro i hi
      have hm : T i.castSucc ∈ Bad k.succ := (Finset.mem_filter.mp hi).2
      dsimp only [shadow]; rw [dif_pos hm]
      exact (hblock k (T i.castSucc) hm).choose_spec
    let Bset := (I k.succ).image shadow
    have hB_card : Bset.card = (I k.succ).card := by
      refine Finset.card_image_of_injOn fun i hi j hj hEq => ?_
      have hci := (hshadow_spec i hi).2.2
      have hcj := (hshadow_spec j hj).2.2
      exact hT_card_inj i j (by rw [← hci, hEq, hcj])
    have hB_sub : Bset ⊆ Bad k.castSucc := fun X hX => by
      rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
      exact (hshadow_spec i hi).1
    have hdisj : Disjoint Aset Bset := by
      rw [Finset.disjoint_left]
      intro X hXA hXB
      rcases Finset.mem_image.mp hXA with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hXB with ⟨i, hi, hEq⟩
      have hsp := hshadow_spec i hi
      have hij : i = j := hT_card_inj i j (by rw [← hsp.2.2, hEq])
      subst hij
      exact hsp.2.1 hEq
    have hle := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hle
    exact hle
  have hsum_I : ∑ k : Fin (e + 1), (I k).card ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0), (Bad k).card :=
    sum_paired_le_even e (fun k => (I k).card) (fun k => (Bad k).card) hI_le hI_pair
  have hsum_ws : ∑ i : Fin s, (ws i).length ≤ s * (n - 1) + ∑ k : Fin (e + 1), (I k).card := by
    calc ∑ i : Fin s, (ws i).length
        ≤ ∑ i : Fin s, ((n - 1) + ∑ k : Fin (e + 1), if T i.castSucc ∈ Bad k then 1 else 0) :=
          Finset.sum_le_sum fun i _ => hTlen i
      _ = s * (n - 1) + ∑ k : Fin (e + 1), (I k).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro k _; rw [Finset.card_filter]
  have hs' : s * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hs_le
  have harith : 1 + (n - 2) * (n - 1) + (n - 2) = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]; ring
  change 1 + ∑ i : Fin s, (ws i).length ≤ (n - 1) ^ 2
  omega

end BlockingAssembly

/-! ### 3. Sharpened Master Theorems A & B (`n ≥ 5` for B(1), `n ≥ 10` for B(2), `2^(e+2)-e-1` for A(e)) -/

section TightMasters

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

private lemma exp_bound_B (e : ℕ) : e + 3 ≤ 2 ^ (e + 2) := by
  induction e with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma sum_even_versionA_eq : ∀ e : ℕ,
    ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0),
      (if k.1 = e then 1 else (2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1)) =
      2 ^ (e + 2) - e - 3 := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases e with _ | _ | e'
    · decide
    · decide
    · have hfilt : Finset.univ.filter (fun k : Fin (e' + 3) => k.1 % 2 = 0) =
          insert 0 ((Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0)).image
            (fun k : Fin (e' + 1) => k.succ.succ)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hk
          by_cases hk0 : k.1 = 0
          · left; exact Fin.ext hk0
          · right
            have heven : Even k.1 := Nat.even_iff.mpr hk
            obtain ⟨t, ht⟩ := heven
            have hk2 : 2 ≤ k.1 := by
              rw [ht]
              have ht_pos : 1 ≤ t := by
                by_contra h
                have ht0 : t = 0 := by omega
                subst t
                exact False.elim (hk0 (by simpa using ht))
              omega
            have hsub_even : Even (k.1 - 2) := by
              have heven : Even k.1 := Nat.even_iff.mpr hk
              obtain ⟨t, ht⟩ := heven
              rw [ht]
              exact ⟨t - 1, by omega⟩
            refine ⟨⟨k.1 - 2, by omega⟩, Nat.even_iff.mp hsub_even, Fin.ext (by simp; omega)⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · simp
          · simp; omega
      have h0_not : (0 : Fin (e' + 3)) ∉
          (Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0)).image
            (fun k : Fin (e' + 1) => k.succ.succ) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j _ hEq; have := congrArg Fin.val hEq; simp at this
      rw [hfilt, Finset.sum_insert h0_not, Finset.sum_image (fun x _ y _ h =>
        Fin.succ_injective _ (Fin.succ_injective _ h))]
      have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0),
          (if k.succ.succ.1 = e' + 2 then 1
           else (2 ^ (1 + (e' + 2) - k.succ.succ.1) - 1) + (2 ^ ((e' + 2) - k.succ.succ.1) - 1)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (e' + 1) => k.1 % 2 = 0),
          (if k.1 = e' then 1 else (2 ^ (1 + e' - k.1) - 1) + (2 ^ (e' - k.1) - 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.val_succ]
        by_cases hk : k.1 = e'
        · have hk2 : k.1 + 1 + 1 = e' + 2 := by omega
          simp [hk, hk2]
        · have hk2 : k.1 + 1 + 1 ≠ e' + 2 := by omega
          simp only [hk, hk2, ↓reduceIte]
          have he1 : 1 + (e' + 2) - (k.1 + 1 + 1) = 1 + e' - k.1 := by omega
          have he2 : (e' + 2) - (k.1 + 1 + 1) = e' - k.1 := by omega
          rw [he1, he2]
      rw [htail, ih e' (by omega)]
      simp only [Fin.val_zero, show (0 : ℕ) ≠ e' + 2 by omega, ↓reduceIte, Nat.sub_zero]
      have hp1 : 2 ^ (e' + 4) = 4 * 2 ^ (e' + 2) := by
        rw [show e' + 4 = (e' + 2) + 2 by omega, pow_add]; ring
      have hp2 : 2 ^ (e' + 3) = 2 * 2 ^ (e' + 2) := by rw [pow_succ, mul_comm]
      have hge : e' + 3 ≤ 2 ^ (e' + 2) := exp_bound_B e'
      have h1 : 1 + (e' + 2) = e' + 3 := by omega
      have hge16 : e' + 5 ≤ 2 ^ (e' + 4) := by omega
      have hp0 : 2 ^ (e' + 1 + 1) = 2 ^ (e' + 2) := by congr 1
      rw [h1, hp0, hp1, hp2]
      zify [hge, hge16]
      omega

/-- **Tight Arbitrary-Excess Master Theorem (Version B with Preimage Blocking):**
- `e = 1`: needs `n ≥ 5` (down from `n ≥ 6`!).
- `e = 2`: needs `n ≥ 10` (down from `n ≥ 13`!).
- General `e ≥ 1`: needs `∑_{k even ≤ e} (2^(1 + e - k) - 1) + 2 ≤ n`. -/
theorem master_balanced_version_B_excess_tight [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbal : IsCycleBalanced A a)
    (J D e : ℕ) (he : 1 ≤ e)
    (hspan : K₀' A a ≤ Submodule.span ℚ
      {x | ∃ (b : α) (j : ℕ), b ≠ a ∧ j ≤ J ∧ x = ρ A (b :: List.replicate j a)})
    (c : Fin (D + 1) → ℚ)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hc0_pos : 0 < c 0) (hc_sum : ∑ j : Fin (D + 1), c j = 1)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    (hJ_lt : J + 1 ≤ Module.finrank ℚ (K₀' A a))
    (hexcess : D + J ≤ Module.finrank ℚ (K₀' A a) + e)
    (hroom : Module.finrank ℚ (K₀' A a) + e + 2 ≤ Fintype.card Q)
    (hn_even : ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0),
        (2 ^ (1 + e - k.1) - 1) + 2 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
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
  have hBad_card : ∀ k : Fin (e + 1), (Bad k).card ≤ 2 ^ (1 + e - k.1) - 1 := by
    intro k
    let m_k := n + k.1 - 2 - (d₀ + e)
    by_cases hts : t_sat ≤ m_k
    · have hemp : Bad k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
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
        intro S hS; have hm := (Finset.mem_filter.mp hS).2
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
  have hblock : ∀ k : Fin e, ∀ S ∈ Bad k.succ,
      ∃ S' ∈ Bad k.castSucc, S' ≠ S ∧ S'.card = S.card := by
    intro k S hS
    have hm := (Finset.mem_filter.mp hS).2
    have hL : 1 ≤ n + k.succ.1 - 1 := by dsimp only [n]; omega
    obtain ⟨S', hne, hcard, hno'⟩ :=
      exists_same_card_pred_in_prev_bad A hsync hbal hL hm.1 hm.2.1 hm.2.2
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ S', by omega, by omega, ?_⟩, hne, hcard⟩
    have hsub : n + k.succ.1 - 1 - 1 = n + k.castSucc.1 - 1 := by simp only [Fin.val_succ, Fin.val_castSucc]; dsimp only [n]; omega
    rwa [hsub] at hno'
  have hcard_even : ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0),
      (Bad k).card + 2 ≤ Fintype.card Q := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0))
      fun k _ => hBad_card k
    omega
  refine cerny_of_bounded_excess_blocking A hsync e Bad hblock hcard_even ?_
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
          dsimp only [idxSet]
          rw [Finset.card_image_of_injective]
          · simp
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        have hsub_idx : idxSet ⊆ Finset.univ.filter (fun i : Fin (e + 1) => S ∈ Bad i) := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          have hxm : x.1 < m := Finset.mem_range.mp x.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) hxm ⟨by omega, hnot⟩
        calc m = idxSet.card := hcard_idx.symm
          _ ≤ _ := Finset.card_le_card hsub_idx
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

/-- **Tight Arbitrary-Excess Master Theorem (Version A with Preimage Blocking):**
Cuts the threshold from `3 * 2^(e + 1) - 2 * e - 3` down to **`2^(e + 2) - e - 1`**
for EVERY `e ≥ 1` (`e = 1 ⇒ n ≥ 6`, `e = 2 ⇒ n ≥ 13`, `e = 3 ⇒ n ≥ 28`, ...)! -/
theorem master_balanced_version_A_excess_tight [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbal : IsCycleBalanced A a)
    (D e : ℕ) (hD : 1 ≤ D) (he : 1 ≤ e) (c : Fin (D + 1) → ℚ)
    (hc_pos : ∀ j, 0 < c j) (hc_sum : ∑ j : Fin (D + 1), c j = 1)
    (hann : ∀ x ∈ K₀' A a, ∑ j : Fin (D + 1), c j • R A (List.replicate j.1 a) x = 0)
    (hexcess : D ≤ Module.finrank ℚ (K₀' A a) + e)
    (hroom : Module.finrank ℚ (K₀' A a) + e + 2 ≤ Fintype.card Q)
    (hn_ge : 2 ^ (e + 2) - e - 1 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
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
  have hBad_bound : ∀ k : Fin (e + 1),
      (Bad k).card ≤ if k.1 = e then 1 else (2 ^ (1 + e - k.1) - 1) + (2 ^ (e - k.1) - 1) := by
    intro k
    by_cases hke : k.1 = e
    · simp only [hke, ↓reduceIte]
      let m_e := n - 2 - d₀
      by_cases hts : t_sat ≤ m_e
      · have hemp : Bad k = ∅ := by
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
        have hprop : ∀ S ∈ Bad k, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
          have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
        have hmem_and_nc : ∀ S ∈ Bad k,
            indQ S ∈ perpSubspace (krylovChain A a J m_e) ∧ Finset.univ \ S ∉ Bad k := by
          intro S hS; have hm := (Finset.mem_filter.mp hS).2
          obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
            right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
          have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n + k.1 - 1 := by
            simp; dsimp only [J, d₀, n] at *; omega
          rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
          · exact absurd ⟨b :: List.replicate j_star a ++ u, hw0_len, hgt⟩ hm.2.2
          · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
            have ht'_ge : m_e + 1 ≤ t' := by
              by_contra hlt
              exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
                by simp; dsimp only [m_e, d₀, n] at *; omega, hjgt⟩
            have hperp := ht'_prev (by omega)
            refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
            intro _ _; exact ⟨b :: List.replicate j_star a ++ u, hw0_len, hcgt⟩
        simpa using card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_e))
          (by decide : 1 ≤ 2) hdim2 (ones_mem_perpSubspace_krylovChain A a J m_e)
          (Bad k) hprop (fun S hS => (hmem_and_nc S hS).1) (fun S hS => (hmem_and_nc S hS).2)
    · simp only [hke, ↓reduceIte]
      have hk_lt : k.1 < e := by omega
      let m_k := n + k.1 - 2 - (d₀ + e)
      let m_k1 := n + k.1 - 1 - (d₀ + e)
      by_cases hts : t_sat ≤ m_k
      · have hemp : Bad k = ∅ := by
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
        · have hdimW : Module.finrank ℚ (perpSubspace (krylovChain A a J m_k)) ≤ 2 + e - k.1 := by
            have h1 := finrank_perpSubspace_le (krylovChain A a J m_k)
            have h2 := hgrow m_k (by omega)
            dsimp only [m_k, d₀, n] at h1 h2 hroom ⊢; omega
          have hprop : ∀ S ∈ Bad k, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
            have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
          have hmem_nc : ∀ S ∈ Bad k,
              indQ S ∈ perpSubspace (krylovChain A a J m_k) ∧ Finset.univ \ S ∉ Bad k := by
            intro S hS; have hm := (Finset.mem_filter.mp hS).2
            obtain ⟨t', b, j_star, u, ht'_le, ht'_prev, hb, hj, hu_len, hu_eq, hne⟩ :=
              right_krylov_chain_detect A hbij J hspan (hsat_not_perp S hm.1 hm.2.1)
            have hw0_len : (b :: List.replicate j_star a ++ u).length ≤ n + k.1 - 1 := by
              simp; dsimp only [J, m_k1, d₀, n] at *; omega
            rcases hext_from_det S b j_star u hb hj hu_eq hne with hgt | ⟨hcgt, j, hjgt⟩
            · exact absurd ⟨b :: List.replicate j_star a ++ u, hw0_len, hgt⟩ hm.2.2
            · have hjD : j.1 ≤ D := Nat.le_of_lt_succ j.2
              have ht'_ge : m_k + 1 ≤ t' := by
                by_contra hlt
                exact hm.2.2 ⟨b :: List.replicate j.1 a ++ u,
                  by simp; dsimp only [m_k, d₀, n] at *; omega, hjgt⟩
              have hperp := ht'_prev (by omega)
              refine ⟨fun x hx => hperp x (krylovChain_mono A a J (by omega) hx), ?_⟩
              simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
              intro _ _; exact ⟨b :: List.replicate j_star a ++ u, hw0_len, hcgt⟩
          have h1 := card_noncomp_01_le_pow (perpSubspace (krylovChain A a J m_k))
            (by omega : 1 ≤ 2 + e - k.1) hdimW
            (ones_mem_perpSubspace_krylovChain A a J m_k) (Bad k) hprop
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
          have hprop : ∀ S ∈ Bad k, 1 ≤ S.card ∧ S.card < Fintype.card Q := fun S hS => by
            have hm := (Finset.mem_filter.mp hS).2; exact ⟨hm.1, hm.2.1⟩
          have hinfo : ∀ S ∈ Bad k,
              indQ S ∈ perpSubspace (krylovChain A a J m_k) ∧
              (Finset.univ \ S ∈ Bad k → indQ S ∈ perpSubspace (krylovChain A a J m_k1)) := by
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
            (ones_mem_perpSubspace_krylovChain A a J m_k1) (Bad k) hprop
            (fun S hS => (hinfo S hS).1) (fun S hS => (hinfo S hS).2)
          have hs1 : 2 + e - k.1 - 1 = 1 + e - k.1 := by omega
          have hs2 : 2 + e - k.1 - 2 = e - k.1 := by omega
          rwa [hs1, hs2] at hres
  have hblock : ∀ k : Fin e, ∀ S ∈ Bad k.succ,
      ∃ S' ∈ Bad k.castSucc, S' ≠ S ∧ S'.card = S.card := by
    intro k S hS; have hm := (Finset.mem_filter.mp hS).2
    have hL : 1 ≤ n + k.succ.1 - 1 := by dsimp only [n]; omega
    obtain ⟨S', hne, hcard, hno'⟩ :=
      exists_same_card_pred_in_prev_bad A hsync hbal hL hm.1 hm.2.1 hm.2.2
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ S', by omega, by omega, ?_⟩, hne, hcard⟩
    have hsub : n + k.succ.1 - 1 - 1 = n + k.castSucc.1 - 1 := by simp only [Fin.val_succ, Fin.val_castSucc]; dsimp only [n]; omega
    rwa [hsub] at hno'
  have hcard_even : ∑ k ∈ Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0),
      (Bad k).card + 2 ≤ Fintype.card Q := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin (e + 1) => k.1 % 2 = 0))
      fun k _ => hBad_bound k
    rw [sum_even_versionA_eq e] at h1
    have hge : e + 3 ≤ 2 ^ (e + 2) := exp_bound_B e
    omega
  refine cerny_of_bounded_excess_blocking A hsync e Bad hblock hcard_even ?_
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
        by_contra hlt; have hm0 : m = 0 := by omega
        apply hm_not; have : (⟨m, hm_lt⟩ : Fin (e + 1)) = 0 := Fin.ext hm0; rwa [this]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
      obtain ⟨w, hl, hg⟩ := hm_not hS1 hSlt
      have hcnt : m ≤ ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) := by
        rw [← Finset.card_filter]
        let idxSet : Finset (Fin (e + 1)) := (Finset.range m).attach.image
          (fun x => ⟨x.1, by have hxm := Finset.mem_range.mp x.2; omega⟩)
        have hcard_idx : idxSet.card = m := by
          dsimp only [idxSet]
          rw [Finset.card_image_of_injective]
          · simp
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        have hsub_idx : idxSet ⊆ Finset.univ.filter (fun i : Fin (e + 1) => S ∈ Bad i) := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          have hxm : x.1 < m := Finset.mem_range.mp x.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          exact Nat.find_min (⟨k₀.1, k₀.2, hk₀⟩ : ∃ m, P m) hxm ⟨by omega, hnot⟩
        calc m = idxSet.card := hcard_idx.symm
          _ ≤ _ := Finset.card_le_card hsub_idx
      exact ⟨w, by dsimp only [n] at hl ⊢; omega, hg⟩

end TightMasters

/-! ### 4. Immediate Payoffs: Sharper All-Order Bound & Order 6 for `n ≤ 6` and `n ≥ 10` -/

section Payoffs

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma versionB_thresh_mono {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    2 ^ (e₁ + 2) - e₁ - 1 ≤ 2 ^ (e₂ + 2) - e₂ - 1 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hp : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ, mul_comm]
    have hge : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
    simp only [Nat.succ_eq_add_one, Nat.add_assoc] at *
    have hp' : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = k + 3 by omega, hp]
    rw [hp']
    omega

private lemma m_le_two_pow_sub (k : ℕ) : k + 4 ≤ 2 ^ (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- **Sharpened Asymptotic Černý Bound for EVERY Composite Order `m ≥ 2`:**
Improves `3 * 2^(m - 2) - 2*m + 3` down to **`2^(m - 1) - m + 2`**! -/
theorem any_order_balanced_cerny_large_n_tight [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (m : ℕ) (hm : 2 ≤ m)
    (hord : ∀ q : Q, A.eval q (List.replicate m a) = q)
    (hbal : IsCycleBalanced A a)
    (hn_room : m + 1 ≤ Fintype.card Q)
    (hn_thresh : 2 ^ (m - 1) - m + 2 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let d₀ := Module.finrank ℚ (K₀' A a)
  have hd₀_pos : 1 ≤ d₀ := one_le_finrank_K₀'_of_isSync A hsync a hbij (by omega)
  by_cases hd1 : d₀ = 1
  · apply antisymmetric_balanced_cerny A hsync a hbij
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
      ext q
      change (∑ p : Q, if A.eval p (List.replicate m a) = q then v p else 0) = v q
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
              ((1 : ℚ) / (m : ℚ)) * v q := fun j => by
            rw [hpow j.1, one_pow, one_smul]; rfl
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
      have he_le : e ≤ m - 3 := by dsimp only [e]; omega
      have hm4 : 4 ≤ m := by omega
      have hmono := versionB_thresh_mono he_le
      have hrew : 2 ^ (m - 3 + 2) - (m - 3) - 1 = 2 ^ (m - 1) - m + 2 := by
        have h1 : m - 3 + 2 = m - 1 := by omega
        have hge : m ≤ 2 ^ (m - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
          simpa using m_le_two_pow_sub k
        rw [h1]; omega
      exact master_balanced_version_A_excess_tight A hsync a hbal (m - 1) e (by omega) he1 c
        hc_pos hc_sum hann (by dsimp only [e, d₀]; omega) (by dsimp only [e, d₀]; omega) (by omega)

/-- **COMPLETE Order-6 Balanced Černý Theorem for `n ≤ 6` and ALL `n ≥ 10`**
(shrinks the remaining open window for Order 6 down to ONLY `n ∈ {7, 8, 9}`!). -/
theorem order_six_balanced_cerny_ge_10 [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 6 a) = q)
    (hbal : IsCycleBalanced A a)
    (hn : Fintype.card Q ≤ 6 ∨ 10 ≤ Fintype.card Q) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  rcases hn with hle6 | hge10
  · exact order_six_balanced_cerny_ge_13 A hsync a hord hbal (Or.inl hle6)
  · by_cases hV6 : V₆ A a = ⊥
    · exact order_six_no_phi6_balanced_cerny A hsync a hord hbal hV6
    · by_cases hV3 : V₃ A a ≠ ⊥
      · exact order_six_phi3_phi6_balanced_cerny A hsync a hord hbal hV3 hV6
      · push_neg at hV3
        by_cases hd4 : 4 ≤ Module.finrank ℚ (K₀' A a)
        · exact order_six_v2_v6_high_dim A hsync a hord hbal hV6 hd4
        · have heven2 : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => k.1 % 2 = 0),
              (2 ^ (1 + 2 - k.1) - 1) = 8 := by decide
          have hV3_eq : V₃ A a = Vp A a 3 := by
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
            have hc : x + R A (List.replicate 3 a) x = 0 := by
              rw [add_comm]
              exact hcube x hx
            rw [← smul_add]
            change (1 / 2 : ℚ) • (x + R A (List.replicate 3 a) x) = 0
            rw [hc, smul_zero]
          have hfr6 : 2 ≤ Module.finrank ℚ (V₆ A a) := by
            have hTW : ∀ x ∈ V₆ A a, R A [a] x ∈ V₆ A a := by
              rw [hV6_eq]
              exact K₀'_inf_ker_aeval_inv A hbij (polyPhi2p 3)
            have hann6 : ∀ x ∈ V₆ A a, Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ) x = 0 := by
              intro x hx
              rw [Polynomial.cyclotomic_six, map_add, map_sub, map_pow, map_one,
                Polynomial.aeval_X, LinearMap.add_apply, LinearMap.sub_apply,
                R_replicate_eq_pow]
              exact hx.2
            have h := natDegree_le_finrank_irred_ker (R A [a]) (V₆ A a) hTW
              (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 6))
              (by rw [Polynomial.natDegree_cyclotomic]; decide)
              hV6 hann6
            have hdeg6 : (Polynomial.cyclotomic 6 ℚ).natDegree = 2 := by
              rw [Polynomial.natDegree_cyclotomic]
              decide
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
            exact master_balanced_version_B_excess_tight A hsync a hbal 1 3 2 (by decide)
              (by simpa using hspan1) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by rw [heven2]; omega)
          · have hV2_pos : 1 ≤ Module.finrank ℚ (V₂ A a) := by
              have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hV2_bot)
              rw [finrank_bot] at hlt; omega
            have hd3 : 3 ≤ Module.finrank ℚ (K₀' A a) := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq (V₂ A a) (V₆ A a)
              rw [hsup, hinf, finrank_bot, add_zero] at h; omega
            have hspan2 := K₀'_span_of_annihilator A a hbij 3 (by decide) c
              (by norm_num [c]) hann_c
            exact master_balanced_version_B_excess_tight A hsync a hbal 2 3 2 (by decide)
              (by simpa using hspan2) c hc_nonneg hc0_pos hc_sum hann_c
              (by omega) (by omega) (by omega) (by rw [heven2]; omega)

end Payoffs

end Cerny.PreimageBlocking
