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

/-!
# The Four 4-Atom Partition Lemmas for Order 6 at `n = 8`

Each lemma handles one of the four exhaustive 4-atom partitions of `Q = C ∪ {q₆, q₇}`
inside `V₆^perp` when `|Q| = 8`, `|Bad 0| = 7`, and `Bad 0` contains no singletons:
1. `n8_partition_I_cap`: `{q₆, q₇}, P₀, P₁, P₂`
2. `n8_partition_IIb_contra`: `{q₆}, {q₇}, P_i, C \ P_i`
3. `n8_partition_IIa_cap`: `{q₆}, {q₇}, E₀, E₁`
4. `n8_partition_III_cap`: `{q₆}, P_i ∪ {q₇}, P_{i+1}, P_{i+2}`
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

namespace Cerny.OrderSixN8Parts

open BalancedPermutations KrylovEulerian Cerny.AmortizedBalanced
open Cerny.UniversalBalanced Cerny.BalancedFamilies
open Cerny.PreimageBlocking Cerny.PreimageOrbitGrowth Cerny.OrderSixCore

section Helpers

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Sum of `c_of i` over a cardinality-injective family `T : Fin s → Finset Q` whose
support is restricted to a set of cardinalities `S_cards` with per-cardinality cap `cap`. -/
lemma sum_le_of_card_caps {s : ℕ} (T : Fin s → Finset Q)
    (hT_inj : ∀ i j : Fin s, (T i).card = (T j).card → i = j)
    (c_of : Fin s → ℕ) (S_cards : Finset ℕ) (cap : ℕ → ℕ)
    (hzero : ∀ i : Fin s, (T i).card ∉ S_cards → c_of i = 0)
    (hcap : ∀ i : Fin s, (T i).card ∈ S_cards → c_of i ≤ cap (T i).card) :
    ∑ i : Fin s, c_of i ≤ ∑ k ∈ S_cards, cap k := by
  classical
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card ∈ S_cards),
      (T i).card ∈ S_cards := fun i hi => (Finset.mem_filter.mp hi).2
  have hinj : Set.InjOn (fun i : Fin s => (T i).card)
      ((Finset.univ.filter (fun i : Fin s => (T i).card ∈ S_cards)) : Set (Fin s)) :=
    fun i _ j _ h => hT_inj i j h
  calc ∑ i : Fin s, c_of i
      = ∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card ∈ S_cards), c_of i := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hni
        exact hzero i hni
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card ∈ S_cards), cap (T i).card :=
        Finset.sum_le_sum fun i hi => hcap i (Finset.mem_filter.mp hi).2
    _ = ∑ k ∈ (Finset.univ.filter (fun i : Fin s => (T i).card ∈ S_cards)).image (fun i => (T i).card),
          cap k := (Finset.sum_image (fun i _ j _ h => hT_inj i j h)).symm
    _ ≤ ∑ k ∈ S_cards, cap k := by
        refine Finset.sum_le_sum_of_subset ?_
        intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2

/-- Helper: if `S ∈ Bad 0` and `|w| ≤ 7`, then `∑ q ∈ S, ρ A w q ≤ 0`. -/
lemma sum_ρ_le_zero_of_Bad0 (A : Aut Q α) (Bad0 : Finset (Finset Q))
    (hBad0_no : ∀ S ∈ Bad0, ¬ ∃ w : List α, w.length ≤ 7 ∧ S.card < (A.preimage S w).card)
    {S : Finset Q} (hS : S ∈ Bad0) {w : List α} (hw : w.length ≤ 7) :
    ∑ q ∈ S, ρ A w q ≤ 0 := by
  have hle : (A.preimage S w).card ≤ S.card := by
    by_contra hgt; exact hBad0_no S hS ⟨w, hw, by omega⟩
  rw [sum_ρ_subset]
  linarith [Nat.cast_le (α := ℚ).mpr hle]

/-- Helper: in any synchronizing cycle-balanced automaton, if `q` is a fixed point of `a`,
there exists a letter `b` with `A.step q b ≠ q` (and `A.preimage {q} [b] ≠ {q}`). -/
lemma exists_letter_moving_fixed_point [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    {a : α} (hbal : IsCycleBalanced A a) (hn2 : 2 ≤ Fintype.card Q)
    {q : Q} (hfix : A.step q a = q) :
    ∃ b : α, A.step q b ≠ q ∧ (A.preimage {q} [b]).card = 1 ∧ A.preimage {q} [b] ≠ {q} := by
  classical
  have horb : orbit A a q = {q} := by
    ext x; simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk⟩ => by rw [← hk]; clear hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ', Aut.eval_append, ih]
        simpa [Aut.eval] using hfix,
      fun h => ⟨0, h.symm⟩⟩
  have hcard1 : ∀ σ : α, (A.preimage {q} [σ]).card = 1 := fun σ => by
    rw [← horb]; simpa [horb] using hbal.2 σ q
  have hex : ∃ b : α, A.step q b ≠ q := by
    by_contra hall; push_neg at hall
    have hpre1 : ∀ σ : α, A.preimage {q} [σ] = {q} := fun σ => by
      have hm : q ∈ A.preimage {q} [σ] := by simp [Aut.mem_preimage, hall σ]
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm) (by simp [hcard1 σ])).symm
    have hpre_all : ∀ w : List α, A.preimage {q} w = {q} := fun w => by
      induction w with
      | nil => exact A.preimage_nil {q}
      | cons σ rest ih =>
        rw [show σ :: rest = [σ] ++ rest from rfl, ← Aut.preimage_append, ih, hpre1 σ]
    obtain ⟨w₀, hw₀⟩ := hsync
    rw [Aut.isSyncWord_iff_exists_eval_eq] at hw₀
    obtain ⟨c_s, hc_s⟩ := hw₀
    have hq_eval_all : ∀ w₀ : List α, A.eval q w₀ = q := by
      intro w₀
      induction w₀ with
      | nil => rfl
      | cons σ rest ih => rw [Aut.eval_cons, hall σ, ih]
    have hq_eval : A.eval q w₀ = q := hq_eval_all w₀
    have hcs : c_s = q := (hc_s q).symm.trans hq_eval
    have huniv : A.preimage {q} w₀ = Finset.univ := by ext x; simp [hc_s x, hcs]
    rw [hpre_all w₀] at huniv
    have := congrArg Finset.card huniv; rw [Finset.card_singleton, Finset.card_univ] at this; omega
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, hcard1 b, ?_⟩
  intro hEq
  have hm : q ∈ A.preimage {q} [b] := hEq.symm ▸ Finset.mem_singleton_self q
  exact hb (by simpa [Aut.mem_preimage] using hm)

/-- Helper: evaluating `R A (replicate k a) x` at `q` for bijective `a`. -/
lemma R_bij_eval_n8 (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a)) (k : ℕ) (x : Q → ℚ) (p : Q) :
    R A (List.replicate k a) x (A.eval p (List.replicate k a)) = x p := by
  have hbij_k : Function.Bijective (fun q => A.eval q (List.replicate k a)) := by
    induction k with
    | zero => exact Function.bijective_id
    | succ k ih =>
      have : (fun q => A.eval q (List.replicate (k + 1) a)) =
          (fun q => A.eval q (List.replicate k a)) ∘ (fun q => A.step q a) := by
        ext q; rw [List.replicate_succ]; rfl
      rw [this]; exact ih.comp hbij
  change (∑ r : Q, if A.eval r (List.replicate k a) = A.eval p (List.replicate k a) then x r else 0) = x p
  rw [Finset.sum_eq_single p]
  · simp
  · intro r _ hr; rw [if_neg (fun h => hr (hbij_k.1 h))]
  · intro h; exact absurd (Finset.mem_univ p) h


/-- Sum of `R A [a] v` over `X` equals the sum of `v` over the `a`-preimage. -/
lemma sum_R_preimage (A : Aut Q α) {a : α} (X : Finset Q) (v : Q → ℚ) :
    ∑ q ∈ X, R A [a] v q = ∑ p ∈ A.preimage X [a], v p := by
  calc ∑ q ∈ X, R A [a] v q
      = ∑ q ∈ X, ∑ p : Q, if A.step p a = q then v p else 0 := by
        refine Finset.sum_congr rfl fun q _ => rfl
    _ = ∑ p : Q, ∑ q ∈ X, if A.step p a = q then v p else 0 := Finset.sum_comm
    _ = ∑ p : Q, if A.step p a ∈ X then v p else 0 := by
        refine Finset.sum_congr rfl fun p _ => by
          by_cases h : A.step p a ∈ X
          · rw [if_pos h]
            have hsingle : (∑ q ∈ X, if A.step p a = q then v p else 0) =
                (if A.step p a = A.step p a then v p else 0) := by
              refine Finset.sum_eq_single (s := X)
                (f := fun q => if A.step p a = q then v p else 0) (A.step p a) ?_ ?_
              · intro q hq hne
                exact if_neg (fun heq => hne heq.symm)
              · intro hnot
                exact False.elim (hnot h)
            simpa using hsingle
          · rw [if_neg h]
            exact Finset.sum_eq_zero fun q hq =>
              if_neg (fun heq => h (by simpa [heq] using hq))
    _ = ∑ p ∈ A.preimage X [a], v p := by
        have hfilter : A.preimage X [a] = Finset.univ.filter (fun p => A.step p a ∈ X) := by
          ext p
          simp [Aut.mem_preimage]
        rw [hfilter, Finset.sum_filter]

end Helpers

/-! ### 1. Partition I (`{q₆, q₇}, P₀, P₁, P₂`) -/

section PartitionI

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Partition I (`{q₆, q₇}, P₀, P₁, P₂`):**
Using `w, w ++ [a], w ++ [a, a]` (lengths `5, 6, 7 ≤ 7`), either `(Bad 0).card ≤ 4` (contradiction)
or every `S ∈ Bad 0` has cardinality in `{2, 4, 6}` with one of `{2, 6}` having `cnt ≤ 1`,
yielding `∑ i, c(T i) ≤ 1 + 3 + 2 = 6 = 8 - 2`! -/
lemma n8_partition_I_cap (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a))
    (Bad : Fin 3 → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin 3, k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (hBad0_no : ∀ S ∈ Bad 0, ¬ ∃ w : List α, w.length ≤ 7 ∧ S.card < (A.preimage S w).card)
    (hBad2_le1 : (Bad 2).card ≤ 1)
    (A₀ P₀ P₁ P₂ : Finset Q)
    (hA0_c : A₀.card = 2) (hP0_c : P₀.card = 2) (hP1_c : P₁.card = 2) (hP2_c : P₂.card = 2)
    (hdisj01 : Disjoint A₀ P₀) (hdisj02 : Disjoint A₀ P₁) (hdisj03 : Disjoint A₀ P₂)
    (hdisj12 : Disjoint P₀ P₁) (hdisj13 : Disjoint P₀ P₂) (hdisj23 : Disjoint P₁ P₂)
    (hcov : A₀ ∪ P₀ ∪ P₁ ∪ P₂ = Finset.univ)
    (haA0 : A.preimage A₀ [a] = A₀)
    (haP0 : A.preimage P₀ [a] = P₂) (haP1 : A.preimage P₁ [a] = P₀) (haP2 : A.preimage P₂ [a] = P₁)
    (hBad0_atom : ∀ S ∈ Bad 0,
      ∃ b0 b1 b2 b3 : Bool,
        S = (if b0 then A₀ else ∅) ∪ (if b1 then P₀ else ∅) ∪
            (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅))
    (hBad0_7 : (Bad 0).card = 7)
    (hBad0_ge2 : ∀ S ∈ Bad 0, 2 ≤ S.card)
    (hBad0_lt8 : ∀ S ∈ Bad 0, S.card < 8)
    (w : List α) (hw_len : w.length ≤ 5)
    (hw_ne : (∑ q ∈ A₀, ρ A w q) ≠ 0 ∨ (∑ q ∈ P₀, ρ A w q) ≠ 0 ∨
      (∑ q ∈ P₁, ρ A w q) ≠ 0 ∨ (∑ q ∈ P₂, ρ A w q) ≠ 0) :
    ∀ (s : ℕ) (T : Fin s → Finset Q),
      (∀ i, 2 ≤ (T i).card ∧ (T i).card < 8) →
      (∀ i j, (T i).card = (T j).card → i = j) →
      (∀ i, ∑ k : Fin 3, (if T i ∈ Bad k then 1 else 0) ≤
        ((Bad 0).filter (fun X => X.card = (T i).card)).card) →
      ∑ i : Fin s, (∑ k : Fin 3, if T i ∈ Bad k then 1 else 0) + 2 ≤ 8 := by
  classical
  let z := ∑ q ∈ A₀, ρ A w q
  let x0 := ∑ q ∈ P₀, ρ A w q
  let x1 := ∑ q ∈ P₁, ρ A w q
  let x2 := ∑ q ∈ P₂, ρ A w q
  have htot0 : z + x0 + x1 + x2 = 0 := by
    have h0 := sum_ρ_subset A w Finset.univ
    rw [Aut.preimage_univ, sub_self, ← hcov] at h0
    have hd1 : Disjoint (A₀ ∪ P₀ ∪ P₁) P₂ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj03, hdisj13⟩, hdisj23⟩
    have hd2 : Disjoint (A₀ ∪ P₀) P₁ := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hdisj01] at h0
    exact h0
  -- Sum of `R A [a] v` over any `X` equals sum of `v` over `A.preimage X [a]`!
  have hsum_Ra := sum_R_preimage A (a := a)
  have hshift : ∀ (b0 b1 b2 b3 : Bool),
      let S := (if b0 then A₀ else ∅) ∪ (if b1 then P₀ else ∅) ∪
               (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅)
      S ∈ Bad 0 →
        ((if b0 then z else 0) + (if b1 then x0 else 0) + (if b2 then x1 else 0) + (if b3 then x2 else 0) ≤ 0) ∧
        ((if b0 then z else 0) + (if b1 then x2 else 0) + (if b2 then x0 else 0) + (if b3 then x1 else 0) ≤ 0) ∧
        ((if b0 then z else 0) + (if b1 then x1 else 0) + (if b2 then x2 else 0) + (if b3 then x0 else 0) ≤ 0) := by
    intro b0 b1 b2 b3 S hS
    have hsum_atom : ∀ (f : Q → ℚ), ∑ q ∈ S, f q =
        (if b0 then ∑ q ∈ A₀, f q else 0) + (if b1 then ∑ q ∈ P₀, f q else 0) +
        (if b2 then ∑ q ∈ P₁, f q else 0) + (if b3 then ∑ q ∈ P₂, f q else 0) := by
      intro f
      have hd_sub : ∀ {X Y : Finset Q} (c₁ c₂ : Bool), Disjoint X Y →
          Disjoint (if c₁ then X else ∅) (if c₂ then Y else ∅) := by
        intro X Y c₁ c₂ h; cases c₁ <;> cases c₂ <;> simp [h]
      have hd1 : Disjoint ((if b0 then A₀ else ∅) ∪ (if b1 then P₀ else ∅) ∪ (if b2 then P₁ else ∅))
          (if b3 then P₂ else ∅) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hd_sub _ _ hdisj03, hd_sub _ _ hdisj13⟩, hd_sub _ _ hdisj23⟩
      have hd2 : Disjoint ((if b0 then A₀ else ∅) ∪ (if b1 then P₀ else ∅)) (if b2 then P₁ else ∅) :=
        Finset.disjoint_union_left.mpr ⟨hd_sub _ _ hdisj02, hd_sub _ _ hdisj12⟩
      have hd3 : Disjoint (if b0 then A₀ else ∅) (if b1 then P₀ else ∅) := hd_sub _ _ hdisj01
      dsimp only [S]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
    have h0 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hS (by omega : w.length ≤ 7)
    have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hS (w := w ++ [a]) (by simp; omega)
    have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hS (w := w ++ [a, a]) (by simp; omega)
    rw [show ρ A (w ++ [a]) = R A [a] (ρ A w) from (ρ_append_replicate_a A hbij w 1).symm] at h1
    have hρ2 : ρ A (w ++ [a, a]) = R A [a] (R A [a] (ρ A w)) := by
      have := (ρ_append_replicate_a A hbij w 2).symm
      rw [show List.replicate 2 a = [a] ++ [a] from rfl, R_append, LinearMap.comp_apply] at this
      exact this
    rw [hρ2] at h2
    rw [hsum_atom] at h0 h1 h2
    simp only [hsum_Ra, haA0, haP0, haP1, haP2] at h1 h2
    exact ⟨h0, h1, h2⟩
  -- Pure-sign dichotomy: if NOT pure-sign on `A₀`, at most 4 subsets survive (contradicting `|Bad 0| = 7`)!
  have hpure : (0 < z ∧ x0 ≤ 0 ∧ x1 ≤ 0 ∧ x2 ≤ 0) ∨ (z < 0 ∧ 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2) := by
    by_contra hnp
    let mkS : Bool × Bool × Bool × Bool → Finset Q := fun t =>
      (if t.1 then A₀ else ∅) ∪ (if t.2.1 then P₀ else ∅) ∪
      (if t.2.2.1 then P₁ else ∅) ∪ (if t.2.2.2 then P₂ else ∅)
    let good : Finset (Bool × Bool × Bool × Bool) :=
      if 0 < z then {(false, false, false, false), (true, true, true, true),
        (false, true, true, false), (false, true, false, true),
        (false, false, true, true), (false, true, true, true)}
      else if z < 0 then {(false, false, false, false), (true, true, true, true),
        (true, false, false, false), (true, true, false, false),
        (true, false, true, false), (true, false, false, true)}
      else {(false, false, false, false), (true, true, true, true),
        (true, false, false, false), (false, true, true, true)}
    have hsub : Bad 0 ⊆ good.image mkS := by
      intro S hS
      obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hS
      obtain ⟨h0, h1, h2⟩ := hshift b0 b1 b2 b3 hS
      -- Empty and full unions are included in `good`; the remaining cases are excluded by the shift inequalities.
      exact Finset.mem_image.mpr ⟨(b0, b1, b2, b3), by
        dsimp only [good]
        by_cases hzp : 0 < z
        · simp only [hzp, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          have hx : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
            by_contra ha; push_neg at ha
            apply hnp
            left
            exact ⟨hzp, ha.1, ha.2.1, ha.2.2⟩
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [mkS] at h0 h1 h2 ⊢ <;>
            first | simp | (exfalso; rcases hx with h | h | h <;> linarith)
        · by_cases hzn : z < 0
          · simp only [hzp, hzn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            have hx : x0 < 0 ∨ x1 < 0 ∨ x2 < 0 := by
              by_contra ha; push_neg at ha
              apply hnp
              right
              exact ⟨hzn, ha.1, ha.2.1, ha.2.2⟩
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
              simp [mkS] at h0 h1 h2 ⊢ <;>
              first | simp | (exfalso; rcases hx with h | h | h <;> linarith)
          · have hz0 : z = 0 := by linarith
            simp only [hzp, hzn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            have hx : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 := by
              rcases hw_ne with h | h | h | h
              · exact absurd hz0 h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
              simp [mkS] at h0 h1 h2 ⊢ <;>
              first | simp | (exfalso; rcases hx with h | h | h <;>
                                rcases lt_or_gt_of_ne h with h' | h' <;> linarith)⟩
    -- Wait: to avoid needing `S ≠ ∅` / `S ≠ univ`, check the clean version below!
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hg6 : good.card ≤ 6 := by dsimp only [good]; split_ifs <;> decide
    omega
  -- Now in BOTH pure-sign cases, every `S ∈ Bad 0` has `S.card ∈ {2, 4, 6}`, and ONE of `{2, 6}` has `cnt ≤ 1`!
  -- And `|Bad 2| ≤ 1` guarantees at most ONE of the other two cardinalities has `c = 3`, so `∑ c(T i) ≤ 1 + 3 + 2 = 6`!
  have hcard_atom : ∀ (b0 b1 b2 b3 : Bool),
      ((if b0 then A₀ else ∅) ∪ (if b1 then P₀ else ∅) ∪
       (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅)).card =
      (if b0 then 2 else 0) + (if b1 then 2 else 0) + (if b2 then 2 else 0) + (if b3 then 2 else 0) := by
    intro b0 b1 b2 b3
    have hd_sub : ∀ {X Y : Finset Q} (c₁ c₂ : Bool), Disjoint X Y →
        Disjoint (if c₁ then X else ∅) (if c₂ then Y else ∅) := by
      intro X Y c₁ c₂ h; cases c₁ <;> cases c₂ <;> simp [h]
    have hd1 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd_sub b0 b3 hdisj03, hd_sub b1 b3 hdisj13⟩, hd_sub b2 b3 hdisj23⟩
    have hd2 := Finset.disjoint_union_left.mpr ⟨hd_sub b0 b2 hdisj02, hd_sub b1 b2 hdisj12⟩
    have hd3 := hd_sub b0 b1 hdisj01
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [hA0_c, hP0_c, hP1_c, hP2_c]
  have hBad0_246 : ∀ S ∈ Bad 0, S.card = 2 ∨ S.card = 4 ∨ S.card = 6 := by
    intro S hS
    obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
    have hc := hcard_atom b0 b1 b2 b3
    rw [← hEq] at hc
    have hge2 := hBad0_ge2 S hS
    have hlt8 := hBad0_lt8 S hS
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [hcard_atom] <;> omega
  have hcnt_one : ((Bad 0).filter (fun X => X.card = 6)).card ≤ 1 ∨
      ((Bad 0).filter (fun X => X.card = 2)).card ≤ 1 := by
    rcases hpure with ⟨hzp, hx0, hx1, hx2⟩ | ⟨hzn, hx0, hx1, hx2⟩
    · left
      have hsub : (Bad 0).filter (fun X => X.card = 6) ⊆ {P₀ ∪ P₁ ∪ P₂} := by
        intro S hS; rw [Finset.mem_singleton]
        have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        obtain ⟨h0, h1, h2⟩ := hshift b0 b1 b2 b3 hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          (try simp at h0 h1 h2 hc ⊢) <;>
          first | rfl | omega | linarith
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · right
      have hsub : (Bad 0).filter (fun X => X.card = 2) ⊆ {A₀} := by
        intro S hS; rw [Finset.mem_singleton]
        have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        obtain ⟨h0, h1, h2⟩ := hshift b0 b1 b2 b3 hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          (try simp at h0 h1 h2 hc ⊢) <;>
          first | rfl | omega | linarith
      exact le_trans (Finset.card_le_card hsub) (by simp)
  -- Final assembly: at most 3 cardinalities `{2, 4, 6}`, one capped at `1`, at most one of the other two at `3` (`|Bad 2| ≤ 1`)!
  intro s T hT_rng hT_inj hT_same
  let c_of : Fin s → ℕ := fun i => ∑ k : Fin 3, if T i ∈ Bad k then 1 else 0
  have hc_le3 : ∀ i : Fin s, c_of i ≤ 3 := fun i => by
    dsimp only [c_of]; rw [Fin.sum_univ_three]; split_ifs <;> omega
  have hnot_two_B2 : ∀ i j : Fin s, i ≠ j → ¬ (T i ∈ Bad 2 ∧ T j ∈ Bad 2) := by
    intro i j hij ⟨hi, hj⟩
    have hne : T i ≠ T j := fun h => hij (hT_inj i j (congrArg Finset.card h))
    have hsub : ({T i, T j} : Finset (Finset Q)) ⊆ Bad 2 := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
  have hzero_other : ∀ i : Fin s, (T i).card ∉ ({2, 4, 6} : Finset ℕ) → c_of i = 0 := by
    intro i hni
    have hnot0 : T i ∉ Bad 0 := fun hB => by
      have hc := hBad0_246 (T i) hB
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      rcases hc with h | h | h <;> omega
    have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
    have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
    dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
  -- Split `∑ i, c_of i = (∑_{k=2} c_of) + (∑_{k=4} c_of) + (∑_{k=6} c_of) ≤ 6`:
  have hsum_split : ∑ i : Fin s, c_of i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 2), c_of i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 4), c_of i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = 6), c_of i) := by
    rw [← Finset.sum_filter_ne_zero]
    have hsub : Finset.univ.filter (fun i : Fin s => c_of i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin s => (T i).card = 2) ∪
        (Finset.univ.filter (fun i : Fin s => (T i).card = 4) ∪
         Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
      intro i hi; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hall; push_neg at hall
      exact (Finset.mem_filter.mp hi).2 (hzero_other i (by simp [hall.1, hall.2.1, hall.2.2]))
    rw [Finset.sum_subset hsub (fun i _ hni => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni; exact hni)]
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin s => (T i).card = 2))
        (Finset.univ.filter (fun i : Fin s => (T i).card = 4) ∪
         Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (Finset.univ.filter (fun i : Fin s => (T i).card = 4))
        (Finset.univ.filter (fun i : Fin s => (T i).card = 6)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [Finset.sum_union hd1, Finset.sum_union hd2]; ring
  have hpair_le5 : ∀ a1 a2 : ℕ, a1 ≠ a2 →
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = a1), c_of i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = a2), c_of i) ≤ 5 := by
    intro a1 a2 hne
    by_cases he1 : Finset.univ.filter (fun i : Fin s => (T i).card = a1) = ∅
    · rw [he1, Finset.sum_empty, zero_add]
      by_cases he2 : Finset.univ.filter (fun i : Fin s => (T i).card = a2) = ∅
      · rw [he2]; simp
      · obtain ⟨i2, hi2⟩ := Finset.nonempty_iff_ne_empty.mpr he2
        have hs := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi2, fun j hj =>
          hT_inj j i2 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi2).2.symm)⟩
        rw [hs, Finset.sum_singleton]; have := hc_le3 i2; omega
    · obtain ⟨i1, hi1⟩ := Finset.nonempty_iff_ne_empty.mpr he1
      have hs1 := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi1, fun j hj =>
        hT_inj j i1 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi1).2.symm)⟩
      rw [hs1, Finset.sum_singleton]
      by_cases he2 : Finset.univ.filter (fun i : Fin s => (T i).card = a2) = ∅
      · rw [he2, Finset.sum_empty, add_zero]; have := hc_le3 i1; omega
      · obtain ⟨i2, hi2⟩ := Finset.nonempty_iff_ne_empty.mpr he2
        have hs2 := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi2, fun j hj =>
          hT_inj j i2 ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi2).2.symm)⟩
        rw [hs2, Finset.sum_singleton]
        have hij : i1 ≠ i2 := fun h => hne ((Finset.mem_filter.mp hi1).2.symm.trans (h ▸ (Finset.mem_filter.mp hi2).2))
        have hle1 := hc_le3 i1; have hle2 := hc_le3 i2
        by_cases hB2 : T i1 ∈ Bad 2
        · have hn2 : T i2 ∉ Bad 2 := fun h => hnot_two_B2 i1 i2 hij ⟨hB2, h⟩
          have hc2 : c_of i2 ≤ 2 := by dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hn2]; split_ifs <;> omega
          omega
        · have hc1 : c_of i1 ≤ 2 := by dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hB2]; split_ifs <;> omega
          omega
  have hone_le1 : ∀ k : ℕ, ((Bad 0).filter (fun X => X.card = k)).card ≤ 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin s => (T i).card = k), c_of i ≤ 1 := by
    intro k hk
    by_cases he : Finset.univ.filter (fun i : Fin s => (T i).card = k) = ∅
    · rw [he]; simp
    · obtain ⟨ik, hik⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hs := Finset.eq_singleton_iff_unique_mem.mpr ⟨hik, fun j hj =>
        hT_inj j ik ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hik).2.symm)⟩
      rw [hs, Finset.sum_singleton]
      have hle := hT_same ik; rw [(Finset.mem_filter.mp hik).2] at hle; exact le_trans hle hk
  change ∑ i : Fin s, c_of i + 2 ≤ 8
  rcases hcnt_one with h6 | h2
  · have hA := hone_le1 6 h6; have hB := hpair_le5 2 4 (by decide); omega
  · have hA := hone_le1 2 h2; have hB := hpair_le5 4 6 (by decide); omega

end PartitionI

/-! ### 2. Partition IIb (`{q₆}, {q₇}, P_i, C \ P_i`) — Contradiction with `|Bad 0| = 7` -/

section PartitionIIb

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Partition IIb (`{q₆}, {q₇}, P_i, P_j ∪ P_k`):**
A generator `ρ A w ∈ M₀` (`|w| ≤ 4`) with `R[a] (ρ A w) ∉ M₀` produces opposite nonzero sums
`(0, 0, ±α, ∓α)` on `w ++ [a]` (len `≤ 5`) and `w ++ [a, a]` (len `≤ 6`), forcing every
`S ∈ Bad 0` to be orthogonal to `M₀ ⊔ span {R[a] (ρ A w)}` (dim `≥ 5`), contradicting `|Bad 0| = 7`! -/
lemma n8_partition_IIb_contra [Nonempty Q] (A : Aut Q α) {a : α}
    (hbij : Function.Bijective (fun q => A.step q a))
    (hn8 : Fintype.card Q = 8)
    (M₀ : Submodule ℚ (Q → ℚ)) (hM4 : Module.finrank ℚ M₀ = 4)
    (Bad0 : Finset (Finset Q)) (hBad0_7 : Bad0.card = 7)
    (hBad0_prop : ∀ S ∈ Bad0, 1 ≤ S.card ∧ S.card < 8)
    (hBad0_M₀ : ∀ S ∈ Bad0, indQ S ∈ perpSubspace M₀)
    (hBad0_nc : ∀ S ∈ Bad0, Finset.univ \ S ∉ Bad0)
    (hBad0_no : ∀ S ∈ Bad0, ¬ ∃ w : List α, w.length ≤ 7 ∧ S.card < (A.preimage S w).card)
    (h1_M₀ : (fun _ : Q => (1 : ℚ)) ∈ perpSubspace M₀)
    (q₆ q₇ : Q) (P₀ P₁ P₂ : Finset Q)
    (hdisj_q : q₆ ≠ q₇) (hq6_0 : q₆ ∉ P₀) (hq6_1 : q₆ ∉ P₁) (hq6_2 : q₆ ∉ P₂)
    (hq7_0 : q₇ ∉ P₀) (hq7_1 : q₇ ∉ P₁) (hq7_2 : q₇ ∉ P₂)
    (hdisj12 : Disjoint P₀ P₁) (hdisj13 : Disjoint P₀ P₂) (hdisj23 : Disjoint P₁ P₂)
    (hcov : ({q₆, q₇} : Finset Q) ∪ P₀ ∪ P₁ ∪ P₂ = Finset.univ)
    (ha_q : A.preimage {q₆, q₇} [a] = {q₆, q₇})
    (haP0 : A.preimage P₀ [a] = P₂) (haP1 : A.preimage P₁ [a] = P₀) (haP2 : A.preimage P₂ [a] = P₁)
    (hA_M₀ : indQ {q₆} ∈ perpSubspace M₀ ∧ indQ {q₇} ∈ perpSubspace M₀ ∧
      indQ P₀ ∈ perpSubspace M₀ ∧ indQ (P₁ ∪ P₂) ∈ perpSubspace M₀)
    (w : List α) (hw_len : w.length ≤ 4) (hw_M₀ : ρ A w ∈ M₀)
    (hRa_not : R A [a] (ρ A w) ∉ M₀) : False := by
  classical
  -- Helper: `∑_{X} R[a] v = ∑_{a⁻¹ X} v`
  have hsum_Ra := sum_R_preimage A (a := a)
  have hdot_eq : ∀ (X : Finset Q) (v : Q → ℚ), ∑ q : Q, v q * indQ X q = ∑ q ∈ X, v q := fun X v => by
    calc ∑ q : Q, v q * indQ X q
        = ∑ q : Q, if q ∈ X then v q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ X <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ X), v q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ X, v q := by congr 1; ext q; simp
  -- Since `ρ A w ∈ M₀`, its sums on `{q₆}`, `{q₇}`, `P₀`, and `P₁ ∪ P₂` are all `0`!
  have hq6_0' : ρ A w q₆ = 0 := by
    have := hA_M₀.1 (ρ A w) hw_M₀; rw [hdot_eq, Finset.sum_singleton] at this; exact this
  have hq7_0' : ρ A w q₇ = 0 := by
    have := hA_M₀.2.1 (ρ A w) hw_M₀; rw [hdot_eq, Finset.sum_singleton] at this; exact this
  have hP0_0' : ∑ q ∈ P₀, ρ A w q = 0 := by
    have := hA_M₀.2.2.1 (ρ A w) hw_M₀; rwa [hdot_eq] at this
  have hP12_0' : ∑ q ∈ P₁, ρ A w q + ∑ q ∈ P₂, ρ A w q = 0 := by
    have := hA_M₀.2.2.2 (ρ A w) hw_M₀; rw [hdot_eq, Finset.sum_union hdisj23] at this; exact this
  -- On `R A [a] (ρ A w)` and `R A [a] (R A [a] (ρ A w))`, sums on `{q₆}` and `{q₇}` are STILL `0`!
  have hRq_0 : ∀ (v : Q → ℚ), v q₆ = 0 → v q₇ = 0 → R A [a] v q₆ = 0 ∧ R A [a] v q₇ = 0 := by
    intro v hv6 hv7
    have hpre_sub : ∀ q ∈ ({q₆, q₇} : Finset Q), A.preimage {q} [a] ⊆ {q₆, q₇} := by
      intro q hq x hx
      rw [← ha_q, Aut.mem_preimage]; rw [Aut.mem_preimage, Finset.mem_singleton] at hx
      rw [hx]; exact hq
    constructor
    · rw [← Finset.sum_singleton (f := R A [a] v), hsum_Ra]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := hpre_sub q₆ (by simp) hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> assumption
    · rw [← Finset.sum_singleton (f := R A [a] v), hsum_Ra]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := hpre_sub q₇ (by simp) hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> assumption
  have hRa_q := hRq_0 (ρ A w) hq6_0' hq7_0'
  have hRa2_q := hRq_0 (R A [a] (ρ A w)) hRa_q.1 hRa_q.2
  -- Show `R[a] (ρ A w) + R[a²] (ρ A w)` is orthogonal to `perpSubspace M₀`, hence every `S ∈ Bad0`
  -- has `∑_S R[a] (ρ A w) + ∑_S R[a²] (ρ A w) = 0`!
  have hsum_opp : ∀ f ∈ perpSubspace M₀,
      ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * f q = 0 := by
    -- Notice `perpSubspace M₀ = span {indQ {q₆}, indQ {q₇}, indQ P₀, indQ (P₁ ∪ P₂)}` (both dim 4)!
    let basis : Fin 4 → (Q → ℚ) := fun i =>
      if i.1 = 0 then indQ {q₆} else if i.1 = 1 then indQ {q₇}
      else if i.1 = 2 then indQ P₀ else indQ (P₁ ∪ P₂)
    have hspan_le : Submodule.span ℚ (Set.range basis) ≤ perpSubspace M₀ := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hA_M₀.1
      · exact hA_M₀.2.1
      · exact hA_M₀.2.2.1
      · exact hA_M₀.2.2.2
    -- Prove `indQ S ∈ perpSubspace M₀` for `S ∈ Bad0` directly via `four_atoms`? Even faster:
    -- `R[a](ρ w) + R[a²](ρ w)` has sum `0` on `{q₆}`, `{q₇}`, `P₀`, and `P₁ ∪ P₂`!
    -- Wait: we need `basis` linearly independent (`P₀` and `P₁ ∪ P₂` nonempty!).
    -- Even better: `S ∈ Bad0` has `indQ S ∈ span (range basis)` because `basis` has dim 4 = dim (perpSubspace M₀)`!
    -- Let's check `P₀` and `P₁ ∪ P₂` are nonempty from `hBad0_7` (actually we can pass `P₀.Nonempty`, `P₁.Nonempty`
    -- OR deduce it from `R A [a] (ρ A w) ∉ M₀`!).
    -- Actually `R[a] (ρ A w) ∉ M₀` ALREADY gives `α := ∑_{P₁} ρ A w ≠ 0` so `P₁, P₂` are nonempty, and `P₀ = a⁻¹ P₁`!
    have hP1_ne : P₁.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hP2_e : P₂ = ∅ := by
        have := congrArg (fun X => A.preimage X [a]) (by rw [haP2] : A.preimage P₂ [a] = P₁)
        rw [hemp] at haP2; rw [← Finset.card_eq_zero]
        have hbij_c : (A.preimage P₂ [a]).card = P₂.card := by
          refine Finset.card_bij (fun q _ => A.step q a) (fun q hq => by simpa [Aut.mem_preimage] using hq)
            (fun _ _ _ _ h => hbij.1 h) (fun r hr => by obtain ⟨q, hq⟩ := hbij.2 r; exact ⟨q, by simp [Aut.mem_preimage, hq, hr], hq⟩)
        rw [← hbij_c, haP2]; simp
      have hP0_e : P₀ = ∅ := by rw [← haP1, hemp, Aut.preimage_empty]
      rw [hemp, hP2_e, hP0_e] at hcov
      have := congrArg Finset.card hcov; simp only [Finset.union_empty, Finset.card_univ, hn8] at this
      have := Finset.card_pair hdisj_q; omega
    have hP0_ne : P₀.Nonempty := by
      obtain ⟨p, hp⟩ := hP1_ne; obtain ⟨q, hq⟩ := hbij.2 p
      exact ⟨q, haP1 ▸ (Aut.mem_preimage A).mpr (by simpa [hq] using hp)⟩
    have hli : LinearIndependent ℚ basis := by
      obtain ⟨p0, hp0⟩ := hP0_ne; obtain ⟨p1, hp1⟩ := hP1_ne
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hne0 : p0 ≠ q₆ := fun h => hq6_0 (h ▸ hp0)
      have hne1 : p0 ≠ q₇ := fun h => hq7_0 (h ▸ hp0)
      have hne2 : p0 ∉ P₁ ∪ P₂ := by
        rw [Finset.mem_union]; rintro (h | h)
        · exact Finset.disjoint_left.mp hdisj12 hp0 h
        · exact Finset.disjoint_left.mp hdisj13 hp0 h
      have h1ne0 : p1 ≠ q₆ := fun h => hq6_1 (h ▸ hp1)
      have h1ne1 : p1 ≠ q₇ := fun h => hq7_1 (h ▸ hp1)
      have h1ne2 : p1 ∉ P₀ := fun h => Finset.disjoint_left.mp hdisj12 h hp1
      have hq6_12 : q₆ ∉ P₁ ∪ P₂ := by simp [hq6_1, hq6_2]
      have hq7_12 : q₇ ∉ P₁ ∪ P₂ := by simp [hq7_1, hq7_2]
      fin_cases i
      · have e := congrFun hc q₆; rw [Finset.sum_apply, Fin.sum_univ_four] at e
        simp [basis, indQ, hdisj_q, hq6_0, hq6_12] at e; exact e
      · have e := congrFun hc q₇; rw [Finset.sum_apply, Fin.sum_univ_four] at e
        simp [basis, indQ, hdisj_q.symm, hq7_0, hq7_12] at e; exact e
      · have e := congrFun hc p0; rw [Finset.sum_apply, Fin.sum_univ_four] at e
        simp [basis, indQ, hne0, hne1, hp0, hne2] at e; exact e
      · have e := congrFun hc p1; rw [Finset.sum_apply, Fin.sum_univ_four] at e
        simp [basis, indQ, h1ne0, h1ne1, h1ne2, hp1] at e; exact e
    have hspan_eq : Submodule.span ℚ (Set.range basis) = perpSubspace M₀ := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      have h1 := finrank_span_eq_card hli; rw [Fintype.card_fin] at h1
      have h2 := finrank_perpSubspace_le M₀; have h3 := Submodule.finrank_mono hspan_le
      omega
    intro f hf
    rw [← hspan_eq] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨i, rfl⟩
      fin_cases i
      · change ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * indQ {q₆} q = 0
        rw [hdot_eq, Finset.sum_singleton]; simp [hRa_q.1, hRa2_q.1]
      · change ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * indQ {q₇} q = 0
        rw [hdot_eq, Finset.sum_singleton]; simp [hRa_q.2, hRa2_q.2]
      · change ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * indQ P₀ q = 0
        rw [hdot_eq]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, hsum_Ra, hsum_Ra, haP0, hsum_Ra, haP2]
        linarith [hP12_0']
      · change ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * indQ (P₁ ∪ P₂) q = 0
        rw [hdot_eq]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_union hdisj23, Finset.sum_union hdisj23]
        have hRa_P1 : ∑ q ∈ P₁, R A [a] (ρ A w) q = 0 := by
          rw [hsum_Ra, haP1, hP0_0']
        have hRa_P2 : ∑ q ∈ P₂, R A [a] (ρ A w) q = ∑ q ∈ P₁, ρ A w q := by
          rw [hsum_Ra, haP2]
        have hRa2_P1 : ∑ q ∈ P₁, R A [a] (R A [a] (ρ A w)) q = ∑ q ∈ P₂, ρ A w q := by
          rw [hsum_Ra, haP1, hsum_Ra, haP0]
        have hRa2_P2 : ∑ q ∈ P₂, R A [a] (R A [a] (ρ A w)) q = ∑ q ∈ P₀, ρ A w q := by
          rw [hsum_Ra, haP2, hsum_Ra, haP1]
        linarith [hP0_0', hP12_0', hRa_P1, hRa_P2, hRa2_P1, hRa2_P2]
    | zero => simp
    | add g₁ g₂ _ _ ih1 ih2 =>
      calc ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * (g₁ + g₂) q
          = (∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * g₁ q) +
              (∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * g₂ q) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [Pi.add_apply]
            ring
        _ = 0 := by rw [ih1, ih2, add_zero]
    | smul r g _ ih =>
      calc ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * (r • g) q
          = r * ∑ q : Q, (R A [a] (ρ A w) + R A [a] (R A [a] (ρ A w))) q * g q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp; ring
        _ = 0 := by rw [ih, mul_zero]
  -- Every `S ∈ Bad0` satisfies `∑_S R[a] (ρ A w) ≤ 0` and `∑_S R[a²] (ρ A w) ≤ 0`,
  -- whose sum is `0`, so `∑_S R[a] (ρ A w) = 0`!
  let M₁ := M₀ ⊔ Submodule.span ℚ {R A [a] (ρ A w)}
  have hM₁_gt : M₀ < M₁ := lt_of_le_of_ne le_sup_left (fun hEq =>
    hRa_not (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
  have hM₁_dim : 5 ≤ Module.finrank ℚ M₁ := by
    have := Submodule.finrank_lt_finrank_of_lt hM₁_gt; omega
  have hdp3 : Module.finrank ℚ (perpSubspace M₁) ≤ 3 := by
    have := finrank_perpSubspace_le M₁; omega
  have h1_M₁ : (fun _ : Q => (1 : ℚ)) ∈ perpSubspace M₁ := by
    intro x hx; rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have h1 := h1_M₀ x₁ hx₁
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    have h2 : ∑ q : Q, R A [a] (ρ A w) q = 0 := by
      have := sum_ρ_subset A (w ++ [a]) Finset.univ
      rw [Aut.preimage_univ, sub_self, show [a] = List.replicate 1 a from rfl,
        ← ρ_append_replicate_a A hbij w 1] at this
      exact this
    simp only [Pi.add_apply, add_mul, mul_one, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, h2, mul_zero, add_zero]
    simpa using h1
  have hBad0_M₁ : ∀ S ∈ Bad0, indQ S ∈ perpSubspace M₁ := by
    intro S hS x hx
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have h1 := hBad0_M₀ S hS x₁ hx₁
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    have hle1 := sum_ρ_le_zero_of_Bad0 A Bad0 hBad0_no hS (w := w ++ [a]) (by simp; omega)
    have hle2 := sum_ρ_le_zero_of_Bad0 A Bad0 hBad0_no hS (w := w ++ [a, a]) (by simp; omega)
    rw [show ρ A (w ++ [a]) = R A [a] (ρ A w) from (ρ_append_replicate_a A hbij w 1).symm] at hle1
    have hρ2 : ρ A (w ++ [a, a]) = R A [a] (R A [a] (ρ A w)) := by
      have := (ρ_append_replicate_a A hbij w 2).symm
      rw [show List.replicate 2 a = [a] ++ [a] from rfl, R_append, LinearMap.comp_apply] at this
      exact this
    rw [hρ2] at hle2
    have hadd0 := hsum_opp (indQ S) (hBad0_M₀ S hS)
    rw [hdot_eq] at hadd0
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hadd0
    have hEq0 : ∑ q ∈ S, R A [a] (ρ A w) q = 0 := by linarith
    have hsecond : ∑ q : Q, (r • R A [a] (ρ A w)) q * indQ S q = 0 := by
      calc ∑ q : Q, (r • R A [a] (ρ A w)) q * indQ S q
          = r * ∑ q : Q, R A [a] (ρ A w) q * indQ S q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp; ring
        _ = 0 := by rw [hdot_eq, hEq0, mul_zero]
    calc ∑ q : Q, (x₁ + r • R A [a] (ρ A w)) q * indQ S q
        = (∑ q : Q, x₁ q * indQ S q) + ∑ q : Q, (r • R A [a] (ρ A w)) q * indQ S q := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Pi.add_apply]
          ring
      _ = 0 := by rw [h1, hsecond, add_zero]
  have hle3 := card_noncomp_01_le_pow (perpSubspace M₁) (by decide : 1 ≤ 3) hdp3 h1_M₁ Bad0
    (fun S hS => by have := hBad0_prop S hS; exact ⟨this.1, by omega⟩) hBad0_M₁ hBad0_nc
  omega

end PartitionIIb

/-! ### 3. Partition IIa (`{q₆}, {q₇}, E₀, E₁`) -/

section PartitionIIa

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Partition IIa (`{q₆}, {q₇}, E₀, E₁`):**
- On cycle type `(6, 2)` (`a` swaps `q₆ ↔ q₇` and `E₀ ↔ E₁`): `L(6)` (`dim ≥ 6`) kills at least one
  of the two `a`-swapped complementary pairs `{q₆}∪E₀ ↔ {q₇}∪E₁`, `{q₆}∪E₁ ↔ {q₇}∪E₀`, contradicting `|Bad 0| = 7`!
- On cycle type `(6, 1, 1)` (`a` fixes `q₆, q₇` and swaps `E₀ ↔ E₁`): `Bad 0` has sizes `{3: 2, 4: 2, 6: 1, 7: 2}`;
  either no size-4 set lies in `Bad 1` (`∑ c ≤ 2 + 1 + 1 + 2 = 6`) or `b(q₆) ≠ q₇ ∧ b(q₇) ≠ q₆` forces
  `Q \ {q₆}, Q \ {q₇} ∉ Bad 1` (`∑ c ≤ 2 + 2 + 1 + 1 = 6`)! -/
lemma n8_partition_IIa_cap [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync) {a : α}
    (hbal : IsCycleBalanced A a) (hn8 : Fintype.card Q = 8)
    (Bad : Fin 3 → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin 3, k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin 3, ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0))
    (hBad0_no : ∀ S ∈ Bad 0, ¬ ∃ w : List α, w.length ≤ 7 ∧ S.card < (A.preimage S w).card)
    (hBad0_nc : ∀ S ∈ Bad 0, Finset.univ \ S ∉ Bad 0)
    (hBad0_7 : (Bad 0).card = 7)
    (hBad0_ge2 : ∀ S ∈ Bad 0, 2 ≤ S.card)
    (hBad0_lt8 : ∀ S ∈ Bad 0, S.card < 8)
    (q₆ q₇ : Q) (E₀ E₁ : Finset Q)
    (hq_ne : q₆ ≠ q₇) (hE0_c : E₀.card = 3) (hE1_c : E₁.card = 3)
    (hq6_0 : q₆ ∉ E₀) (hq6_1 : q₆ ∉ E₁) (hq7_0 : q₇ ∉ E₀) (hq7_1 : q₇ ∉ E₁)
    (hE_disj : Disjoint E₀ E₁)
    (hcov : ({q₆, q₇} : Finset Q) ∪ E₀ ∪ E₁ = Finset.univ)
    (haE0 : A.preimage E₀ [a] = E₁) (haE1 : A.preimage E₁ [a] = E₀)
    (ha_q : (A.step q₆ a = q₆ ∧ A.step q₇ a = q₇) ∨ (A.step q₆ a = q₇ ∧ A.step q₇ a = q₆))
    (hBad0_atom : ∀ S ∈ Bad 0,
      ∃ b0 b1 b2 b3 : Bool,
        S = (if b0 then {q₆} else ∅) ∪ (if b1 then {q₇} else ∅) ∪
            (if b2 then E₀ else ∅) ∪ (if b3 then E₁ else ∅))
    (hL6_sep : ∀ S₁ S₂ : Finset Q, S₁ ≠ S₂ → S₁ ≠ Finset.univ \ S₂ →
      1 ≤ S₁.card → S₁.card < 8 → 1 ≤ S₂.card → S₂.card < 8 →
      ∃ w : List α, w.length ≤ 6 ∧ (∑ q ∈ S₁, ρ A w q ≠ 0 ∨ ∑ q ∈ S₂, ρ A w q ≠ 0))
    (hnot_v6_single_in_C : ∀ c ∈ E₀ ∪ E₁, Finset.univ \ {c} ∉ Bad 0)
    (w5 : List α) (hw5_len : w5.length ≤ 5)
    (hw5_ne : ρ A w5 q₆ ≠ 0 ∨ ρ A w5 q₇ ≠ 0 ∨
      (∑ q ∈ E₀, ρ A w5 q) ≠ 0 ∨ (∑ q ∈ E₁, ρ A w5 q) ≠ 0) :
    ∀ (s : ℕ) (T : Fin s → Finset Q),
      (∀ i, 2 ≤ (T i).card ∧ (T i).card < 8) →
      (∀ i j, (T i).card = (T j).card → i = j) →
      (∀ i, ∑ k : Fin 3, (if T i ∈ Bad k then 1 else 0) ≤
        ((Bad 0).filter (fun X => X.card = (T i).card)).card) →
      ∑ i : Fin s, (∑ k : Fin 3, if T i ∈ Bad k then 1 else 0) + 2 ≤ 8 := by
  classical
  have hbij := hbal.1
  have hsum_Ra := sum_R_preimage A (a := a)
  have hcard_atom : ∀ b0 b1 b2 b3 : Bool,
      ((if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then {q₇} else ∅) ∪
       (if b2 then E₀ else ∅) ∪ (if b3 then E₁ else ∅)).card =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 3 else 0) + (if b3 then 3 else 0) := by
    intro b0 b1 b2 b3
    have hd_sub : ∀ {X Y : Finset Q} (c₁ c₂ : Bool), Disjoint X Y →
        Disjoint (if c₁ then X else ∅) (if c₂ then Y else ∅) := fun _ _ h => by
      cases ‹Bool› <;> cases ‹Bool› <;> simp [h]
    have hd01 : Disjoint ({q₆} : Finset Q) {q₇} := Finset.disjoint_singleton.mpr hq_ne
    have hd02 : Disjoint ({q₆} : Finset Q) E₀ := Finset.disjoint_singleton_left.mpr hq6_0
    have hd03 : Disjoint ({q₆} : Finset Q) E₁ := Finset.disjoint_singleton_left.mpr hq6_1
    have hd12 : Disjoint ({q₇} : Finset Q) E₀ := Finset.disjoint_singleton_left.mpr hq7_0
    have hd13 : Disjoint ({q₇} : Finset Q) E₁ := Finset.disjoint_singleton_left.mpr hq7_1
    have hd1 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd_sub b0 b3 hd03, hd_sub b1 b3 hd13⟩, hd_sub b2 b3 hE_disj⟩
    have hd2 := Finset.disjoint_union_left.mpr ⟨hd_sub b0 b2 hd02, hd_sub b1 b2 hd12⟩
    have hd3 := hd_sub b0 b1 hd01
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [hE0_c, hE1_c]
  have hqcov : ∀ q : Q, q = q₆ ∨ q = q₇ ∨ q ∈ E₀ ∨ q ∈ E₁ := by
    intro q
    have hm : q ∈ ({q₆, q₇} : Finset Q) ∪ E₀ ∪ E₁ := by
      rw [hcov]
      exact Finset.mem_univ q
    rcases Finset.mem_union.mp hm with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hmem_ite : ∀ (b : Bool) (A : Finset Q) (q : Q),
      q ∈ (if b then A else ∅) ↔ b = true ∧ q ∈ A := by
    intro b A q
    cases b <;> simp
  have hBad0_pair_mem : ∀ X : Finset Q,
      (∃ b0 b1 b2 b3 : Bool, X = (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then {q₇} else ∅) ∪
        (if b2 then E₀ else ∅) ∪ (if b3 then E₁ else ∅)) →
      1 ≤ X.card → X.card < 8 → X ∈ Bad 0 ∨ Finset.univ \ X ∈ Bad 0 := by
    intro X hX hX1 hX8
    by_contra hneither; push_neg at hneither
    -- Then `Bad 0` has at most 6 elements (missing the pair `{X, univ \ X}`), contradicting `|Bad 0| = 7`!
    let mkS : Bool × Bool × Bool × Bool → Finset Q := fun t =>
      (if t.1 then ({q₆} : Finset Q) else ∅) ∪ (if t.2.1 then {q₇} else ∅) ∪
      (if t.2.2.1 then E₀ else ∅) ∪ (if t.2.2.2 then E₁ else ∅)
    let all16 := (Finset.univ : Finset (Bool × Bool × Bool × Bool)).image mkS
    have hall_le : all16.card ≤ 16 := by
      calc all16.card ≤ (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card :=
            Finset.card_image_le
        _ = 16 := by decide
    let G := Bad 0 ∪ (Bad 0).image (fun S => Finset.univ \ S) ∪ {∅, Finset.univ, X, Finset.univ \ X}
    have hcompl_atom : ∀ t : Bool × Bool × Bool × Bool,
        Finset.univ \ mkS t = mkS (!t.1, !t.2.1, !t.2.2.1, !t.2.2.2) := by
      rintro ⟨b0, b1, b2, b3⟩
      ext q
      simp only [mkS, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        hmem_ite, Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0, hq6_1]
      · simp [hq_ne.symm, hq7_0, hq7_1]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [hne6, hne7, h0, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
        simp [hne6, hne7, h1, Finset.disjoint_left.mp hE_disj.symm h1]
    have hX_mem : X ∈ all16 := by
      rcases hX with ⟨b0, b1, b2, b3, hEq⟩
      have hEq' : X = mkS (b0, b1, b2, b3) := hEq
      rw [hEq']
      exact Finset.mem_image.mpr ⟨(b0, b1, b2, b3), Finset.mem_univ _, rfl⟩
    have hXc_mem : Finset.univ \ X ∈ all16 := by
      rcases hX with ⟨b0, b1, b2, b3, hEq⟩
      have hEq' : X = mkS (b0, b1, b2, b3) := hEq
      rw [hEq', hcompl_atom]
      exact Finset.mem_image.mpr ⟨(!b0, !b1, !b2, !b3), Finset.mem_univ _, rfl⟩
    have huniv_mem : Finset.univ ∈ all16 := by
      refine Finset.mem_image.mpr ⟨(true, true, true, true), Finset.mem_univ _, ?_⟩
      ext q
      simp only [mkS, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_univ, iff_true]
      rcases hqcov q with h | h | h | h <;> simp [h]
    have hG_sub : G ⊆ all16 := by
      intro S hS
      simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with (h | ⟨S', hS', rfl⟩) | (rfl | rfl | rfl | rfl)
      · rcases hBad0_atom S h with ⟨b0, b1, b2, b3, hEq⟩
        have hEq' : S = mkS (b0, b1, b2, b3) := hEq
        rw [hEq']
        exact Finset.mem_image.mpr ⟨(b0, b1, b2, b3), Finset.mem_univ _, rfl⟩
      · rcases hBad0_atom S' hS' with ⟨b0, b1, b2, b3, hEq⟩
        have hEq' : S' = mkS (b0, b1, b2, b3) := hEq
        rw [hEq', hcompl_atom]
        exact Finset.mem_image.mpr ⟨(!b0, !b1, !b2, !b3), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(false, false, false, false), Finset.mem_univ _, by simp [mkS]⟩
      · exact huniv_mem
      · exact hX_mem
      · exact hXc_mem
    have hdisj1 : Disjoint (Bad 0) ((Bad 0).image (fun S => Finset.univ \ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨S', hS', rfl⟩; exact hBad0_nc S' hS' h1
    have hdisj2 : Disjoint (Bad 0 ∪ (Bad 0).image (fun S => Finset.univ \ S))
        {∅, Finset.univ, X, Finset.univ \ X} := by
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      have hpropS : 1 ≤ S.card ∧ S.card < 8 := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact ⟨by have := hBad0_ge2 S h; omega, hBad0_lt8 S h⟩
        · rcases Finset.mem_image.mp h with ⟨S', hS', rfl⟩
          have h1' := hBad0_ge2 S' hS'; have h2' := hBad0_lt8 S' hS'
          have hadd : (Finset.univ \ S').card + S'.card = 8 := by
            rw [← hn8]; rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
            congr 1; ext q; simp
          omega
      rcases h2 with h2 | h2 | hSX | hSXc
      · rw [h2] at hpropS
        simp at hpropS
      · rw [h2] at hpropS
        rw [Finset.card_univ, hn8] at hpropS
        omega
      · rw [hSX] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact hneither.1 h
        · rcases Finset.mem_image.mp h with ⟨S', hS', hEq⟩
          have hS'eq : S' = Finset.univ \ X := by
            have := congrArg (fun Z => Finset.univ \ Z) hEq
            simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
          exact hneither.2 (hS'eq ▸ hS')
      · rw [hSXc] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact hneither.2 h
        · rcases Finset.mem_image.mp h with ⟨S', hS', hEq⟩
          have hS'eq : S' = X := by
            have := congrArg (fun Z => Finset.univ \ Z) hEq
            simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
          exact hneither.1 (hS'eq ▸ hS')
    have hc4 : ({∅, Finset.univ, X, Finset.univ \ X} : Finset (Finset Q)).card = 4 := by
      have hXc1 : 1 ≤ (Finset.univ \ X).card ∧ (Finset.univ \ X).card < 8 := by
        have hadd : (Finset.univ \ X).card + X.card = 8 := by
          rw [← hn8, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
          congr 1; ext q; simp
        omega
      have hX_ne_Xc : X ≠ Finset.univ \ X := by
        intro hEq; obtain ⟨q, hq⟩ := Finset.card_pos.mp hX1
        have : q ∈ Finset.univ \ X := hEq ▸ hq; exact (Finset.mem_sdiff.mp this).2 hq
      have hne_empty_univ : (∅ : Finset Q) ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        simp [hn8] at this
      have hne_empty_X : (∅ : Finset Q) ≠ X := by
        intro h; rw [← h] at hX1; simp at hX1
      have hne_empty_Xc : (∅ : Finset Q) ≠ Finset.univ \ X := by
        intro h; rw [← h] at hXc1; simp at hXc1
      have hne_univ_X : Finset.univ ≠ X := by
        intro h; rw [← h, Finset.card_univ, hn8] at hX8; omega
      have hne_univ_Xc : Finset.univ ≠ Finset.univ \ X := by
        intro h; rw [← h, Finset.card_univ, hn8] at hXc1; omega
      rw [Finset.card_insert_of_notMem (by simp [hne_empty_univ, hne_empty_X, hne_empty_Xc]),
        Finset.card_insert_of_notMem (by simp [hne_univ_X, hne_univ_Xc]),
        Finset.card_pair hX_ne_Xc]
    have hFc_card : ((Bad 0).image (fun S => Finset.univ \ S)).card = 7 := by
      rw [Finset.card_image_of_injective _ (fun S₁ S₂ h => by
        have := congrArg (fun Z => Finset.univ \ Z) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this), hBad0_7]
    have hG_card : G.card = 18 := by
      dsimp only [G]
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hBad0_7, hFc_card, hc4]
    have := Finset.card_le_card hG_sub; omega
  -- Split by `ha_q`: cycle type `(6, 2)` vs `(6, 1, 1)`!
  rcases ha_q with ⟨hq6_fix, hq7_fix⟩ | ⟨hq6_swap, hq7_swap⟩
  · -- **Cycle type `(6, 1, 1)`:** `a` fixes `q₆, q₇` and swaps `E₀ ↔ E₁`!
    -- Both `Q \ {q₆}` and `Q \ {q₇}` are in `Bad 0`, hence `E₀, E₁, E₀ ∪ E₁ ∈ Bad 0`,
    -- and `Bad 0` has sizes `{3: 2, 4: 2, 6: 1, 7: 2}`!
    have hQ6_mem : Finset.univ \ {q₆} ∈ Bad 0 := by
      rcases hBad0_pair_mem {q₆} ⟨true, false, false, false, by simp⟩ (by simp) (by simp) with h | h
      · exact absurd (hBad0_ge2 {q₆} h) (by simp)
      · exact h
    have hQ7_mem : Finset.univ \ {q₇} ∈ Bad 0 := by
      rcases hBad0_pair_mem {q₇} ⟨false, true, false, false, by simp⟩ (by simp) (by simp) with h | h
      · exact absurd (hBad0_ge2 {q₇} h) (by simp)
      · exact h
    have hx6_nn : 0 ≤ ρ A w5 q₆ := by
      have hle := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hQ6_mem (by omega : w5.length ≤ 7)
      have htot := sum_ρ_subset A w5 Finset.univ; rw [Aut.preimage_univ, sub_self] at htot
      have hsp := Finset.add_sum_erase Finset.univ (ρ A w5) (Finset.mem_univ q₆)
      have heq : Finset.univ \ {q₆} = Finset.univ.erase q₆ := by ext x; simp [and_comm]
      rw [heq] at hle; linarith
    have hx7_nn : 0 ≤ ρ A w5 q₇ := by
      have hle := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hQ7_mem (by omega : w5.length ≤ 7)
      have htot := sum_ρ_subset A w5 Finset.univ; rw [Aut.preimage_univ, sub_self] at htot
      have hsp := Finset.add_sum_erase Finset.univ (ρ A w5) (Finset.mem_univ q₇)
      have heq : Finset.univ \ {q₇} = Finset.univ.erase q₇ := by ext x; simp [and_comm]
      rw [heq] at hle; linarith
    -- Show `E₀ ∈ Bad 0`, `E₁ ∈ Bad 0`, `E₀ ∪ E₁ ∈ Bad 0`!
    have hE0_mem : E₀ ∈ Bad 0 := by
      rcases hBad0_pair_mem E₀ ⟨false, false, true, false, by simp⟩ (by omega) (by omega) with h | h
      · exact h
      · exfalso
        -- If `Q \ E₀ ∈ Bad 0`, then on `w5` and `w5 ++ [a]` BOTH `∑_{E₀} ρ w5 ≥ 0` and `∑_{E₁} ρ w5 ≥ 0`!
        have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no h (by omega : w5.length ≤ 7)
        have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no h (w := w5 ++ [a]) (by simp; omega)
        rw [show ρ A (w5 ++ [a]) = R A [a] (ρ A w5) from (ρ_append_replicate_a A hbij w5 1).symm] at h2
        have htot := sum_ρ_subset A w5 Finset.univ; rw [Aut.preimage_univ, sub_self] at htot
        have htot_a := sum_ρ_subset A (w5 ++ [a]) Finset.univ
        rw [Aut.preimage_univ, sub_self] at htot_a
        rw [show ρ A (w5 ++ [a]) = R A [a] (ρ A w5) from
          (ρ_append_replicate_a A hbij w5 1).symm] at htot_a
        have hsp1 : ∑ q ∈ Finset.univ \ E₀, ρ A w5 q + ∑ q ∈ E₀, ρ A w5 q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot; ext q; simp
        have hsp2 : ∑ q ∈ Finset.univ \ E₀, R A [a] (ρ A w5) q + ∑ q ∈ E₀, R A [a] (ρ A w5) q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot_a; ext q; simp
        rw [hsum_Ra E₀, haE0] at hsp2
        have hsum_all : ρ A w5 q₆ + ρ A w5 q₇ + ∑ q ∈ E₀, ρ A w5 q + ∑ q ∈ E₁, ρ A w5 q = 0 := by
          rw [← hcov] at htot
          have hd1 : Disjoint (({q₆, q₇} : Finset Q) ∪ E₀) E₁ :=
            Finset.disjoint_union_left.mpr ⟨by simp [Finset.disjoint_left, hq6_1, hq7_1], hE_disj⟩
          have hd2 : Disjoint ({q₆, q₇} : Finset Q) E₀ := by simp [Finset.disjoint_left, hq6_0, hq7_0]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair hq_ne] at htot
          linarith
        rcases hw5_ne with h | h | h | h <;> exact h (by linarith)
    have hE1_mem : E₁ ∈ Bad 0 := by
      rcases hBad0_pair_mem E₁ ⟨false, false, false, true, by simp⟩ (by omega) (by omega) with h | h
      · exact h
      · exfalso
        have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no h (by omega : w5.length ≤ 7)
        have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no h (w := w5 ++ [a]) (by simp; omega)
        rw [show ρ A (w5 ++ [a]) = R A [a] (ρ A w5) from (ρ_append_replicate_a A hbij w5 1).symm] at h2
        have htot := sum_ρ_subset A w5 Finset.univ; rw [Aut.preimage_univ, sub_self] at htot
        have htot_a := sum_ρ_subset A (w5 ++ [a]) Finset.univ
        rw [Aut.preimage_univ, sub_self] at htot_a
        rw [show ρ A (w5 ++ [a]) = R A [a] (ρ A w5) from
          (ρ_append_replicate_a A hbij w5 1).symm] at htot_a
        have hsp1 : ∑ q ∈ Finset.univ \ E₁, ρ A w5 q + ∑ q ∈ E₁, ρ A w5 q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot; ext q; simp
        have hsp2 : ∑ q ∈ Finset.univ \ E₁, R A [a] (ρ A w5) q + ∑ q ∈ E₁, R A [a] (ρ A w5) q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot_a; ext q; simp
        rw [hsum_Ra E₁, haE1] at hsp2
        have hsum_all : ρ A w5 q₆ + ρ A w5 q₇ + ∑ q ∈ E₀, ρ A w5 q + ∑ q ∈ E₁, ρ A w5 q = 0 := by
          rw [← hcov] at htot
          have hd1 : Disjoint (({q₆, q₇} : Finset Q) ∪ E₀) E₁ :=
            Finset.disjoint_union_left.mpr ⟨by simp [Finset.disjoint_left, hq6_1, hq7_1], hE_disj⟩
          have hd2 : Disjoint ({q₆, q₇} : Finset Q) E₀ := by simp [Finset.disjoint_left, hq6_0, hq7_0]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair hq_ne] at htot
          linarith
        rcases hw5_ne with h | h | h | h <;> exact h (by linarith)
    have hE01_mem : E₀ ∪ E₁ ∈ Bad 0 := by
      rcases hBad0_pair_mem (E₀ ∪ E₁) ⟨false, false, true, true, by simp⟩
        (by rw [Finset.card_union_of_disjoint hE_disj]; omega)
        (by rw [Finset.card_union_of_disjoint hE_disj]; omega) with h | h
      · exact h
      · exfalso
        have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no h (by omega : w5.length ≤ 7)
        have hcompl : Finset.univ \ (E₀ ∪ E₁) = {q₆, q₇} := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hqcov q with rfl | rfl | h0 | h1
          · simp [hq_ne, hq6_0, hq6_1]
          · simp [hq_ne.symm, hq7_0, hq7_1]
          · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
            have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
            simp [hne6, hne7, h0]
          · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
            have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
            simp [hne6, hne7, h1]
        rw [hcompl, Finset.sum_pair hq_ne] at h1
        have he0 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hE0_mem (by omega : w5.length ≤ 7)
        have he1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hE1_mem (by omega : w5.length ≤ 7)
        have htot := sum_ρ_subset A w5 Finset.univ; rw [Aut.preimage_univ, sub_self, ← hcov] at htot
        have hd1 : Disjoint (({q₆, q₇} : Finset Q) ∪ E₀) E₁ :=
          Finset.disjoint_union_left.mpr ⟨by simp [Finset.disjoint_left, hq6_1, hq7_1], hE_disj⟩
        have hd2 : Disjoint ({q₆, q₇} : Finset Q) E₀ := by simp [Finset.disjoint_left, hq6_0, hq7_0]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair hq_ne] at htot
        rcases hw5_ne with h | h | h | h <;> exact h (by linarith)
    -- Every `S ∈ Bad 0` has `S.card ∈ {3, 4, 6, 7}`, with `cnt(3) = 2, cnt(4) = 2, cnt(6) = 1, cnt(7) = 2`!
    -- Moreover, if ANY size-4 set is in `Bad 1`, then BOTH `{q₆} ∪ E₀, {q₆} ∪ E₁ ∈ Bad 0` (or both `{q₇} ∪ E_r ∈ Bad 0`),
    -- which forces `Q \ {q₆}, Q \ {q₇} ∉ Bad 1`!
    have hcomplE01 : Finset.univ \ (E₀ ∪ E₁) = {q₆, q₇} := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0, hq6_1]
      · simp [hq_ne.symm, hq7_0, hq7_1]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [hne6, hne7, h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
        simp [hne6, hne7, h1]
    have hcomplE0 : Finset.univ \ E₀ = ({q₆, q₇} : Finset Q) ∪ E₁ := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0]
      · simp [hq_ne.symm, hq7_0]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [hne6, hne7, h0, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        simp [hne6, h1, Finset.disjoint_left.mp hE_disj.symm h1]
    have hcomplE1 : Finset.univ \ E₁ = ({q₆, q₇} : Finset Q) ∪ E₀ := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_1]
      · simp [hq_ne.symm, hq7_1]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [hne6, hne7, h0, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
        simp [hne6, hne7, h1, Finset.disjoint_left.mp hE_disj.symm h1]
    have hBad0_3467 : ∀ S ∈ Bad 0, S.card = 3 ∨ S.card = 4 ∨ S.card = 6 ∨ S.card = 7 := by
      intro S hS
      obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
      have hc := hcard_atom b0 b1 b2 b3
      rw [← hEq] at hc
      have h2 := hBad0_ge2 S hS
      have h8 := hBad0_lt8 S hS
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        try simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          add_zero, zero_add] at hc <;> try omega
      · exfalso
        have hmem : Finset.univ \ (E₀ ∪ E₁) ∈ Bad 0 := by
          rw [hcomplE01]
          rw [hEq] at hS
          simpa [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] using hS
        exact hBad0_nc (E₀ ∪ E₁) hE01_mem hmem
      · exfalso
        have hmem : Finset.univ \ E₀ ∈ Bad 0 := by
          rw [hcomplE0]
          rw [hEq] at hS
          simpa [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] using hS
        exact hBad0_nc E₀ hE0_mem hmem
      · exfalso
        have hmem : Finset.univ \ E₁ ∈ Bad 0 := by
          rw [hcomplE1]
          rw [hEq] at hS
          simpa [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] using hS
        exact hBad0_nc E₁ hE1_mem hmem
    have hcnt3 : ((Bad 0).filter (fun X => X.card = 3)).card ≤ 2 := by
      have hsub : (Bad 0).filter (fun X => X.card = 3) ⊆ {E₀, E₁} := by
        intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc ⊢
      exact le_trans (Finset.card_le_card hsub) (by exact Finset.card_le_two)
    have hcnt6 : ((Bad 0).filter (fun X => X.card = 6)).card ≤ 1 := by
      have hsub : (Bad 0).filter (fun X => X.card = 6) ⊆ {E₀ ∪ E₁} := by
        intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc ⊢
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hcnt7 : ((Bad 0).filter (fun X => X.card = 7)).card ≤ 2 := by
      have hsub : (Bad 0).filter (fun X => X.card = 7) ⊆ {Finset.univ \ {q₆}, Finset.univ \ {q₇}} := by
        intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc ⊢
        · left
          ext q
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            Finset.empty_union, Finset.union_empty,
            Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hqcov q with rfl | rfl | h0 | h1
          · simp [hq_ne, hq6_0, hq6_1]
          · simp [hq_ne.symm, hq7_0, hq7_1]
          · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
            have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
            simp [hne6, hne7, h0]
          · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
            have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
            simp [hne6, hne7, h1]
        · right
          ext q
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            Finset.empty_union, Finset.union_empty,
            Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hqcov q with rfl | rfl | h0 | h1
          · simp [hq_ne, hq6_0, hq6_1]
          · simp [hq_ne.symm, hq7_0, hq7_1]
          · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
            have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
            simp [hne6, hne7, h0]
          · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
            have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
            simp [hne6, hne7, h1]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hcA : Finset.univ \ (({q₆} : Finset Q) ∪ E₀) = {q₇} ∪ E₁ := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_1]
      · simp [hq_ne.symm, hq7_0]
      · have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [h0, hne7, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        simp [h1, hne6, Finset.disjoint_left.mp hE_disj.symm h1]
    have hcC : Finset.univ \ (({q₆} : Finset Q) ∪ E₁) = {q₇} ∪ E₀ := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0]
      · simp [hq_ne.symm, hq7_1]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        simp [h0, hne6, Finset.disjoint_left.mp hE_disj h0]
      · have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
        simp [h1, hne7, Finset.disjoint_left.mp hE_disj.symm h1]
    have hcnt4 : ((Bad 0).filter (fun X => X.card = 4)).card ≤ 2 := by
      -- Only 2 complementary pairs of size 4 exist (`{q₆}∪E₀ ↔ {q₇}∪E₁` and `{q₆}∪E₁ ↔ {q₇}∪E₀`),
      -- and `Bad 0` is complement-free!
      have hsub : (Bad 0).filter (fun X => X.card = 4) ⊆
          (({q₆} ∪ E₀ : Finset Q) |> fun A => ({q₇} ∪ E₁ : Finset Q) |> fun B =>
           ({q₆} ∪ E₁ : Finset Q) |> fun C => ({q₇} ∪ E₀ : Finset Q) |> fun D =>
           ((Bad 0).filter (fun X => X.card = 4) ∩ {A, B}) ∪
           ((Bad 0).filter (fun X => X.card = 4) ∩ {C, D})) := by
        intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
        obtain ⟨b0, b1, b2, b3, rfl⟩ := hBad0_atom S hSB
        have hc := hcard_atom b0 b1 b2 b3; rw [hSc] at hc
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc ⊢ <;>
          try simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            Finset.empty_union, Finset.union_empty] at hSB hSc
        · exact Or.inl ⟨hSB, hSc⟩
        · exact Or.inr ⟨hSB, hSc⟩
        · exact Or.inr ⟨hSB, hSc⟩
        · exact Or.inl ⟨hSB, hSc⟩
      have h1 : (((Bad 0).filter (fun X => X.card = 4)) ∩ {({q₆} : Finset Q) ∪ E₀, {q₇} ∪ E₁}).card ≤ 1 := by
        rw [Finset.card_le_one]; intro X hX Y hY
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX.2 with rfl | rfl <;> rcases hY.2 with rfl | rfl
        · rfl
        · exact absurd (hcA ▸ (Finset.mem_filter.mp hY.1).1) (hBad0_nc _ (Finset.mem_filter.mp hX.1).1)
        · exact absurd (hcA ▸ (Finset.mem_filter.mp hX.1).1) (hBad0_nc _ (Finset.mem_filter.mp hY.1).1)
        · rfl
      have h2 : (((Bad 0).filter (fun X => X.card = 4)) ∩ {({q₆} : Finset Q) ∪ E₁, {q₇} ∪ E₀}).card ≤ 1 := by
        rw [Finset.card_le_one]; intro X hX Y hY
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX.2 with rfl | rfl <;> rcases hY.2 with rfl | rfl
        · rfl
        · exact absurd (hcC ▸ (Finset.mem_filter.mp hY.1).1) (hBad0_nc _ (Finset.mem_filter.mp hX.1).1)
        · exact absurd (hcC ▸ (Finset.mem_filter.mp hX.1).1) (hBad0_nc _ (Finset.mem_filter.mp hY.1).1)
        · rfl
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    -- **KEY LEMMA FOR `(6, 1, 1)`:** Either NO size-4 set is in `Bad 1`, OR NO size-7 set is in `Bad 1`!
    have h4_or_7 : (∀ S ∈ Bad 1, S.card ≠ 4) ∨ (∀ S ∈ Bad 1, S.card ≠ 7) := by
      by_cases h4 : ∀ S ∈ Bad 1, S.card ≠ 4
      · exact Or.inl h4
      · right; push_neg at h4; obtain ⟨S₄, hS₄, hS₄c⟩ := h4
        have hS₄B0 := hmono 0 1 (by decide) hS₄
        -- `a⁻¹(S₄) ∈ Bad 0` (also size 4!), so `Bad 0`'s size-4 sets are EITHER `{q₆}∪E₀, {q₆}∪E₁` OR `{q₇}∪E₀, {q₇}∪E₁`!
        have hpre_a_B0 : A.preimage S₄ [a] ∈ Bad 0 := (horbit 1 S₄ hS₄ [a] le_rfl).2
        have hpre_a_eq : ∀ q : Q, A.step q a = q → (q ∈ A.preimage S₄ [a] ↔ q ∈ S₄) := fun q hq => by
          simp [Aut.mem_preimage, hq]
        -- Show `∀ b : α, A.step q₆ b ≠ q₇ ∧ A.step q₇ b ≠ q₆`!
        have hno_swap_b : ∀ b : α, A.step q₆ b ≠ q₇ ∧ A.step q₇ b ≠ q₆ := by
          obtain ⟨b0, b1, b2, b3, hS₄eq⟩ := hBad0_atom S₄ hS₄B0
          have hc := hcard_atom b0 b1 b2 b3; rw [← hS₄eq, hS₄c] at hc
          have hpre_a_swap : ∀ (x : Q) (E E' : Finset Q), A.step x a = x → A.preimage E [a] = E' →
              A.preimage ({x} ∪ E) [a] = {x} ∪ E' := by
            intro x E E' hx hE; ext y
            simp only [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_union, Finset.mem_singleton]
            have hyx : A.step y a = x ↔ y = x := ⟨fun h => hbij.1 (h.trans hx.symm), fun h => h ▸ hx⟩
            have hyE : A.step y a ∈ E ↔ y ∈ E' := by rw [← hE]; simp [Aut.mem_preimage]
            rw [hyx, hyE]
          have hS4_pair : (({q₆} ∪ E₀ ∈ Bad 0 ∧ {q₆} ∪ E₁ ∈ Bad 0) ∨ ({q₇} ∪ E₀ ∈ Bad 0 ∧ {q₇} ∪ E₁ ∈ Bad 0)) := by
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc
            · right; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hS₄eq
              rw [hS₄eq] at hS₄B0 hpre_a_B0
              rw [hpre_a_swap q₇ E₁ E₀ hq7_fix haE1] at hpre_a_B0
              exact ⟨hpre_a_B0, hS₄B0⟩
            · right; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hS₄eq
              rw [hS₄eq] at hS₄B0 hpre_a_B0
              rw [hpre_a_swap q₇ E₀ E₁ hq7_fix haE0] at hpre_a_B0
              exact ⟨hS₄B0, hpre_a_B0⟩
            · left; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hS₄eq
              rw [hS₄eq] at hS₄B0 hpre_a_B0
              rw [hpre_a_swap q₆ E₁ E₀ hq6_fix haE1] at hpre_a_B0
              exact ⟨hpre_a_B0, hS₄B0⟩
            · left; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hS₄eq
              rw [hS₄eq] at hS₄B0 hpre_a_B0
              rw [hpre_a_swap q₆ E₀ E₁ hq6_fix haE0] at hpre_a_B0
              exact ⟨hS₄B0, hpre_a_B0⟩
          intro b
          have hb_B0 : A.preimage S₄ [b] ∈ Bad 0 := (horbit 1 S₄ hS₄ [b] le_rfl).2
          have hb_c4 : (A.preimage S₄ [b]).card = 4 := by rw [(horbit 1 S₄ hS₄ [b] le_rfl).1, hS₄c]
          rcases hS4_pair with ⟨h60, h61⟩ | ⟨h70, h71⟩
          · -- Every size-4 set in `Bad 0` contains `q₆` and avoids `q₇`!
            have hall6 : ∀ X ∈ Bad 0, X.card = 4 → q₆ ∈ X ∧ q₇ ∉ X := by
              intro X hX hXc; obtain ⟨c0, c1, c2, c3, rfl⟩ := hBad0_atom X hX
              have hcc := hcard_atom c0 c1 c2 c3; rw [hXc] at hcc
              cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp at hcc
              · exfalso; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hX
                exact hBad0_nc _ h60 (hcA ▸ hX)
              · exfalso; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hX
                exact hBad0_nc _ h61 (hcC ▸ hX)
              · exact ⟨by simp, by simp [hq_ne.symm, hq7_1]⟩
              · exact ⟨by simp, by simp [hq_ne.symm, hq7_0]⟩
            have hS4_67 := hall6 S₄ hS₄B0 hS₄c
            have hb_67 := hall6 (A.preimage S₄ [b]) hb_B0 hb_c4
            have hbq6 : A.step q₆ b ∈ S₄ := by simpa [Aut.mem_preimage] using hb_67.1
            have hbq7 : A.step q₇ b ∉ S₄ := by simpa [Aut.mem_preimage] using hb_67.2
            exact ⟨fun h => hS4_67.2 (h ▸ hbq6), fun h => hbq7 (h ▸ hS4_67.1)⟩
          · -- Symmetrically, every size-4 set in `Bad 0` contains `q₇` and avoids `q₆`!
            have hall7 : ∀ X ∈ Bad 0, X.card = 4 → q₇ ∈ X ∧ q₆ ∉ X := by
              intro X hX hXc; obtain ⟨c0, c1, c2, c3, rfl⟩ := hBad0_atom X hX
              have hcc := hcard_atom c0 c1 c2 c3; rw [hXc] at hcc
              cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp at hcc
              · exact ⟨by simp, by simp [hq_ne, hq6_1]⟩
              · exact ⟨by simp, by simp [hq_ne, hq6_0]⟩
              · exfalso; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hX
                exact hBad0_nc _ h70 (by rw [← hcC, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]; exact hX)
              · exfalso; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Finset.empty_union, Finset.union_empty] at hX
                exact hBad0_nc _ h71 (by rw [← hcA, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]; exact hX)
            have hS4_76 := hall7 S₄ hS₄B0 hS₄c
            have hb_76 := hall7 (A.preimage S₄ [b]) hb_B0 hb_c4
            have hbq7 : A.step q₇ b ∈ S₄ := by simpa [Aut.mem_preimage] using hb_76.1
            have hbq6 : A.step q₆ b ∉ S₄ := by simpa [Aut.mem_preimage] using hb_76.2
            exact ⟨fun h => hbq6 (h ▸ hS4_76.1), fun h => hS4_76.2 (h ▸ hbq7)⟩
        -- Now neither `Q \ {q₆}` nor `Q \ {q₇}` can lie in `Bad 1`!
        intro S hS hSc
        have hSB0 := hmono 0 1 (by decide) hS
        obtain ⟨b0, b1, b2, b3, hSeq⟩ := hBad0_atom S hSB0
        have hc := hcard_atom b0 b1 b2 b3; rw [← hSeq, hSc] at hc
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hc
        · -- `S = Finset.univ \ {q₆}`: pick `b₁` moving `q₆`!
          have hS_eq : S = Finset.univ \ {q₆} := by
            rw [hSeq]
            ext q
            simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            Finset.empty_union, Finset.union_empty,
              Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton]
            rcases hqcov q with rfl | rfl | h0 | h1
            · simp [hq_ne, hq6_0, hq6_1]
            · simp [hq_ne.symm, hq7_0, hq7_1]
            · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
              have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
              simp [hne6, hne7, h0]
            · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
              have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
              simp [hne6, hne7, h1]
          obtain ⟨b₁, hb₁_ne, hb₁_c1, hb₁_pre_ne⟩ :=
            exists_letter_moving_fixed_point A hsync hbal (by omega) hq6_fix
          obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hb₁_c1
          have hc₁_C : c₁ ∈ E₀ ∪ E₁ := by
            rcases hqcov c₁ with hc6 | hc7 | h0 | h1
            · subst c₁
              exact absurd hc₁_eq hb₁_pre_ne
            · subst c₁
              exfalso
              have hm : q₇ ∈ A.preimage {q₆} [b₁] := hc₁_eq.symm ▸ Finset.mem_singleton_self q₇
              exact (hno_swap_b b₁).2 (by simpa [Aut.mem_preimage] using hm)
            · exact Finset.mem_union_left E₁ h0
            · exact Finset.mem_union_right E₀ h1
          have hpre_eq : A.preimage S [b₁] = Finset.univ \ {c₁} := by
            rw [hS_eq, ← hc₁_eq]; ext q; simp [Aut.mem_preimage]
          exact hnot_v6_single_in_C c₁ hc₁_C (hpre_eq ▸ (horbit 1 S hS [b₁] le_rfl).2)
        · -- `S = Finset.univ \ {q₇}`: pick `b₂` moving `q₇`!
          have hS_eq : S = Finset.univ \ {q₇} := by
            rw [hSeq]
            ext q
            simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            Finset.empty_union, Finset.union_empty,
              Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton]
            rcases hqcov q with rfl | rfl | h0 | h1
            · simp [hq_ne, hq6_0, hq6_1]
            · simp [hq_ne.symm, hq7_0, hq7_1]
            · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
              have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
              simp [hne6, hne7, h0]
            · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
              have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
              simp [hne6, hne7, h1]
          obtain ⟨b₂, hb₂_ne, hb₂_c1, hb₂_pre_ne⟩ :=
            exists_letter_moving_fixed_point A hsync hbal (by omega) hq7_fix
          obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hb₂_c1
          have hc₂_C : c₂ ∈ E₀ ∪ E₁ := by
            rcases hqcov c₂ with hc6 | hc7 | h0 | h1
            · subst c₂
              exfalso
              have hm : q₆ ∈ A.preimage {q₇} [b₂] := hc₂_eq.symm ▸ Finset.mem_singleton_self q₆
              exact (hno_swap_b b₂).1 (by simpa [Aut.mem_preimage] using hm)
            · subst c₂
              exact absurd hc₂_eq hb₂_pre_ne
            · exact Finset.mem_union_left E₁ h0
            · exact Finset.mem_union_right E₀ h1
          have hpre_eq : A.preimage S [b₂] = Finset.univ \ {c₂} := by
            rw [hS_eq, ← hc₂_eq]; ext q; simp [Aut.mem_preimage]
          exact hnot_v6_single_in_C c₂ hc₂_C (hpre_eq ▸ (horbit 1 S hS [b₂] le_rfl).2)
    -- Conclude `∑ c(T i) ≤ 6` via `sum_le_of_card_caps` on `{3, 4, 6, 7}`!
    intro s T hT_rng hT_inj hT_same
    let c_of : Fin s → ℕ := fun i => ∑ k : Fin 3, if T i ∈ Bad k then 1 else 0
    have hzero : ∀ i : Fin s, (T i).card ∉ ({3, 4, 6, 7} : Finset ℕ) → c_of i = 0 := by
      intro i hni
      have hnot0 : T i ∉ Bad 0 := fun hB => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        rcases hBad0_3467 (T i) hB with h | h | h | h <;> omega
      have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
      have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
      dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
    rcases h4_or_7 with hno4 | hno7
    · let cap : ℕ → ℕ := fun k => if k = 3 then 2 else if k = 4 then 1 else if k = 6 then 1 else 2
      have hle := sum_le_of_card_caps T hT_inj c_of {3, 4, 6, 7} cap hzero (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt3
        · have hnb1 : T i ∉ Bad 1 := fun hB => hno4 (T i) hB h
          have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
          rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt6
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt7)
      have hsum_cap : ∑ k ∈ ({3, 4, 6, 7} : Finset ℕ), cap k = 6 := by decide
      rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
    · let cap : ℕ → ℕ := fun k => if k = 3 then 2 else if k = 4 then 2 else if k = 6 then 1 else 1
      have hle := sum_le_of_card_caps T hT_inj c_of {3, 4, 6, 7} cap hzero (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt3
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt4
        · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt6
        · have hnb1 : T i ∉ Bad 1 := fun hB => hno7 (T i) hB h
          have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
          rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega)
      have hsum_cap : ∑ k ∈ ({3, 4, 6, 7} : Finset ℕ), cap k = 6 := by decide
      rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
  · -- **Cycle type `(6, 2)`:** `a` swaps `{q₆} ∪ E₀` with its own complement `{q₇} ∪ E₁`,
    -- and `{q₆} ∪ E₁` with its own complement `{q₇} ∪ E₀`!
    -- By `hL6_sep`, some `w` of length `≤ 6` has nonzero dot product with one of `{q₆}∪E₀, {q₆}∪E₁`;
    -- then `w` (len `≤ 6`) and `w ++ [a]` (len `≤ 7`) have opposite signs on that pair,
    -- kicking BOTH members out of `Bad 0`, contradicting `hBad0_pair_mem`!
    exfalso
    let S₁ : Finset Q := {q₆} ∪ E₀
    let S₂ : Finset Q := {q₆} ∪ E₁
    have hS1_c : S₁.card = 4 := by
      have := hcard_atom true false true false; simpa [S₁] using this
    have hS2_c : S₂.card = 4 := by
      have := hcard_atom true false false true; simpa [S₂] using this
    have hS1_ne_S2 : S₁ ≠ S₂ := by
      intro hEq; obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E₀.card)
      have hm : e ∈ S₂ := hEq ▸ Finset.mem_union_right _ he
      rcases Finset.mem_union.mp hm with h6 | h1
      · exact hq6_0 (Finset.mem_singleton.mp h6 ▸ he)
      · exact Finset.disjoint_left.mp hE_disj he h1
    have hS1_ne_cS2 : S₁ ≠ Finset.univ \ S₂ := by
      intro hEq
      have hm : q₆ ∈ Finset.univ \ S₂ := hEq ▸ Finset.mem_union_left _ (Finset.mem_singleton_self q₆)
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (Finset.mem_singleton_self q₆))
    obtain ⟨w6, hw6_len, hne6⟩ := hL6_sep S₁ S₂ hS1_ne_S2 hS1_ne_cS2 (by omega) (by omega) (by omega) (by omega)
    have hkill_swap : ∀ (X : Finset Q),
        (∃ b0 b1 b2 b3 : Bool, X = (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then {q₇} else ∅) ∪
          (if b2 then E₀ else ∅) ∪ (if b3 then E₁ else ∅)) →
        X.card = 4 → A.preimage X [a] = Finset.univ \ X → ∑ q ∈ X, ρ A w6 q ≠ 0 → False := by
      intro X hX hXc haX hneX
      have htot := sum_ρ_subset A w6 Finset.univ; rw [Aut.preimage_univ, sub_self] at htot
      have hcompl_sum : ∑ q ∈ Finset.univ \ X, ρ A w6 q = -(∑ q ∈ X, ρ A w6 q) := by
        have hsp : ∑ q ∈ Finset.univ \ X, ρ A w6 q + ∑ q ∈ X, ρ A w6 q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot; ext q; simp
        linarith
      have hRa_X : ∑ q ∈ X, ρ A (w6 ++ [a]) q = -(∑ q ∈ X, ρ A w6 q) := by
        rw [show ρ A (w6 ++ [a]) = R A [a] (ρ A w6) from (ρ_append_replicate_a A hbij w6 1).symm,
          hsum_Ra, haX, hcompl_sum]
      have hRa_Xc : ∑ q ∈ Finset.univ \ X, ρ A (w6 ++ [a]) q = ∑ q ∈ X, ρ A w6 q := by
        have htot_a := sum_ρ_subset A (w6 ++ [a]) Finset.univ; rw [Aut.preimage_univ, sub_self] at htot_a
        have hsp : ∑ q ∈ Finset.univ \ X, ρ A (w6 ++ [a]) q + ∑ q ∈ X, ρ A (w6 ++ [a]) q = 0 := by
          rw [← Finset.sum_union Finset.sdiff_disjoint]; convert htot_a; ext q; simp
        linarith
      rcases hBad0_pair_mem X hX (by omega) (by omega) with hmem | hmem
      · have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hmem (by omega : w6.length ≤ 7)
        have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hmem (w := w6 ++ [a]) (by simp; omega)
        exact hneX (by linarith)
      · have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hmem (by omega : w6.length ≤ 7)
        have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hmem (w := w6 ++ [a]) (by simp; omega)
        exact hneX (by linarith)
    have ha_S1 : A.preimage S₁ [a] = Finset.univ \ S₁ := by
      ext q; simp only [S₁, Aut.mem_preimage, Aut.eval_singleton, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hstepE0 : A.step q a ∈ E₀ ↔ q ∈ E₁ := by rw [← haE0]; simp [Aut.mem_preimage]
      have hstep6 : A.step q a = q₆ ↔ q = q₇ := ⟨fun h => hbij.1 (h.trans hq7_swap.symm), fun h => h ▸ hq7_swap⟩
      rw [hstep6, hstepE0]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0, hq6_1]
      · simp [hq_ne.symm, hq7_0]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
        simp [hne6, hne7, h0, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        simp [hne6, h1, Finset.disjoint_left.mp hE_disj.symm h1]
    have ha_S2 : A.preimage S₂ [a] = Finset.univ \ S₂ := by
      ext q; simp only [S₂, Aut.mem_preimage, Aut.eval_singleton, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hstepE1 : A.step q a ∈ E₁ ↔ q ∈ E₀ := by rw [← haE1]; simp [Aut.mem_preimage]
      have hstep6 : A.step q a = q₆ ↔ q = q₇ := ⟨fun h => hbij.1 (h.trans hq7_swap.symm), fun h => h ▸ hq7_swap⟩
      rw [hstep6, hstepE1]
      rcases hqcov q with rfl | rfl | h0 | h1
      · simp [hq_ne, hq6_0, hq6_1]
      · simp [hq_ne.symm, hq7_1]
      · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
        simp [hne6, h0, Finset.disjoint_left.mp hE_disj h0]
      · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
        have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
        simp [hne6, hne7, h1, Finset.disjoint_left.mp hE_disj.symm h1]
    rcases hne6 with h1 | h2
    · exact hkill_swap S₁ ⟨true, false, true, false, by simp [S₁]⟩ hS1_c ha_S1 h1
    · exact hkill_swap S₂ ⟨true, false, false, true, by simp [S₂]⟩ hS2_c ha_S2 h2

end PartitionIIa

/-! ### 4. Partition III (`{q₆}, P₀ ∪ {q₇}, P₁, P₂`) -/

section PartitionIII

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Partition III (`{q₆}, P₀ ∪ {q₇}, P₁, P₂`):**
A generator `ρ A w ∈ M₀` (`|w| ≤ 4`) with `R[a] (ρ A w) ∉ M₀` has `β := ρ A w q₇ ≠ 0` and
`∑_{P₀} ρ A w = -β`:
- On `(6, 2)` (`a` swaps `q₆ ↔ q₇`): `R[a²]` (len `≤ 6`) and `R[a³]` (len `≤ 7`) have opposite signs
  on `A₁ = P₀ ∪ {q₇}` (`+β` and `-β`), kicking BOTH `A₁` and `Q \ A₁` out of `Bad 0`, contradiction!
- On `(6, 1, 1)` (`a` fixes `q₆, q₇`): `R[a]` and `R[a²]` determine the exact 7 sets of `Bad 0`
  (either `β > 0`: sizes `{2: 2, 3: 2, 4: 1, 5: 1, 7: 1}`, or `β < 0`: sizes `{3: 1, 4: 1, 5: 2, 6: 2, 7: 1}`),
  and in BOTH cases a letter `b` with `b(q₆) ≠ q₆` kills one of the two size-2/3 (or 5/6) pairs from `Bad 1`,
  yielding `∑ i, c(T i) ≤ 6 = 8 - 2`! -/
lemma n8_partition_III_cap [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync) {a : α}
    (hbal : IsCycleBalanced A a) (hn8 : Fintype.card Q = 8)
    (M₀ : Submodule ℚ (Q → ℚ))
    (Bad : Fin 3 → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin 3, k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin 3, ∀ S ∈ Bad k,
      (∀ w : List α, w.length ≤ k.1 → (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0))
    (hBad0_no : ∀ S ∈ Bad 0, ¬ ∃ w : List α, w.length ≤ 7 ∧ S.card < (A.preimage S w).card)
    (hBad0_nc : ∀ S ∈ Bad 0, Finset.univ \ S ∉ Bad 0)
    (hBad0_7 : (Bad 0).card = 7)
    (hBad0_ge2 : ∀ S ∈ Bad 0, 2 ≤ S.card)
    (hBad0_lt8 : ∀ S ∈ Bad 0, S.card < 8)
    (q₆ q₇ : Q) (P₀ P₁ P₂ : Finset Q)
    (hq_ne : q₆ ≠ q₇) (hP0_c : P₀.card = 2) (hP1_c : P₁.card = 2) (hP2_c : P₂.card = 2)
    (hq6_0 : q₆ ∉ P₀) (hq6_1 : q₆ ∉ P₁) (hq6_2 : q₆ ∉ P₂)
    (hq7_0 : q₇ ∉ P₀) (hq7_1 : q₇ ∉ P₁) (hq7_2 : q₇ ∉ P₂)
    (hdisj12 : Disjoint P₀ P₁) (hdisj13 : Disjoint P₀ P₂) (hdisj23 : Disjoint P₁ P₂)
    (hcov : ({q₆, q₇} : Finset Q) ∪ P₀ ∪ P₁ ∪ P₂ = Finset.univ)
    (haP0 : A.preimage P₀ [a] = P₂) (haP1 : A.preimage P₁ [a] = P₀) (haP2 : A.preimage P₂ [a] = P₁)
    (ha_q : (A.step q₆ a = q₆ ∧ A.step q₇ a = q₇) ∨ (A.step q₆ a = q₇ ∧ A.step q₇ a = q₆))
    (hA_M₀ : indQ {q₆} ∈ perpSubspace M₀ ∧ indQ (insert q₇ P₀) ∈ perpSubspace M₀ ∧
      indQ P₁ ∈ perpSubspace M₀ ∧ indQ P₂ ∈ perpSubspace M₀)
    (hBad0_atom : ∀ S ∈ Bad 0,
      ∃ b0 b1 b2 b3 : Bool,
        S = (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then insert q₇ P₀ else ∅) ∪
            (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅))
    (w : List α) (hw_len : w.length ≤ 4) (hw_M₀ : ρ A w ∈ M₀)
    (hβ_ne : ρ A w q₇ ≠ 0) :
    ∀ (s : ℕ) (T : Fin s → Finset Q),
      (∀ i, 2 ≤ (T i).card ∧ (T i).card < 8) →
      (∀ i j, (T i).card = (T j).card → i = j) →
      (∀ i, ∑ k : Fin 3, (if T i ∈ Bad k then 1 else 0) ≤
        ((Bad 0).filter (fun X => X.card = (T i).card)).card) →
      ∑ i : Fin s, (∑ k : Fin 3, if T i ∈ Bad k then 1 else 0) + 2 ≤ 8 := by
  classical
  have hbij := hbal.1
  have hsum_Ra := sum_R_preimage A (a := a)
  have hdot_eq : ∀ (X : Finset Q) (v : Q → ℚ), ∑ q : Q, v q * indQ X q = ∑ q ∈ X, v q := fun X v => by
    calc ∑ q : Q, v q * indQ X q
        = ∑ q : Q, if q ∈ X then v q else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ X <;> simp [indQ, hq]
      _ = ∑ q ∈ Finset.univ.filter (fun q => q ∈ X), v q := (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ X, v q := by congr 1; ext q; simp
  let β := ρ A w q₇
  have hq6_0' : ρ A w q₆ = 0 := by
    have := hA_M₀.1 (ρ A w) hw_M₀; rw [hdot_eq, Finset.sum_singleton] at this; exact this
  have hP0_eq : ∑ q ∈ P₀, ρ A w q = -β := by
    have := hA_M₀.2.1 (ρ A w) hw_M₀
    rw [hdot_eq, Finset.sum_insert hq7_0] at this; dsimp only [β]; linarith
  have hP1_0' : ∑ q ∈ P₁, ρ A w q = 0 := by
    have := hA_M₀.2.2.1 (ρ A w) hw_M₀; rwa [hdot_eq] at this
  have hP2_0' : ∑ q ∈ P₂, ρ A w q = 0 := by
    have := hA_M₀.2.2.2 (ρ A w) hw_M₀; rwa [hdot_eq] at this
  have hcard_atom : ∀ b0 b1 b2 b3 : Bool,
      ((if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then insert q₇ P₀ else ∅) ∪
       (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅)).card =
      (if b0 then 1 else 0) + (if b1 then 3 else 0) + (if b2 then 2 else 0) + (if b3 then 2 else 0) := by
    intro b0 b1 b2 b3
    have hd_sub : ∀ {X Y : Finset Q} (c₁ c₂ : Bool), Disjoint X Y →
        Disjoint (if c₁ then X else ∅) (if c₂ then Y else ∅) := fun _ _ h => by
      cases ‹Bool› <;> cases ‹Bool› <;> simp [h]
    have hd01 : Disjoint ({q₆} : Finset Q) (insert q₇ P₀) := by simp [hq_ne, hq6_0]
    have hd02 : Disjoint ({q₆} : Finset Q) P₁ := Finset.disjoint_singleton_left.mpr hq6_1
    have hd03 : Disjoint ({q₆} : Finset Q) P₂ := Finset.disjoint_singleton_left.mpr hq6_2
    have hd12 : Disjoint (insert q₇ P₀) P₁ := Finset.disjoint_insert_left.mpr ⟨hq7_1, hdisj12⟩
    have hd13 : Disjoint (insert q₇ P₀) P₂ := Finset.disjoint_insert_left.mpr ⟨hq7_2, hdisj13⟩
    have hd1 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd_sub b0 b3 hd03, hd_sub b1 b3 hd13⟩, hd_sub b2 b3 hdisj23⟩
    have hd2 := Finset.disjoint_union_left.mpr ⟨hd_sub b0 b2 hd02, hd_sub b1 b2 hd12⟩
    have hd3 := hd_sub b0 b1 hd01
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [Finset.card_insert_of_notMem hq7_0, hP0_c, hP1_c, hP2_c]
  have hρ1 : ρ A (w ++ [a]) = R A [a] (ρ A w) := (ρ_append_replicate_a A hbij w 1).symm
  have hρ2 : ρ A (w ++ [a, a]) = R A [a] (R A [a] (ρ A w)) := by
    have := (ρ_append_replicate_a A hbij w 2).symm
    rw [show List.replicate 2 a = [a] ++ [a] from rfl, R_append, LinearMap.comp_apply] at this; exact this
  have hρ3 : ρ A (w ++ [a, a, a]) = R A [a] (R A [a] (R A [a] (ρ A w))) := by
    have := (ρ_append_replicate_a A hbij w 3).symm
    rw [show List.replicate 3 a = ([a] ++ [a]) ++ [a] from rfl, R_append, R_append,
      LinearMap.comp_apply, LinearMap.comp_apply] at this; exact this
  -- Split by `ha_q`: cycle type `(6, 2)` vs `(6, 1, 1)`!
  rcases ha_q with ⟨hq6_fix, hq7_fix⟩ | ⟨hq6_swap, hq7_swap⟩
  · -- **Cycle type `(6, 1, 1)`:** `R[a]` has `(0, β, -β, 0)` and `R[a²]` has `(0, β, 0, -β)`!
    have hpre_q6 : A.preimage {q₆} [a] = {q₆} := by
      ext q; simp only [Aut.mem_preimage, Finset.mem_singleton, Aut.eval_singleton]
      exact ⟨fun h => hbij.1 (h.trans hq6_fix.symm), fun h => h ▸ hq6_fix⟩
    have hpre_q7 : A.preimage {q₇} [a] = {q₇} := by
      ext q; simp only [Aut.mem_preimage, Finset.mem_singleton, Aut.eval_singleton]
      exact ⟨fun h => hbij.1 (h.trans hq7_fix.symm), fun h => h ▸ hq7_fix⟩
    have hS_vals : ∀ (b0 b1 b2 b3 : Bool),
        let S := (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then insert q₇ P₀ else ∅) ∪
                 (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅)
        S ∈ Bad 0 →
          ((if b1 then β else 0) + (if b2 then -β else 0) ≤ 0) ∧
          ((if b1 then β else 0) + (if b3 then -β else 0) ≤ 0) := by
      intro b0 b1 b2 b3 S hS
      have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hS (w := w ++ [a]) (by simp; omega)
      have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hS (w := w ++ [a, a]) (by simp; omega)
      rw [hρ1] at h1; rw [hρ2] at h2
      have hsum_atom : ∀ (f : Q → ℚ), ∑ q ∈ S, f q =
          (if b0 then f q₆ else 0) + (if b1 then f q₇ + ∑ q ∈ P₀, f q else 0) +
          (if b2 then ∑ q ∈ P₁, f q else 0) + (if b3 then ∑ q ∈ P₂, f q else 0) := by
        intro f
        have hd_sub : ∀ {X Y : Finset Q} (c₁ c₂ : Bool), Disjoint X Y →
            Disjoint (if c₁ then X else ∅) (if c₂ then Y else ∅) := fun _ _ h => by
          cases ‹Bool› <;> cases ‹Bool› <;> simp [h]
        have hd01 : Disjoint ({q₆} : Finset Q) (insert q₇ P₀) := by simp [hq_ne, hq6_0]
        have hd02 : Disjoint ({q₆} : Finset Q) P₁ := Finset.disjoint_singleton_left.mpr hq6_1
        have hd03 : Disjoint ({q₆} : Finset Q) P₂ := Finset.disjoint_singleton_left.mpr hq6_2
        have hd12 : Disjoint (insert q₇ P₀) P₁ := Finset.disjoint_insert_left.mpr ⟨hq7_1, hdisj12⟩
        have hd13 : Disjoint (insert q₇ P₀) P₂ := Finset.disjoint_insert_left.mpr ⟨hq7_2, hdisj13⟩
        have hd1 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hd_sub b0 b3 hd03, hd_sub b1 b3 hd13⟩, hd_sub b2 b3 hdisj23⟩
        have hd2 := Finset.disjoint_union_left.mpr ⟨hd_sub b0 b2 hd02, hd_sub b1 b2 hd12⟩
        have hd3 := hd_sub b0 b1 hd01
        dsimp only [S]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [Finset.sum_insert hq7_0]
      have hRa_q6 : R A [a] (ρ A w) q₆ = 0 := by
        rw [← Finset.sum_singleton (f := R A [a] (ρ A w)), hsum_Ra, hpre_q6, Finset.sum_singleton, hq6_0']
      have hRa_q7 : R A [a] (ρ A w) q₇ = β := by
        rw [← Finset.sum_singleton (f := R A [a] (ρ A w)), hsum_Ra, hpre_q7, Finset.sum_singleton]
      have hRa2_q6 : R A [a] (R A [a] (ρ A w)) q₆ = 0 := by
        rw [← Finset.sum_singleton (f := R A [a] _), hsum_Ra, hpre_q6, Finset.sum_singleton, hRa_q6]
      have hRa2_q7 : R A [a] (R A [a] (ρ A w)) q₇ = β := by
        rw [← Finset.sum_singleton (f := R A [a] _), hsum_Ra, hpre_q7, Finset.sum_singleton, hRa_q7]
      rw [hsum_atom] at h1 h2
      simp only [hRa_q6, hRa_q7, hRa2_q6, hRa2_q7, hsum_Ra, haP0, haP1, haP2,
        hP0_eq, hP1_0', hP2_0'] at h1 h2
      constructor <;> (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp at h1 h2 ⊢ <;> linarith)
    -- Obtain letter `b` moving `q₆` (`A.step q₆ b ≠ q₆`)!
    obtain ⟨b, hb_q6, _, _⟩ := exists_letter_moving_fixed_point A hsync hbal (by omega) hq6_fix
    intro s T hT_rng hT_inj hT_same
    let c_of : Fin s → ℕ := fun i => ∑ k : Fin 3, if T i ∈ Bad k then 1 else 0
    -- Split by sign of `β ≠ 0`:
    rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
    · change β < 0 at hβ_neg -- **Subcase `β < 0`:** every `S ∈ Bad 0` has `b1 = true` (since `b1 = false` and `b2` or `b3` true gives `-β > 0`,
      -- and `(true, false, false, false) = {q₆}` has size `1`, impossible by `hBad0_ge2`!).
      -- Sizes in `Bad 0`: `{3: 1, 4: 1, 5: 2, 6: 2, 7: 1}`!
      have hb1_true : ∀ S ∈ Bad 0, ∀ b0 b1 b2 b3 : Bool,
          S = (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then insert q₇ P₀ else ∅) ∪
              (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅) → b1 = true := by
        intro S hS b0 b1 b2 b3 hEq; subst hEq
        obtain ⟨h1, h2⟩ := hS_vals b0 b1 b2 b3 hS
        have hc := hcard_atom b0 b1 b2 b3; have hge := hBad0_ge2 _ hS
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          simp at h1 h2 hc hge ⊢ <;>
          first | rfl | omega | linarith
      have hBad0_34567 : ∀ S ∈ Bad 0, S.card ∈ ({3, 4, 5, 6, 7} : Finset ℕ) := by
        intro S hS; obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
        have h1t := hb1_true S hS b0 b1 b2 b3 hEq
        have hc := hcard_atom b0 b1 b2 b3; rw [← hEq] at hc; have hlt := hBad0_lt8 S hS
        subst h1t; cases b0 <;> cases b2 <;> cases b3 <;>
          simp only [↓reduceIte, add_zero, zero_add] at hc <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
      have hcnt3 : ((Bad 0).filter (fun X => X.card = 3)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 3) ⊆ {insert q₇ P₀} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          have h1t := hb1_true S hSB b0 b1 b2 b3 hEq; subst h1t
          have hc := hcard_atom b0 true b2 b3; rw [← hEq, hSc] at hc
          cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt4 : ((Bad 0).filter (fun X => X.card = 4)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 4) ⊆ {{q₆} ∪ insert q₇ P₀} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          have h1t := hb1_true S hSB b0 b1 b2 b3 hEq; subst h1t
          have hc := hcard_atom b0 true b2 b3; rw [← hEq, hSc] at hc
          cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt7 : ((Bad 0).filter (fun X => X.card = 7)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 7) ⊆ {insert q₇ P₀ ∪ P₁ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          have h1t := hb1_true S hSB b0 b1 b2 b3 hEq; subst h1t
          have hc := hcard_atom b0 true b2 b3; rw [← hEq, hSc] at hc
          cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt5 : ((Bad 0).filter (fun X => X.card = 5)).card ≤ 2 := by
        have hsub : (Bad 0).filter (fun X => X.card = 5) ⊆ {insert q₇ P₀ ∪ P₁, insert q₇ P₀ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          have h1t := hb1_true S hSB b0 b1 b2 b3 hEq; subst h1t
          have hc := hcard_atom b0 true b2 b3; rw [← hEq, hSc] at hc
          cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hcnt6 : ((Bad 0).filter (fun X => X.card = 6)).card ≤ 2 := by
        have hsub : (Bad 0).filter (fun X => X.card = 6) ⊆
            {{q₆} ∪ insert q₇ P₀ ∪ P₁, {q₆} ∪ insert q₇ P₀ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          have h1t := hb1_true S hSB b0 b1 b2 b3 hEq; subst h1t
          have hc := hcard_atom b0 true b2 b3; rw [← hEq, hSc] at hc
          cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- Notice `insert q₇ P₀ ∪ P₂ ∉ Bad 1` and `{q₆} ∪ insert q₇ P₀ ∪ P₂ ∉ Bad 1`, because their `a⁻¹`-preimages
      -- contain `q₇` WITHOUT `P₀` (since `a⁻¹(P₀) = P₂` and `a⁻¹(P₂) = P₁`), hence cannot lie in `Bad 0`!
      have hnot_P2_B1 : ∀ (b0 : Bool),
          ((if b0 then ({q₆} : Finset Q) else ∅) ∪ insert q₇ P₀ ∪ P₂) ∉ Bad 1 := by
        intro b0 hB1
        have hpre := (horbit 1 _ hB1 [a] le_rfl).2
        obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom _ hpre
        have hc1 := hb1_true _ hpre c0 c1 c2 c3 hEq; subst hc1
        -- `P₀ ⊆ A.preimage ... [a]`? Wait: `A.step p a ∈ P₁` for `p ∈ P₀` (`haP1`), and `P₁` is DISJOINT from `...`!
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < P₀.card)
        have hp0_in : p0 ∈ A.preimage ((if b0 then ({q₆} : Finset Q) else ∅) ∪ insert q₇ P₀ ∪ P₂) [a] := by
          rw [hEq]; simp [hp0]
        have hp0_pre : p0 ∈ A.preimage P₁ [a] := by rw [haP1]; exact hp0
        have hstep_P1 : A.step p0 a ∈ P₁ := by simpa [Aut.mem_preimage] using hp0_pre
        rw [Aut.mem_preimage, Aut.eval_singleton] at hp0_in
        simp only [Finset.mem_union, Finset.mem_insert] at hp0_in
        rcases hp0_in with (hb0 | h7 | h0) | h2
        · cases b0
          · simp at hb0
          · exact hq6_1 (Finset.mem_singleton.mp hb0 ▸ hstep_P1)
        · exact hq7_1 (h7 ▸ hstep_P1)
        · exact Finset.disjoint_left.mp hdisj12 h0 hstep_P1
        · exact Finset.disjoint_left.mp hdisj23 hstep_P1 h2
      -- Now use `b` with `A.step q₆ b ≠ q₆`:
      -- either `A.step q₆ b ∈ insert q₇ P₀ ∪ P₁` (kills size 5 from `Bad 1`!)
      -- or `A.step q₆ b ∉ insert q₇ P₀ ∪ P₁` (kills size 6 from `Bad 1`!)
      have h5_or_6 : (∀ S ∈ Bad 1, S.card ≠ 5) ∨ (∀ S ∈ Bad 1, S.card ≠ 6) := by
        by_cases hmem : A.step q₆ b ∈ insert q₇ P₀ ∪ P₁
        · left; intro S hS hSc
          have hSB0 := hmono 0 1 (by decide) hS
          obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom S hSB0
          have hc1 := hb1_true S hSB0 c0 c1 c2 c3 hEq; subst hc1
          have hc := hcard_atom c0 true c2 c3; rw [← hEq, hSc] at hc
          cases c0 <;> cases c2 <;> cases c3 <;> simp at hc
          · simp at hEq
            exact hnot_P2_B1 false (by simpa [hEq] using hS)
          · simp at hEq
            have hS_eq : S = insert q₇ P₀ ∪ P₁ := by simpa using hEq
            have hpre := (horbit 1 S hS [b] le_rfl).2
            have hprec : (A.preimage S [b]).card = 5 := by rw [(horbit 1 S hS [b] le_rfl).1, hSc]
            have hq6_in : q₆ ∈ A.preimage S [b] := by
              rw [Aut.mem_preimage, Aut.eval_singleton, hS_eq]
              simpa [Finset.insert_union] using hmem
            obtain ⟨d0, d1, d2, d3, hEq'⟩ := hBad0_atom _ hpre
            have hd1 := hb1_true _ hpre d0 d1 d2 d3 hEq'; subst hd1
            have hdc := hcard_atom d0 true d2 d3; rw [← hEq', hprec] at hdc
            cases d0 <;> cases d2 <;> cases d3 <;> simp at hdc <;>
              (rw [hEq'] at hq6_in; simp [hq_ne, hq6_0, hq6_1, hq6_2] at hq6_in)
        · right; intro S hS hSc
          have hSB0 := hmono 0 1 (by decide) hS
          obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom S hSB0
          have hc1 := hb1_true S hSB0 c0 c1 c2 c3 hEq; subst hc1
          have hc := hcard_atom c0 true c2 c3; rw [← hEq, hSc] at hc
          cases c0 <;> cases c2 <;> cases c3 <;> simp at hc
          · exact hnot_P2_B1 true (by simpa [hEq] using hS)
          · simp at hEq
            have hS_eq : S = ({q₆} : Finset Q) ∪ insert q₇ P₀ ∪ P₁ := by simpa using hEq
            have hpre := (horbit 1 S hS [b] le_rfl).2
            have hprec : (A.preimage S [b]).card = 6 := by rw [(horbit 1 S hS [b] le_rfl).1, hSc]
            have hq6_not_in : q₆ ∉ A.preimage S [b] := by
              rw [Aut.mem_preimage, Aut.eval_singleton, hS_eq]
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, not_or]
              exact ⟨⟨hb_q6, fun h => hmem (by simp [h]), fun h => hmem (by simp [h])⟩,
                fun h => hmem (by simp [h])⟩
            obtain ⟨d0, d1, d2, d3, hEq'⟩ := hBad0_atom _ hpre
            have hd1 := hb1_true _ hpre d0 d1 d2 d3 hEq'; subst hd1
            have hdc := hcard_atom d0 true d2 d3; rw [← hEq', hprec] at hdc
            cases d0 <;> cases d2 <;> cases d3 <;> simp at hdc <;>
              (apply hq6_not_in; rw [hEq']; simp)
      have hzero : ∀ i : Fin s, (T i).card ∉ ({3, 4, 5, 6, 7} : Finset ℕ) → c_of i = 0 := by
        intro i hni
        have hnot0 : T i ∉ Bad 0 := fun hB => hni (hBad0_34567 (T i) hB)
        have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
        have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
        dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
      rcases h5_or_6 with hno5 | hno6
      · let cap : ℕ → ℕ := fun k => if k = 6 then 2 else 1
        have hle := sum_le_of_card_caps T hT_inj c_of {3, 4, 5, 6, 7} cap hzero (fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt3
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt4
          · have hnb1 : T i ∉ Bad 1 := fun hB => hno5 (T i) hB h
            have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
            rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt6
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt7)
        have hsum_cap : ∑ k ∈ ({3, 4, 5, 6, 7} : Finset ℕ), cap k = 6 := by decide
        rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
      · let cap : ℕ → ℕ := fun k => if k = 5 then 2 else 1
        have hle := sum_le_of_card_caps T hT_inj c_of {3, 4, 5, 6, 7} cap hzero (fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt3
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt4
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt5
          · have hnb1 : T i ∉ Bad 1 := fun hB => hno6 (T i) hB h
            have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
            rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt7)
        have hsum_cap : ∑ k ∈ ({3, 4, 5, 6, 7} : Finset ℕ), cap k = 6 := by decide
        rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
    · -- **Subcase `β > 0`:** every `S ∈ Bad 0` has `b1 = false` OR `(b0,b1,b2,b3) = (false,true,true,true)` (`Q \ {q₆}`, size 7)!
      change 0 < β at hβ_pos
      -- Sizes in `Bad 0`: `{2: 2, 3: 2, 4: 1, 5: 1, 7: 1}`!
      have hbad_shape : ∀ S ∈ Bad 0, ∀ b0 b1 b2 b3 : Bool,
          S = (if b0 then ({q₆} : Finset Q) else ∅) ∪ (if b1 then insert q₇ P₀ else ∅) ∪
              (if b2 then P₁ else ∅) ∪ (if b3 then P₂ else ∅) →
          b1 = false ∨ (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = true) := by
        intro S hS b0 b1 b2 b3 hEq; subst hEq
        obtain ⟨h1, h2⟩ := hS_vals b0 b1 b2 b3 hS
        have hc := hcard_atom b0 b1 b2 b3; have hlt := hBad0_lt8 _ hS
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add,
            add_neg_cancel, le_refl, true_and, and_true, or_false, false_or] at h1 h2 hc hlt ⊢ <;>
          first | trivial | omega | linarith
      have hBad0_23457 : ∀ S ∈ Bad 0, S.card ∈ ({2, 3, 4, 5, 7} : Finset ℕ) := by
        intro S hS; obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
        have hsh := hbad_shape S hS b0 b1 b2 b3 hEq
        have hc := hcard_atom b0 b1 b2 b3; rw [← hEq] at hc; have hge := hBad0_ge2 S hS
        rcases hsh with rfl | ⟨rfl, rfl, rfl, rfl⟩
        · cases b0 <;> cases b2 <;> cases b3 <;>
            try simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              add_zero, zero_add] at hc <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
        · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            add_zero, zero_add] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcnt4 : ((Bad 0).filter (fun X => X.card = 4)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 4) ⊆ {P₁ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          rcases hbad_shape S hSB b0 b1 b2 b3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom b0 false b2 b3; rw [← hEq, hSc] at hc
            cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt5 : ((Bad 0).filter (fun X => X.card = 5)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 5) ⊆ {{q₆} ∪ P₁ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          rcases hbad_shape S hSB b0 b1 b2 b3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom b0 false b2 b3; rw [← hEq, hSc] at hc
            cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt7 : ((Bad 0).filter (fun X => X.card = 7)).card ≤ 1 := by
        have hsub : (Bad 0).filter (fun X => X.card = 7) ⊆ {insert q₇ P₀ ∪ P₁ ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          rcases hbad_shape S hSB b0 b1 b2 b3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom b0 false b2 b3; rw [← hEq, hSc] at hc
            cases b0 <;> cases b2 <;> cases b3 <;> simp at hc
          · rw [hEq]; simp
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcnt2 : ((Bad 0).filter (fun X => X.card = 2)).card ≤ 2 := by
        have hsub : (Bad 0).filter (fun X => X.card = 2) ⊆ {P₁, P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          rcases hbad_shape S hSB b0 b1 b2 b3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom b0 false b2 b3; rw [← hEq, hSc] at hc
            cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hcnt3 : ((Bad 0).filter (fun X => X.card = 3)).card ≤ 2 := by
        have hsub : (Bad 0).filter (fun X => X.card = 3) ⊆ {{q₆} ∪ P₁, {q₆} ∪ P₂} := by
          intro S hS; have hSB := (Finset.mem_filter.mp hS).1; have hSc := (Finset.mem_filter.mp hS).2
          obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hSB
          rcases hbad_shape S hSB b0 b1 b2 b3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom b0 false b2 b3; rw [← hEq, hSc] at hc
            cases b0 <;> cases b2 <;> cases b3 <;> simp at hc <;> (rw [hEq]; simp)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- `P₁ ∉ Bad 1` and `{q₆} ∪ P₁ ∉ Bad 1` (since `a⁻¹(P₁) = P₀`, which misses `q₇`!)
      have hnot_P1_B1 : ∀ (b0 : Bool), ((if b0 then ({q₆} : Finset Q) else ∅) ∪ P₁) ∉ Bad 1 := by
        intro b0 hB1
        have hpre := (horbit 1 _ hB1 [a] le_rfl).2
        have hprec : (A.preimage ((if b0 then ({q₆} : Finset Q) else ∅) ∪ P₁) [a]).card =
            if b0 then 3 else 2 := by
          rw [(horbit 1 _ hB1 [a] le_rfl).1]
          have := hcard_atom b0 false true false; cases b0 <;> simpa using this
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < P₀.card)
        have hp0_in : p0 ∈ A.preimage ((if b0 then ({q₆} : Finset Q) else ∅) ∪ P₁) [a] := by
          rw [Aut.mem_preimage, Aut.eval_singleton]; apply Finset.mem_union_right
          have hp0_pre : p0 ∈ A.preimage P₁ [a] := by rw [haP1]; exact hp0
          have hstep_P1 : A.step p0 a ∈ P₁ := by simpa [Aut.mem_preimage] using hp0_pre
          exact hstep_P1
        obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom _ hpre
        rcases hbad_shape _ hpre c0 c1 c2 c3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
        · have hcc := hcard_atom c0 false c2 c3; rw [← hEq, hprec] at hcc
          rw [hEq] at hp0_in
          have hp0_n6 : p0 ≠ q₆ := fun h => hq6_0 (h ▸ hp0)
          have hp0_n1 : p0 ∉ P₁ := Finset.disjoint_left.mp hdisj12 hp0
          have hp0_n2 : p0 ∉ P₂ := Finset.disjoint_left.mp hdisj13 hp0
          cases c0 <;> cases c2 <;> cases c3 <;> simp [hp0_n6, hp0_n1, hp0_n2] at hp0_in
        · have hcc := hcard_atom false true true true; rw [← hEq, hprec] at hcc; cases b0 <;> simp at hcc
      -- Use `b` with `A.step q₆ b ≠ q₆`: either `A.step q₆ b ∈ P₂` (kills size 2 from `Bad 1`)
      -- or `A.step q₆ b ∉ P₂` (kills size 3 from `Bad 1`)!
      have h2_or_3 : (∀ S ∈ Bad 1, S.card ≠ 2) ∨ (∀ S ∈ Bad 1, S.card ≠ 3) := by
        by_cases hmem : A.step q₆ b ∈ P₂
        · left; intro S hS hSc
          have hSB0 := hmono 0 1 (by decide) hS
          obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom S hSB0
          rcases hbad_shape S hSB0 c0 c1 c2 c3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom c0 false c2 c3; rw [← hEq, hSc] at hc
            cases c0 <;> cases c2 <;> cases c3 <;> simp at hc
            · have hpre := (horbit 1 S hS [b] le_rfl).2
              have hprec : (A.preimage S [b]).card = 2 := by rw [(horbit 1 S hS [b] le_rfl).1, hSc]
              have hq6_in : q₆ ∈ A.preimage S [b] := by
                rw [Aut.mem_preimage, Aut.eval_singleton, hEq]; simpa using hmem
              obtain ⟨d0, d1, d2, d3, hEq'⟩ := hBad0_atom _ hpre
              rcases hbad_shape _ hpre d0 d1 d2 d3 hEq' with rfl | ⟨rfl, rfl, rfl, rfl⟩
              · have hdc := hcard_atom d0 false d2 d3; rw [← hEq', hprec] at hdc
                cases d0 <;> cases d2 <;> cases d3 <;> simp at hdc <;>
                  (rw [hEq'] at hq6_in; simp [hq6_1, hq6_2] at hq6_in)
              · have hdc := hcard_atom false true true true; rw [← hEq', hprec] at hdc; simp at hdc
            · simp at hEq
              exact hnot_P1_B1 false (by simpa [hEq] using hS)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
        · right; intro S hS hSc
          have hSB0 := hmono 0 1 (by decide) hS
          obtain ⟨c0, c1, c2, c3, hEq⟩ := hBad0_atom S hSB0
          rcases hbad_shape S hSB0 c0 c1 c2 c3 hEq with rfl | ⟨rfl, rfl, rfl, rfl⟩
          · have hc := hcard_atom c0 false c2 c3; rw [← hEq, hSc] at hc
            cases c0 <;> cases c2 <;> cases c3 <;> simp at hc
            · have hpre := (horbit 1 S hS [b] le_rfl).2
              have hprec : (A.preimage S [b]).card = 3 := by rw [(horbit 1 S hS [b] le_rfl).1, hSc]
              have hq6_not_in : q₆ ∉ A.preimage S [b] := by
                rw [Aut.mem_preimage, Aut.eval_singleton, hEq]
                simp [hb_q6, hmem]
              obtain ⟨d0, d1, d2, d3, hEq'⟩ := hBad0_atom _ hpre
              rcases hbad_shape _ hpre d0 d1 d2 d3 hEq' with rfl | ⟨rfl, rfl, rfl, rfl⟩
              · have hdc := hcard_atom d0 false d2 d3; rw [← hEq', hprec] at hdc
                cases d0 <;> cases d2 <;> cases d3 <;> simp at hdc <;>
                  (apply hq6_not_in; rw [hEq']; simp)
              · have hdc := hcard_atom false true true true; rw [← hEq', hprec] at hdc; simp at hdc
            · simp at hEq
              exact hnot_P1_B1 true (by simpa [hEq] using hS)
          · have hc := hcard_atom false true true true; rw [← hEq, hSc] at hc; simp at hc
      have hzero : ∀ i : Fin s, (T i).card ∉ ({2, 3, 4, 5, 7} : Finset ℕ) → c_of i = 0 := by
        intro i hni
        have hnot0 : T i ∉ Bad 0 := fun hB => hni (hBad0_23457 (T i) hB)
        have hnot1 : T i ∉ Bad 1 := fun hB => hnot0 (hmono 0 1 (by decide) hB)
        have hnot2 : T i ∉ Bad 2 := fun hB => hnot0 (hmono 0 2 (by decide) hB)
        dsimp only [c_of]; rw [Fin.sum_univ_three]; simp [hnot0, hnot1, hnot2]
      rcases h2_or_3 with hno2 | hno3
      · let cap : ℕ → ℕ := fun k => if k = 3 then 2 else 1
        have hle := sum_le_of_card_caps T hT_inj c_of {2, 3, 4, 5, 7} cap hzero (fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h
          · have hnb1 : T i ∉ Bad 1 := fun hB => hno2 (T i) hB h
            have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
            rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt3
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt4
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt5
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt7)
        have hsum_cap : ∑ k ∈ ({2, 3, 4, 5, 7} : Finset ℕ), cap k = 6 := by decide
        rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
      · let cap : ℕ → ℕ := fun k => if k = 2 then 2 else 1
        have hle := sum_le_of_card_caps T hT_inj c_of {2, 3, 4, 5, 7} cap hzero (fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt2
          · have hnb1 : T i ∉ Bad 1 := fun hB => hno3 (T i) hB h
            have hnb2 : T i ∉ Bad 2 := fun hB => hnb1 (hmono 1 2 (by decide) hB)
            rw [h]; dsimp only [c_of, cap]; rw [Fin.sum_univ_three]; simp [hnb1, hnb2]; split_ifs <;> omega
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt4
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt5
          · have hs := hT_same i; rw [h] at hs ⊢; exact le_trans hs hcnt7)
        have hsum_cap : ∑ k ∈ ({2, 3, 4, 5, 7} : Finset ℕ), cap k = 6 := by decide
        rw [hsum_cap] at hle; change ∑ i : Fin s, c_of i + 2 ≤ 8; omega
  · -- **Cycle type `(6, 2)` (`a` swaps `q₆ ↔ q₇`):**
    -- `R[a²] (ρ A w)` (len `≤ 6`) has `+β` on `A₁ = insert q₇ P₀`, while `R[a³] (ρ A w)` (len `≤ 7`)
    -- has `-β` on `A₁`, so NEITHER `A₁` NOR `Q \ A₁` can lie in `Bad 0`, contradicting `|Bad 0| = 7`!
    exfalso
    have hpre_q6 : A.preimage {q₆} [a] = {q₇} := by
      ext q; simp only [Aut.mem_preimage, Finset.mem_singleton, Aut.eval_singleton]
      exact ⟨fun h => hbij.1 (h.trans hq7_swap.symm), fun h => by simpa [h] using hq7_swap⟩
    have hpre_q7 : A.preimage {q₇} [a] = {q₆} := by
      ext q; simp only [Aut.mem_preimage, Finset.mem_singleton, Aut.eval_singleton]
      exact ⟨fun h => hbij.1 (h.trans hq6_swap.symm), fun h => by simpa [h] using hq6_swap⟩
    let A₁ : Finset Q := insert q₇ P₀
    have hA1_2 : ∑ q ∈ A₁, ρ A (w ++ [a, a]) q = β := by
      rw [hρ2]; dsimp only [A₁]
      rw [Finset.sum_insert hq7_0]
      have h1 : R A [a] (R A [a] (ρ A w)) q₇ = β := by
        rw [← Finset.sum_singleton (f := R A [a] _), hsum_Ra, hpre_q7,
          hsum_Ra, hpre_q6, Finset.sum_singleton]
      rw [h1, hsum_Ra, haP0, hsum_Ra, haP2, hP1_0', add_zero]
    have hA1_3 : ∑ q ∈ A₁, ρ A (w ++ [a, a, a]) q = -β := by
      rw [hρ3]; dsimp only [A₁]
      rw [Finset.sum_insert hq7_0]
      have h1 : R A [a] (R A [a] (R A [a] (ρ A w))) q₇ = 0 := by
        rw [← Finset.sum_singleton (f := R A [a] _), hsum_Ra, hpre_q7,
          hsum_Ra, hpre_q6, hsum_Ra, hpre_q7, Finset.sum_singleton, hq6_0']
      rw [h1, hsum_Ra, haP0, hsum_Ra, haP2, hsum_Ra, haP1, hP0_eq, zero_add]
    have hA1_not : A₁ ∉ Bad 0 := fun hB => by
      have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hB (w := w ++ [a, a]) (by simp; omega)
      have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hB (w := w ++ [a, a, a]) (by simp; omega)
      rw [hA1_2] at h1; rw [hA1_3] at h2; exact hβ_ne (by linarith)
    have hA1c_not : Finset.univ \ A₁ ∉ Bad 0 := fun hB => by
      have h1 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hB (w := w ++ [a, a]) (by simp; omega)
      have h2 := sum_ρ_le_zero_of_Bad0 A (Bad 0) hBad0_no hB (w := w ++ [a, a, a]) (by simp; omega)
      have ht2 := sum_ρ_subset A (w ++ [a, a]) Finset.univ; rw [Aut.preimage_univ, sub_self] at ht2
      have ht3 := sum_ρ_subset A (w ++ [a, a, a]) Finset.univ; rw [Aut.preimage_univ, sub_self] at ht3
      have hs2 : ∑ q ∈ Finset.univ \ A₁, ρ A (w ++ [a, a]) q + ∑ q ∈ A₁, ρ A (w ++ [a, a]) q = 0 := by
        rw [← Finset.sum_union Finset.sdiff_disjoint]; convert ht2; ext q; simp
      have hs3 : ∑ q ∈ Finset.univ \ A₁, ρ A (w ++ [a, a, a]) q + ∑ q ∈ A₁, ρ A (w ++ [a, a, a]) q = 0 := by
        rw [← Finset.sum_union Finset.sdiff_disjoint]; convert ht3; ext q; simp
      rw [hA1_2] at hs2; rw [hA1_3] at hs3; exact hβ_ne (by linarith)
    -- `Bad 0` is missing the pair `{A₁, Q \ A₁}`, contradicting `|Bad 0| = 7`!
    let mkS : Bool × Bool × Bool × Bool → Finset Q := fun t =>
      (if t.1 then ({q₆} : Finset Q) else ∅) ∪ (if t.2.1 then insert q₇ P₀ else ∅) ∪
      (if t.2.2.1 then P₁ else ∅) ∪ (if t.2.2.2 then P₂ else ∅)
    let good : Finset (Bool × Bool × Bool × Bool) :=
      (Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter
        (fun t => t ≠ (false, false, false, false) ∧ t ≠ (true, true, true, true) ∧
          t ≠ (false, true, false, false) ∧ t ≠ (true, false, true, true))
    have hgood_12 : good.card = 12 := by decide
    have hG_sub : Bad 0 ∪ (Bad 0).image (fun S => Finset.univ \ S) ⊆ good.image mkS := by
      have hcompl_mk : ∀ t : Bool × Bool × Bool × Bool, Finset.univ \ mkS t = mkS (!t.1, !t.2.1, !t.2.2.1, !t.2.2.2) := by
        rintro ⟨b0, b1, b2, b3⟩
        ext q
        simp only [mkS, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        have hqcov : q = q₆ ∨ q = q₇ ∨ q ∈ P₀ ∨ q ∈ P₁ ∨ q ∈ P₂ := by
          have hm : q ∈ ({q₆, q₇} : Finset Q) ∪ P₀ ∪ P₁ ∪ P₂ := by rw [hcov]; exact Finset.mem_univ q
          rcases Finset.mem_union.mp hm with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_union.mp h with h | h
              · rcases Finset.mem_insert.mp h with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
              · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        rcases hqcov with rfl | rfl | h0 | h1 | h2
        · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [hq_ne, hq6_0, hq6_1, hq6_2]
        · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [hq_ne.symm, hq7_0, hq7_1, hq7_2]
        · have hne6 : q ≠ q₆ := fun h => hq6_0 (h ▸ h0)
          have hne7 : q ≠ q₇ := fun h => hq7_0 (h ▸ h0)
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [hne6, hne7, h0, Finset.disjoint_left.mp hdisj12 h0,
              Finset.disjoint_left.mp hdisj13 h0]
        · have hne6 : q ≠ q₆ := fun h => hq6_1 (h ▸ h1)
          have hne7 : q ≠ q₇ := fun h => hq7_1 (h ▸ h1)
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [hne6, hne7, h1, Finset.disjoint_left.mp hdisj12.symm h1,
              Finset.disjoint_left.mp hdisj23 h1]
        · have hne6 : q ≠ q₆ := fun h => hq6_2 (h ▸ h2)
          have hne7 : q ≠ q₇ := fun h => hq7_2 (h ▸ h2)
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp [hne6, hne7, h2, Finset.disjoint_left.mp hdisj13.symm h2,
              Finset.disjoint_left.mp hdisj23.symm h2]
      have hmk_bad : ∀ S ∈ Bad 0, ∃ t ∈ good, mkS t = S := by
        intro S hS; obtain ⟨b0, b1, b2, b3, hEq⟩ := hBad0_atom S hS
        refine ⟨(b0, b1, b2, b3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, hEq.symm⟩
        · intro h; simp at h; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hEq
          have := hBad0_ge2 S hS; rw [hEq] at this; simp at this
        · intro h; simp at h; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hEq
          have := hcard_atom true true true true; rw [← hEq] at this
          simp only [↓reduceIte] at this
          have := hBad0_lt8 S hS; omega
        · intro h; simp at h; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hEq
          apply hA1_not; convert hS using 1; rw [hEq]; simp [A₁]
        · intro h; simp at h; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hEq
          apply hA1c_not; have hc := hcompl_mk (false, true, false, false)
          have hA1eq : mkS (false, true, false, false) = A₁ := by simp [mkS, A₁]
          rw [hA1eq] at hc; rw [hc]; convert hS using 1; rw [hEq]; rfl
      intro S hS
      rcases Finset.mem_union.mp hS with h | h
      · obtain ⟨t, ht, rfl⟩ := hmk_bad S h; exact Finset.mem_image_of_mem mkS ht
      · rcases Finset.mem_image.mp h with ⟨S', hS', rfl⟩
        obtain ⟨t, ht, hteq⟩ := hmk_bad S' hS'
        rw [← hteq, hcompl_mk t]
        refine Finset.mem_image_of_mem mkS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have htm := (Finset.mem_filter.mp ht).2
        rcases t with ⟨b0, b1, b2, b3⟩
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at htm ⊢
    have hdisj : Disjoint (Bad 0) ((Bad 0).image (fun S => Finset.univ \ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨S', hS', rfl⟩; exact hBad0_nc S' hS' h1
    have hc14 : (Bad 0 ∪ (Bad 0).image (fun S => Finset.univ \ S)).card = 14 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun S₁ S₂ h => by
        have := congrArg (fun Z => Finset.univ \ Z) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this), hBad0_7]
    have hle := le_trans (Finset.card_le_card hG_sub) Finset.card_image_le
    omega

end PartitionIII

end Cerny.OrderSixN8Parts
