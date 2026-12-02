import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.NewDiscoveries
import Cerny.PreimageOrbitGrowth
import Cerny.NoStarBridge

/-!
# Order 8 Minimal Structure & Rank Reduction (`Cerny/OrderEightRankReduction.lean`)

Formalizes the structural properties of Order 8 minimal balanced automata (`K₀' = V₈`, i.e.,
`R[a]^4 x + x = 0` on `K₀'`):
1. **Antipodal preimage identity (`preimage_antipodal_sum_eq_two_of_V8`)**:
   Every letter `σ` satisfies `|preimage {q · a^4} [σ]| + |preimage {q} [σ]| = 2` for all `q`,
   so every state has preimage size in `{0, 1, 2}`, and every state in an orbit of size `1, 2, 4`
   has preimage size exactly `1`.
2. **Orbit-4 parity (`card_preimage_eq_one_of_a4_fix`)**:
   Any letter `σ` acts with uniform preimage size `1` on all orbits of size dividing `4`.
3. **Unified Order 8 assembly (`order_eight_balanced_cerny_of_bounded_bad0`)**:
   Combines `order_eight_balanced_cerny_nonminimal` (`dim ≥ 5` for `n ≥ 9`, `dim ≥ 4` for `n ≥ 17`)
   with `cerny_of_bounded_excess_orbit` whenever `|Bad 0 ∩ {X | 2 ≤ |X|}| + 2 ≤ n`
   (which holds for `n ≥ 14` under the NO-STAR bound `≤ 3 * 2^2 = 12`).
-/

namespace Cerny.OrderEightRankReduction

open Cerny BalancedPermutations Cerny.NewDiscoveries Cerny.PreimageOrbitGrowth

section AntipodalStructure

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- On `V₈ = ker (R[a]^4 + I)`, for every `x ∈ K₀'` and every state `q`,
`x (q · a^4) + x q = 0`. -/
lemma antipodal_sum_eq_zero_of_V8 (A : Aut Q α) (a : α) (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    {x : Q → ℚ} (hV8 : R A (List.replicate 4 a) x + x = 0) (q : Q) :
    x (A.eval q (List.replicate 4 a)) + x q = 0 := by
  have h1 : (R A (List.replicate 4 a) x + x) (A.eval q (List.replicate 4 a)) = 0 := by
    rw [hV8]; rfl
  simp only [Pi.add_apply] at h1
  -- `R A (replicate 4 a) x p = ∑ r with r · a^4 = p, x r = x (p · a^4)` since `a^8 = id`.
  have hR4 : ∀ p : Q, R A (List.replicate 4 a) x p = x (A.eval p (List.replicate 4 a)) := by
    intro p
    simp only [R, Linear.rowAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (A.eval p (List.replicate 4 a))]
    · rw [← Aut.eval_append, ← List.replicate_add]
      have h8 : 4 + 4 = 8 := rfl
      rw [h8, hord p]
      simp
    · intro r _ hne
      have hne' : A.eval r (List.replicate 4 a) ≠ p := by
        intro heq
        apply hne
        rw [← heq, ← Aut.eval_append, ← List.replicate_add]
        have h8 : 4 + 4 = 8 := rfl
        rw [h8, hord r]
      exact if_neg hne'
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR4] at h1
  rw [← Aut.eval_append, ← List.replicate_add] at h1
  have h8 : 4 + 4 = 8 := rfl
  rw [h8, hord q] at h1
  linarith

/-- If `x ∈ V₈` and `q · a^4 = q` (i.e., `q` lies in an orbit of size `1, 2,` or `4`),
then `x q = 0`. -/
lemma eq_zero_of_a4_fix_of_V8 (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    {x : Q → ℚ} (hV8 : R A (List.replicate 4 a) x + x = 0)
    {q : Q} (hfix : A.eval q (List.replicate 4 a) = q) :
    x q = 0 := by
  have h := antipodal_sum_eq_zero_of_V8 A a hbij hord hV8 q
  rw [hfix] at h
  linarith

/-- For any letter `σ` with `ρ A [σ] ∈ V₈`, the preimage sizes of antipodal states `q` and `q · a^4`
sum to `2`: `|preimage {q · a^4} [σ]| + |preimage {q} [σ]| = 2`. -/
theorem preimage_antipodal_sum_eq_two_of_V8 (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (σ : α) (hV8 : R A (List.replicate 4 a) (ρ A [σ]) + ρ A [σ] = 0) (q : Q) :
    (A.preimage {A.eval q (List.replicate 4 a)} [σ]).card + (A.preimage {q} [σ]).card = 2 := by
  have h := antipodal_sum_eq_zero_of_V8 A a hbij hord hV8 q
  have hrho : ∀ p : Q, ρ A [σ] p = ((A.preimage {p} [σ]).card : ℚ) - 1 := by
    intro p
    simp only [ρ]
  rw [hrho, hrho] at h
  have hrat : ((A.preimage {A.eval q (List.replicate 4 a)} [σ]).card : ℚ) +
      ((A.preimage {q} [σ]).card : ℚ) = (2 : ℚ) := by linarith
  exact_mod_cast hrat

/-- Under `ρ A [σ] ∈ V₈`, every state `q` has preimage size at most `2` under `σ`. -/
theorem card_preimage_le_two_of_V8 (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (σ : α) (hV8 : R A (List.replicate 4 a) (ρ A [σ]) + ρ A [σ] = 0) (q : Q) :
    (A.preimage {q} [σ]).card ≤ 2 := by
  have h := preimage_antipodal_sum_eq_two_of_V8 A a hbij hord σ hV8 q
  omega

/-- Under `ρ A [σ] ∈ V₈`, every state `q` fixed by `a^4` (orbit size `1, 2,` or `4`)
has preimage size exactly `1` under `σ`. -/
theorem card_preimage_eq_one_of_a4_fix_of_V8 (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (σ : α) (hV8 : R A (List.replicate 4 a) (ρ A [σ]) + ρ A [σ] = 0)
    {q : Q} (hfix : A.eval q (List.replicate 4 a) = q) :
    (A.preimage {q} [σ]).card = 1 := by
  have h := preimage_antipodal_sum_eq_two_of_V8 A a hbij hord σ hV8 q
  rw [hfix] at h
  omega

end AntipodalStructure

section OrderEightAssembly

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Order 8 Balanced Černý Theorem via Bounded `Bad 0`**:
For any synchronizing automaton balanced by a bijection `a` of order `8` with `4 ≤ finrank K₀'`,
if `n ≥ 17` OR there is a monotone orbit-closed `Bad` family with `|Bad 0 ∩ {X | 2 ≤ |X|}| + 2 ≤ n`,
then `rt(A) ≤ (n - 1)^2`. In particular, the NO-STAR bound `|Bad 0| ≤ 3 * 2^2 = 12` closes
all `n ≥ 14`. -/
theorem order_eight_balanced_cerny_of_bounded_bad0 [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (hbal : IsCycleBalanced A a)
    (hcase : (7 ≤ Module.finrank ℚ (K₀' A a)) ∨
             (5 ≤ Module.finrank ℚ (K₀' A a) ∧ 9 ≤ Fintype.card Q) ∨
             (4 ≤ Module.finrank ℚ (K₀' A a) ∧ 17 ≤ Fintype.card Q) ∨
             (∃ (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q)),
               (∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁) ∧
               (∀ k : Fin (e + 1), ∀ S ∈ Bad k,
                 ∀ w : List α, w.length ≤ k.1 →
                   (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0) ∧
               ((Bad 0).filter (fun X => 2 ≤ X.card)).card + 2 ≤ Fintype.card Q ∧
               (∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
                 ∃ w : List α,
                   w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) ∧
                   S.card < (A.preimage S w).card))) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  rcases hcase with h7 | h5 | h4 | ⟨e, Bad, hmono, horbit, hcard0, hext⟩
  · exact order_eight_balanced_cerny_nonminimal A hsync a hord hbal (Or.inl h7)
  · exact order_eight_balanced_cerny_nonminimal A hsync a hord hbal (Or.inr (Or.inl h5))
  · exact order_eight_balanced_cerny_nonminimal A hsync a hord hbal (Or.inr (Or.inr h4))
  · exact cerny_of_bounded_excess_orbit A hsync e Bad hmono horbit hcard0 hext

end OrderEightAssembly

end Cerny.OrderEightRankReduction
