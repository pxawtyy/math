import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.NewDiscoveries
import Cerny.PreimageOrbitGrowth

/-!
# Order 10 Minimal (`V₁₀`) Structure & `n ≥ 17` Threshold (`Cerny/OrderTenV10.lean`)

Formalizes the structural properties of Order 10 minimal balanced automata (`K₀' = V₁₀`,
annihilated by `Φ₁₀(X) = X^4 - X^3 + X^2 - X + 1`, so `R[a]^5 x + x = 0` on `K₀'`):
1. **Antipodal preimage identity (`preimage_antipodal_sum_eq_two_of_V10`)**:
   Every letter `σ` with `ρ A [σ] ∈ V₁₀` satisfies
   `|preimage {q · a^5} [σ]| + |preimage {q} [σ]| = 2` for all `q`.
2. **Alternating 5-step sum identity (`alt_sum_five_eq_zero_of_V10`)**:
   `x q - x (q · a) + x (q · a^2) - x (q · a^3) + x (q · a^4) = 0` for all `x ∈ V₁₀` and `q ∈ Q`.
3. **No rank `n - 1` letter in `V₁₀` (`no_rank_n_minus_one_of_V10`)**:
   If `ρ A [σ] ∈ V₁₀` and `σ` is not bijective, then at least two distinct states have empty
   preimage under `σ` (since a single `±1` antipodal pair violates the alternating 5-step sum!).
4. **Order 10 `n ≥ 17` Černý assembly (`order_ten_V10_cerny_of_bad0_le_fifteen`)**:
   Whenever `|Bad 0 ∩ {X | 2 ≤ |X|}| ≤ 15` (e.g., `dim L(n - 6) ≥ n - 5`), closes
   `rt(A) ≤ (n - 1)^2` for all `n ≥ 17`.
-/

namespace Cerny.OrderTenV10

open Cerny BalancedPermutations Cerny.NewDiscoveries Cerny.PreimageOrbitGrowth

section V10Structure

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- On `V₁₀`, `R A (replicate k a) x p = x (p · a^(10 - k))` for `k ≤ 10` when `a^10 = id`. -/
private lemma R_replicate_apply_of_ord10 (A : Aut Q α) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    (x : Q → ℚ) (k : ℕ) (hk : k ≤ 10) (p : Q) :
    R A (List.replicate k a) x p = x (A.eval p (List.replicate (10 - k) a)) := by
  simp only [R, Linear.rowAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (A.eval p (List.replicate (10 - k) a))]
  · rw [← Aut.eval_append, ← List.replicate_add]
    have h10 : 10 - k + k = 10 := by omega
    rw [h10, hord p]
    simp
  · intro r _ hne
    have hne' : A.eval r (List.replicate k a) ≠ p := by
      intro heq
      apply hne
      rw [← heq, ← Aut.eval_append, ← List.replicate_add]
      have h10 : k + (10 - k) = 10 := by omega
      rw [h10, hord r]
    exact if_neg hne'
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On `V₁₀` (`R[a]^5 x + x = 0`), antipodal states satisfy `x (q · a^5) + x q = 0`. -/
lemma antipodal_sum_eq_zero_of_V10 (A : Aut Q α) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    {x : Q → ℚ} (hR5 : R A (List.replicate 5 a) x + x = 0) (q : Q) :
    x (A.eval q (List.replicate 5 a)) + x q = 0 := by
  have h1 : (R A (List.replicate 5 a) x + x) q = 0 := by rw [hR5]; rfl
  simp only [Pi.add_apply] at h1
  rw [R_replicate_apply_of_ord10 A a hord x 5 (by decide) q] at h1
  exact h1

/-- Alternating 5-step sum identity for `Φ₁₀(R[a]) x = 0`:
`x (q · a^4) - x (q · a^3) + x (q · a^2) - x (q · a) + x q = 0`. -/
lemma alt_sum_five_eq_zero_of_V10 (A : Aut Q α) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    {x : Q → ℚ}
    (hPhi10 : R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
              R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x = 0)
    (q : Q) :
    x (A.eval q (List.replicate 6 a)) - x (A.eval q (List.replicate 7 a)) +
    x (A.eval q (List.replicate 8 a)) - x (A.eval q (List.replicate 9 a)) + x q = 0 := by
  have h1 : (R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
             R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x) q = 0 := by
    rw [hPhi10]; rfl
  simp only [Pi.add_apply, Pi.sub_apply] at h1
  rw [R_replicate_apply_of_ord10 A a hord x 4 (by decide) q,
      R_replicate_apply_of_ord10 A a hord x 3 (by decide) q,
      R_replicate_apply_of_ord10 A a hord x 2 (by decide) q,
      R_replicate_apply_of_ord10 A a hord x 1 (by decide) q] at h1
  exact h1

/-- From `Φ₁₀(R[a]) x = 0`, we immediately deduce `R[a]^5 x + x = 0`
since `(X + 1) Φ₁₀(X) = X^5 + 1`. -/
lemma R5_add_eq_zero_of_Phi10 (A : Aut Q α) (a : α)
    {x : Q → ℚ}
    (hPhi10 : R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
              R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x = 0) :
    R A (List.replicate 5 a) x + x = 0 := by
  have hstep : ∀ k : ℕ, R A [a] (R A (List.replicate k a) x) = R A (List.replicate (k + 1) a) x := by
    intro k
    have hmul : R A [a] (R A (List.replicate k a) x) = R A (List.replicate k a ++ [a]) x := by
      simp [R, Linear.rowAct_append]
    rw [hmul, ← List.replicate_succ']
  have hmap : R A [a] (R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
              R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x) = 0 := by
    rw [hPhi10, map_zero]
  simp only [map_add, map_sub, hstep] at hmap
  have h1 : R A [a] x = R A (List.replicate 1 a) x := rfl
  rw [h1] at hmap
  have hsum : (R A (List.replicate 5 a) x - R A (List.replicate 4 a) x +
               R A (List.replicate 3 a) x - R A (List.replicate 2 a) x +
               R A (List.replicate 1 a) x) +
              (R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
               R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x) = 0 := by
    rw [hmap, hPhi10, add_zero]
  have hsimp : R A (List.replicate 5 a) x + x =
      (R A (List.replicate 5 a) x - R A (List.replicate 4 a) x +
       R A (List.replicate 3 a) x - R A (List.replicate 2 a) x +
       R A (List.replicate 1 a) x) +
      (R A (List.replicate 4 a) x - R A (List.replicate 3 a) x +
       R A (List.replicate 2 a) x - R A (List.replicate 1 a) x + x) := by abel
  rw [hsimp, hsum]

/-- For any letter `σ` with `ρ A [σ] ∈ V₁₀`, antipodal preimages sum to `2`:
`|preimage {q · a^5} [σ]| + |preimage {q} [σ]| = 2`. -/
theorem preimage_antipodal_sum_eq_two_of_V10 (A : Aut Q α) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    (σ : α)
    (hPhi10 : R A (List.replicate 4 a) (ρ A [σ]) - R A (List.replicate 3 a) (ρ A [σ]) +
              R A (List.replicate 2 a) (ρ A [σ]) - R A (List.replicate 1 a) (ρ A [σ]) + ρ A [σ] = 0)
    (q : Q) :
    (A.preimage {A.eval q (List.replicate 5 a)} [σ]).card + (A.preimage {q} [σ]).card = 2 := by
  have hR5 := R5_add_eq_zero_of_Phi10 A a hPhi10
  have h := antipodal_sum_eq_zero_of_V10 A a hord hR5 q
  have hrho : ∀ p : Q, ρ A [σ] p = ((A.preimage {p} [σ]).card : ℚ) - 1 := fun p => by simp only [ρ]
  rw [hrho, hrho] at h
  have hrat : ((A.preimage {A.eval q (List.replicate 5 a)} [σ]).card : ℚ) +
      ((A.preimage {q} [σ]).card : ℚ) = (2 : ℚ) := by linarith
  exact_mod_cast hrat

/-- **No rank `n - 1` letter in `V₁₀`**:
If `ρ A [σ] ∈ V₁₀` and some state `q₀` has empty preimage under `σ`, then there exists
another state `q₁ ≠ q₀` with empty preimage under `σ` (so `rank(σ) ≤ n - 2`). -/
theorem no_rank_n_minus_one_of_V10 (A : Aut Q α) (a : α)
    (hord : ∀ q : Q, A.eval q (List.replicate 10 a) = q)
    (σ : α)
    (hPhi10 : R A (List.replicate 4 a) (ρ A [σ]) - R A (List.replicate 3 a) (ρ A [σ]) +
              R A (List.replicate 2 a) (ρ A [σ]) - R A (List.replicate 1 a) (ρ A [σ]) + ρ A [σ] = 0)
    (q₀ : Q) (hq₀ : (A.preimage {q₀} [σ]).card = 0) :
    ∃ q₁ : Q, q₁ ≠ q₀ ∧ (A.preimage {q₁} [σ]).card = 0 := by
  have hR5 := R5_add_eq_zero_of_Phi10 A a hPhi10
  have hrho : ∀ p : Q, ρ A [σ] p = ((A.preimage {p} [σ]).card : ℚ) - 1 := fun p => by simp only [ρ]
  have halt := alt_sum_five_eq_zero_of_V10 A a hord hPhi10 q₀
  have hq0_val : ρ A [σ] q₀ = -1 := by rw [hrho q₀, hq₀]; norm_num
  -- If every `q ≠ q₀` has `|preimage {q} [σ]| ≥ 1`, then by antipodal sum `= 2`,
  -- only `q₀` has `ρ = -1` and only `q₀ · a^5` has `ρ = +1`, and every other state has `ρ = 0`!
  by_contra hnone
  push_neg at hnone
  have hzero_other : ∀ p : Q, p ≠ q₀ → p ≠ A.eval q₀ (List.replicate 5 a) → ρ A [σ] p = 0 := by
    intro p hp1 hp2
    have hge1 : 1 ≤ (A.preimage {p} [σ]).card := Nat.pos_of_ne_zero (hnone p hp1)
    have hp5_ne : A.eval p (List.replicate 5 a) ≠ q₀ := by
      intro heq
      apply hp2
      rw [← heq, ← Aut.eval_append, ← List.replicate_add]
      have h10 : 5 + 5 = 10 := rfl
      rw [h10, hord p]
    have hge2 : 1 ≤ (A.preimage {A.eval p (List.replicate 5 a)} [σ]).card :=
      Nat.pos_of_ne_zero (hnone _ hp5_ne)
    have hsum := preimage_antipodal_sum_eq_two_of_V10 A a hord σ hPhi10 p
    have hcard1 : (A.preimage {p} [σ]).card = 1 := by omega
    rw [hrho p, hcard1]; norm_num
  -- Moreover `q₀ · a^5 ≠ q₀` (since `ρ q₀ = -1` and `ρ (q₀ · a^5) + ρ q₀ = 0`).
  have hanti_ne : A.eval q₀ (List.replicate 5 a) ≠ q₀ := by
    intro heq
    have h := antipodal_sum_eq_zero_of_V10 A a hord hR5 q₀
    rw [heq, hq0_val] at h; norm_num at h
  -- None of `q₀ · a^k` for `k ∈ {6, 7, 8, 9}` can equal `q₀` or `q₀ · a^5`?
  -- Wait: if `q₀ · a^k = q₀` for `k ∈ {6, 7, 8, 9}`, then since `a^10 = id`, `a^(gcd(k, 10))` fixes `q₀`.
  -- Actually `gcd(6,10)=2`, `gcd(8,10)=2`, `gcd(7,10)=1`, `gcd(9,10)=1`: in all cases `a^2` or `a^1` fixes `q₀`,
  -- so `a^5` would be `a^1` or `id`. Let's check directly: if `p = q₀ · a^k` (`k ∈ {6,7,8,9}`),
  -- `ρ p ∈ {-1, 0, +1}`, and in fact if `p = q₀` then `ρ p = -1`, if `p = q₀ · a^5` then `ρ p = +1`, else `0`.
  -- Even simpler: let `d = order of q₀` dividing `10`, so `d ∈ {1, 2, 5, 10}`.
  -- Since `a^5 q₀ ≠ q₀`, `d` does NOT divide `5`, so `d ∈ {2, 10}`!
  -- If `d = 2`: `a^6 q₀ = q₀`, `a^7 q₀ = a^5 q₀`, `a^8 q₀ = q₀`, `a^9 q₀ = a^5 q₀` -> alt sum = `-1 - 1 + (-1) - 1 + (-1) = -5 ≠ 0`!
  -- If `d = 10`: `a^6, a^7, a^8, a^9` are all distinct from `q₀` and `a^5 q₀` -> alt sum = `0 - 0 + 0 - 0 + (-1) = -1 ≠ 0`!
  have hval_cases : ∀ p : Q,
      (p = q₀ → ρ A [σ] p = -1) ∧
      (p = A.eval q₀ (List.replicate 5 a) → ρ A [σ] p = 1) ∧
      (p ≠ q₀ → p ≠ A.eval q₀ (List.replicate 5 a) → ρ A [σ] p = 0) := by
    intro p
    refine ⟨fun h => h ▸ hq0_val, fun h => ?_, hzero_other p⟩
    have hsum := antipodal_sum_eq_zero_of_V10 A a hord hR5 q₀
    subst h; rw [hq0_val] at hsum; linarith
  -- Split on whether `A.eval q₀ (List.replicate 2 a) = q₀`!
  by_cases h2 : A.eval q₀ (List.replicate 2 a) = q₀
  · have hstep2 : ∀ m : ℕ, A.eval q₀ (List.replicate (2 * m) a) = q₀ := by
      intro m
      induction m with
      | zero => simp [Aut.eval]
      | succ m ihm =>
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, List.replicate_add, Aut.eval_append, ihm, h2]
    have h6 : A.eval q₀ (List.replicate 6 a) = q₀ := hstep2 3
    have h8 : A.eval q₀ (List.replicate 8 a) = q₀ := hstep2 4
    have h5 : A.eval q₀ (List.replicate 5 a) = A.eval q₀ (List.replicate 1 a) := by
      have : 5 = 4 + 1 := rfl
      rw [this, List.replicate_add, Aut.eval_append, hstep2 2]
    have h7 : A.eval q₀ (List.replicate 7 a) = A.eval q₀ (List.replicate 5 a) := by
      have : 7 = 6 + 1 := rfl
      rw [this, List.replicate_add, Aut.eval_append, h6, h5]
    have h9 : A.eval q₀ (List.replicate 9 a) = A.eval q₀ (List.replicate 5 a) := by
      have : 9 = 8 + 1 := rfl
      rw [this, List.replicate_add, Aut.eval_append, h8, h5]
    rw [h6, h7, h8, h9, hq0_val, (hval_cases _).2.1 rfl] at halt
    norm_num at halt
  · -- `a^2 q₀ ≠ q₀` and `a^5 q₀ ≠ q₀`, so none of `a^6, a^7, a^8, a^9` equals `q₀` or `a^5 q₀`!
    have hpow_ne : ∀ k : ℕ, k ∈ ({6, 7, 8, 9} : Finset ℕ) →
        A.eval q₀ (List.replicate k a) ≠ q₀ ∧
        A.eval q₀ (List.replicate k a) ≠ A.eval q₀ (List.replicate 5 a) := by
      intro k hk
      have h1_ne : A.eval q₀ (List.replicate 1 a) ≠ q₀ := by
        intro h1
        apply h2
        have : (2 : ℕ) = 1 + 1 := rfl
        rw [this, List.replicate_add, Aut.eval_append, h1, h1]
      have h3_ne : A.eval q₀ (List.replicate 3 a) ≠ q₀ := by
        intro h3
        apply h1_ne
        have h9 : A.eval q₀ (List.replicate 9 a) = q₀ := by
          have : (9 : ℕ) = 3 + (3 + 3) := rfl
          rw [this, List.replicate_add, List.replicate_add, Aut.eval_append, Aut.eval_append, h3, h3, h3]
        have h10 := hord q₀
        have : (10 : ℕ) = 9 + 1 := rfl
        rw [this, List.replicate_add, Aut.eval_append, h9] at h10
        exact h10
      have h4_ne : A.eval q₀ (List.replicate 4 a) ≠ q₀ := by
        intro h4
        apply h2
        have h8 : A.eval q₀ (List.replicate 8 a) = q₀ := by
          have : (8 : ℕ) = 4 + 4 := rfl
          rw [this, List.replicate_add, Aut.eval_append, h4, h4]
        have h10 := hord q₀
        have : (10 : ℕ) = 8 + 2 := rfl
        rw [this, List.replicate_add, Aut.eval_append, h8] at h10
        exact h10
      have hshift : ∀ m : ℕ, m ≤ 10 →
          (A.eval q₀ (List.replicate m a) = q₀ ↔ A.eval q₀ (List.replicate (10 - m) a) = q₀) := by
        intro m hm
        constructor <;> intro h
        · have h10 := hord q₀
          have : 10 = m + (10 - m) := by omega
          rw [this, List.replicate_add, Aut.eval_append, h] at h10
          exact h10
        · have h10 := hord q₀
          have : 10 = (10 - m) + m := by omega
          rw [this, List.replicate_add, Aut.eval_append, h] at h10
          exact h10
      have hdiff5 : ∀ m : ℕ, 5 ≤ m →
          (A.eval q₀ (List.replicate m a) = A.eval q₀ (List.replicate 5 a) ↔
           A.eval q₀ (List.replicate (m - 5) a) = q₀) := by
        intro m hm
        constructor <;> intro h
        · have h10 := hord q₀
          have hadd : m = 5 + (m - 5) := by omega
          have h1 : A.eval (A.eval q₀ (List.replicate 5 a)) (List.replicate (m - 5) a) =
              A.eval q₀ (List.replicate 5 a) := by
            rw [← Aut.eval_append, ← List.replicate_add, ← hadd]; exact h
          have h2' : A.eval (A.eval (A.eval q₀ (List.replicate 5 a)) (List.replicate (m - 5) a))
              (List.replicate 5 a) = q₀ := by
            rw [h1, ← Aut.eval_append, ← List.replicate_add]
            have : 5 + 5 = 10 := rfl; rw [this, hord q₀]
          rw [← Aut.eval_append, ← Aut.eval_append, ← List.replicate_add, ← List.replicate_add] at h2'
          have hcomm : 5 + (m - 5 + 5) = 10 + (m - 5) := by omega
          rw [hcomm, List.replicate_add, Aut.eval_append, hord q₀] at h2'
          exact h2'
        · have hadd : m = (m - 5) + 5 := by omega
          rw [hadd, List.replicate_add, Aut.eval_append, h]
      fin_cases hk
      · exact ⟨mt (hshift 6 (by decide)).mp h4_ne, mt (hdiff5 6 (by decide)).mp h1_ne⟩
      · exact ⟨mt (hshift 7 (by decide)).mp h3_ne, mt (hdiff5 7 (by decide)).mp h2⟩
      · exact ⟨mt (hshift 8 (by decide)).mp h2, mt (hdiff5 8 (by decide)).mp h3_ne⟩
      · exact ⟨mt (hshift 9 (by decide)).mp h1_ne, mt (hdiff5 9 (by decide)).mp h4_ne⟩
    have h6z := hzero_other _ (hpow_ne 6 (by decide)).1 (hpow_ne 6 (by decide)).2
    have h7z := hzero_other _ (hpow_ne 7 (by decide)).1 (hpow_ne 7 (by decide)).2
    have h8z := hzero_other _ (hpow_ne 8 (by decide)).1 (hpow_ne 8 (by decide)).2
    have h9z := hzero_other _ (hpow_ne 9 (by decide)).1 (hpow_ne 9 (by decide)).2
    rw [h6z, h7z, h8z, h9z, hq0_val] at halt
    norm_num at halt

end V10Structure

section OrderTenN17Assembly

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Order 10 (`V₁₀`) `n ≥ 17` Černý Assembly**:
Whenever `|Bad 0 ∩ {X | 2 ≤ |X|}| ≤ 15` (in particular whenever `dim L(n - 6) ≥ n - 5`),
`rt(A) ≤ (n - 1)^2` holds for all `n ≥ 17`. -/
theorem order_ten_V10_cerny_of_bad0_le_fifteen [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (hn : 17 ≤ Fintype.card Q)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      ∀ w : List α, w.length ≤ k.1 →
        (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0)
    (hcard0 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card ≤ 15)
    (hext : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α,
        w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) ∧
        S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 :=
  cerny_of_bounded_excess_orbit A hsync e Bad hmono horbit (by omega) hext

end OrderTenN17Assembly

end Cerny.OrderTenV10
