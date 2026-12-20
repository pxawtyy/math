import Mathlib

open Finset

namespace Erdos159

/-- Binary-tree cancellation identity (hydrogen pt1, turn 10, Lemma I.3):
`2^r / 2^(r+1) = 1/2` in ℝ.  This is the exact algebraic core of the
`2^r * 2^{-(r+1)} = 1/2` cancellation: the exponential number of leaves
cancels the exponential decay of `ln d_r`. -/
theorem binary_tree_cancellation_identity (r : ℕ) :
    (2 : ℝ) ^ r / (2 : ℝ) ^ (r + 1) = 1 / 2 := by
  have h : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  rw [pow_succ, div_eq_iff (mul_ne_zero h two_ne_zero)]
  ring

/-- Recurrence for the binary-tree exponents `α_r = 2^{-(r+1)}`
(written with division): `α_{r+1} = α_r / 2`. -/
theorem binary_tree_alpha_recurrence (r : ℕ) :
    (1 / 2 : ℝ) / (2 : ℝ) ^ (r + 1) = ((1 / 2 : ℝ) / (2 : ℝ) ^ r) / 2 := by
  rw [pow_succ, div_mul_eq_div_div]

/-- Variance bound (hydrogen pt1, turn 10, Lemma I.2), corrected form:
the transcript's target stated `d^2 ≤ N`, but the proof (and the
counterexample of three disjoint `C₆`'s, where `Var = 8/9 > E = 2/3`)
requires `d * d = N`.  For a `d`-regular bipartite incidence
`R : A → B` with `|A| = |B| = N`, `d * d = N`, codegree `≤ 1` on the
`B`-side (pairs in `B` share at most one neighbour in `A`), and any
`T ⊆ B` of cardinality `t`, writing `c a = |N(a) ∩ T|`:
`N * ∑ a, (c a)^2 - (∑ a, c a)^2 ≤ N * t * d` over ℝ, i.e.
`Var_a(c) ≤ E_a[c]`. -/
theorem bipartite_c4_free_var_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {N d t : ℕ}
    (_hA : Fintype.card A = N) (_hB : Fintype.card B = N) (hd2 : d * d = N)
    (_hdegA : ∀ a : A, (Finset.univ.filter (fun b => R a b)).card = d)
    (hdegB : ∀ b : B, (Finset.univ.filter (fun a => R a b)).card = d)
    (hcodeg : ∀ b₁ b₂ : B, b₁ ≠ b₂ → ∀ a₁ a₂ : A,
      R a₁ b₁ → R a₁ b₂ → R a₂ b₁ → R a₂ b₂ → a₁ = a₂)
    (T : Finset B) (hT : T.card = t) :
    (N : ℝ) * (∑ a : A, (((T.filter (fun b => R a b)).card : ℝ)) ^ 2) -
      (∑ a : A, ((T.filter (fun b => R a b)).card : ℝ)) ^ 2 ≤
        (N : ℝ) * (t : ℝ) * (d : ℝ) := by
  classical
  set c : A → ℕ := fun a => (T.filter (fun b => R a b)).card with hc
  have hsum : ∑ a : A, c a = t * d := by
    have h1 : ∀ a : A, c a = ∑ b ∈ T, (if R a b then 1 else 0) := by
      intro a
      simp only [hc]
      exact Finset.card_filter _ _
    calc ∑ a : A, c a = ∑ a : A, ∑ b ∈ T, (if R a b then 1 else 0) :=
          Finset.sum_congr rfl (fun a _ => h1 a)
      _ = ∑ b ∈ T, ∑ a : A, (if R a b then 1 else 0) := Finset.sum_comm
      _ = ∑ _b ∈ T, d := by
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.card_filter, hdegB b]
      _ = t * d := by simp [Finset.sum_const, hT]
  have hpack : ∑ a : A, c a * (c a - 1) ≤ t * (t - 1) := by
    have hcardS :
        (Finset.univ.sigma (fun a => (T.filter (fun b => R a b)).offDiag)).card =
          ∑ a : A, c a * (c a - 1) := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hcardT : (T.offDiag).card = t * (t - 1) := by
      rw [Finset.offDiag_card, hT, Nat.mul_sub_left_distrib, mul_one]
    have hle : (Finset.univ.sigma (fun a => (T.filter (fun b => R a b)).offDiag)).card ≤
        (T.offDiag).card := by
      apply Finset.card_le_card_of_injOn (f := fun p : Σ _a : A, B × B => p.2)
      · intro p hp
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        rw [Finset.mem_offDiag] at hp2
        rw [Finset.mem_coe, Finset.mem_offDiag]
        exact ⟨(Finset.mem_filter.mp hp2.1).1, (Finset.mem_filter.mp hp2.2.1).1, hp2.2.2⟩
      · intro p hp q hq hpq
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
        rw [Finset.mem_offDiag] at hp2 hq2
        have hpq2 : p.2 = q.2 := hpq
        obtain ⟨a₁, b₁, b₂⟩ := p
        obtain ⟨a₂, b₁', b₂'⟩ := q
        simp only [Prod.mk.injEq] at hpq2
        obtain ⟨rfl, rfl⟩ := hpq2
        have hne : b₁ ≠ b₂ := hp2.2.2
        have ha : a₁ = a₂ := by
          apply hcodeg b₁ b₂ hne
          · exact (Finset.mem_filter.mp hp2.1).2
          · exact (Finset.mem_filter.mp hp2.2.1).2
          · exact (Finset.mem_filter.mp hq2.1).2
          · exact (Finset.mem_filter.mp hq2.2.1).2
        subst ha
        rfl
    rw [hcardS] at hle
    rwa [hcardT] at hle
  have hcastn : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hsumR : ∑ a : A, (c a : ℝ) = (t : ℝ) * (d : ℝ) := by exact_mod_cast hsum
  have hpackR : ∑ a : A, (c a : ℝ) * ((c a : ℝ) - 1) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    calc ∑ a : A, (c a : ℝ) * ((c a : ℝ) - 1)
        = ((∑ a : A, c a * (c a - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl (fun a _ => (hcastn (c a)).symm)
      _ ≤ ((t * (t - 1) : ℕ) : ℝ) := by exact_mod_cast hpack
      _ = (t : ℝ) * ((t : ℝ) - 1) := hcastn t
  have hsum2R : ∑ a : A, (c a : ℝ) ^ 2 ≤
      (t : ℝ) * (d : ℝ) + (t : ℝ) * ((t : ℝ) - 1) := by
    have heq : ∀ a : A, (c a : ℝ) ^ 2 = (c a : ℝ) + (c a : ℝ) * ((c a : ℝ) - 1) :=
      fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => heq a), Finset.sum_add_distrib, hsumR]
    exact add_le_add_right hpackR _
  have hd2R : (d : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hd2
  have hd2R2 : (d : ℝ) ^ 2 = (N : ℝ) := by rw [pow_two]; exact hd2R
  have hN2 : (N : ℝ) * (∑ a : A, (c a : ℝ) ^ 2) ≤
      (N : ℝ) * ((t : ℝ) * (d : ℝ) + (t : ℝ) * ((t : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum2R (Nat.cast_nonneg _)
  have hle2 : (N : ℝ) * (t : ℝ) * ((t : ℝ) - 1) - ((t : ℝ) * (d : ℝ)) ^ 2 ≤ 0 := by
    have e1 : ((t : ℝ) * (d : ℝ)) ^ 2 = (N : ℝ) * (t : ℝ) ^ 2 := by
      rw [mul_pow, hd2R2]; ring
    have e2 : (N : ℝ) * (t : ℝ) * ((t : ℝ) - 1) = (N : ℝ) * (t : ℝ) ^ 2 - (N : ℝ) * (t : ℝ) := by
      ring
    rw [e1, e2]
    have hprod : (0 : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  rw [hsumR]
  calc (N : ℝ) * (∑ a : A, (c a : ℝ) ^ 2) - ((t : ℝ) * (d : ℝ)) ^ 2
      ≤ (N : ℝ) * ((t : ℝ) * (d : ℝ) + (t : ℝ) * ((t : ℝ) - 1)) - ((t : ℝ) * (d : ℝ)) ^ 2 :=
        sub_le_sub_right hN2 _
    _ = (N : ℝ) * (t : ℝ) * (d : ℝ) +
          ((N : ℝ) * (t : ℝ) * ((t : ℝ) - 1) - ((t : ℝ) * (d : ℝ)) ^ 2) := by ring
    _ ≤ (N : ℝ) * (t : ℝ) * (d : ℝ) := by linarith [hle2]


end Erdos159
