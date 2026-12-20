import Mathlib

open Finset

namespace Erdos159

/-- Abstract matching system (hydrogen pt1, Lemma B): bijections
`M i j : Fin q ≃ Fin q` for parts `i ≠ j ∈ Fin k`, mutually inverse
(`hinv`), with no fixed point in any 4‑step composition over four distinct
indices (`hfour`). -/
theorem matching_system_two_step_injective {k q : ℕ}
    (M : Fin k → Fin k → Equiv.Perm (Fin q))
    (hinv : ∀ i j (x : Fin q), M j i (M i j x) = x)
    (hfour : ∀ {i j l r : Fin k}, i ≠ j → j ≠ l → l ≠ r → r ≠ i → i ≠ l → j ≠ r →
      ∀ x : Fin q, M r i (M l r (M j l (M i j x))) ≠ x)
    {r i : Fin k} (hri : r ≠ i) (x : Fin q) :
    ∀ j₁ j₂ : Fin k, j₁ ≠ r → j₁ ≠ i → j₂ ≠ r → j₂ ≠ i →
      M j₁ i (M r j₁ x) = M j₂ i (M r j₂ x) → j₁ = j₂ := by
  intro j₁ j₂ hj₁r hj₁i hj₂r hj₂i hEq
  by_contra hne
  have step2 : M i j₂ (M j₁ i (M r j₁ x)) = M r j₂ x := by
    rw [hEq]
    exact hinv j₂ i _
  have step1 : M j₂ r (M r j₂ x) = x := hinv r j₂ x
  have comp : M j₂ r (M i j₂ (M j₁ i (M r j₁ x))) = x := by
    rw [step2]
    exact step1
  exact hfour (Ne.symm hj₁r) hj₁i (Ne.symm hj₂i) hj₂r hri hne x comp

/-- Corollary (Lemma B.1): in such a system, `k ≤ q + 2`. -/
theorem matching_system_k_le_q_add_two {k q : ℕ}
    (M : Fin k → Fin k → Equiv.Perm (Fin q))
    (hinv : ∀ i j (x : Fin q), M j i (M i j x) = x)
    (hfour : ∀ {i j l r : Fin k}, i ≠ j → j ≠ l → l ≠ r → r ≠ i → i ≠ l → j ≠ r →
      ∀ x : Fin q, M r i (M l r (M j l (M i j x))) ≠ x)
    {r i : Fin k} (hri : r ≠ i) (x : Fin q) : k ≤ q + 2 := by
  classical
  have hinj : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i),
      ∀ j₂ ∈ Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i),
      M j₁ i (M r j₁ x) = M j₂ i (M r j₂ x) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_filter] at hj₁ hj₂
    exact matching_system_two_step_injective M hinv hfour hri x j₁ j₂
      hj₁.2.1 hj₁.2.2 hj₂.2.1 hj₂.2.2 hEq
  have hcardle : (Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i)).card ≤ q := by
    have h := Finset.card_le_card_of_injOn
      (f := fun j : Fin k => M j i (M r j x)) (s := Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i))
      (t := Finset.univ) (by intro a _; exact Finset.mem_univ _)
      (by
        intro a₁ ha₁ a₂ ha₂ hEq
        exact hinj a₁ ha₁ a₂ ha₂ hEq)
    simpa using h
  have hcardfilter : (Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i)).card = k - 2 := by
    have hset : Finset.univ.filter (fun j : Fin k => j ≠ r ∧ j ≠ i) =
        Finset.univ \ ({r, i} : Finset (Fin k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair hri, Finset.card_univ, Fintype.card_fin]
  omega


end Erdos159
