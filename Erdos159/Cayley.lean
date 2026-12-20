import Mathlib
import Erdos159.Basic

open Finset SimpleGraph

namespace Erdos159

section Cayley

open Finset SimpleGraph

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] {S : Finset Γ}

/-- Cayley degree bound: in a C₄-free Cayley graph, `|S| * (|S| - 1) ≤ |Γ| - 1`. -/
theorem cayley_c4free_degree_sq_bound
    (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC4 : NoC4 (SimpleGraph.mulCayley (↑S : Set Γ))) :
    S.card * (S.card - 1) ≤ Fintype.card Γ - 1 := by
  classical
  have hadj : ∀ {a b : Γ}, a ≠ b → ∀ {g : Γ}, g ∈ S →
      (a * g = b ∨ a = b * g) → (SimpleGraph.mulCayley (↑S : Set Γ)).Adj a b := by
    intro a b hab g hg h
    rw [SimpleGraph.mulCayley_adj']
    exact ⟨hab, g, Finset.mem_coe.mpr hg, h⟩
  set P : Finset (Σ _ : Γ, Γ) := S.sigma (fun s => S.erase s⁻¹) with hP
  have hPcard : P.card = S.card * (S.card - 1) := by
    rw [hP, Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => S.card - 1) (fun s hs => by
      rw [Finset.card_erase_of_mem (hsym s hs)])]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hle : P.card ≤ Fintype.card Γ - 1 := by
    have hle1 : P.card ≤ (Finset.univ.erase (1 : Γ)).card := by
      apply Finset.card_le_card_of_injOn (f := fun p : Σ _ : Γ, Γ => p.1 * p.2)
      · intro p hp
        obtain ⟨a, b⟩ := p
        simp only [hP, Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and,
          Finset.mem_erase] at hp
        obtain ⟨hp1, hpne, hp2⟩ := hp
        show a * b ∈ Finset.univ.erase (1 : Γ)
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hh
        apply hpne
        have h2 := congrArg (fun z => a⁻¹ * z) hh
        simpa [mul_assoc] using h2
      · intro p hp q hq hpq
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        simp only [hP, Finset.mem_sigma, Finset.mem_coe, Finset.mem_univ, true_and,
          Finset.mem_erase] at hp hq
        obtain ⟨hp1, hpne, hp2⟩ := hp
        obtain ⟨hq1, hqne, hq2⟩ := hq
        by_contra hne_pair
        have hac : a ≠ c := by
          intro hac
          apply hne_pair
          rw [hac] at hpq
          have hbd : b = d := mul_left_cancel hpq
          subst hac
          subst hbd
          rfl
        have h14 : (1 : Γ) ≠ a * b := by
          intro hh
          apply hpne
          have h2 := congrArg (fun z => a⁻¹ * z) hh.symm
          simpa [mul_assoc] using h2
        have hadj1 : (SimpleGraph.mulCayley (↑S : Set Γ)).Adj 1 a := by
          apply hadj _ hp1 (Or.inl (one_mul a))
          exact fun hh => h1 (hh.symm ▸ hp1)
        have hadj2 : (SimpleGraph.mulCayley (↑S : Set Γ)).Adj a (a * b) := by
          apply hadj _ hp2 (Or.inl rfl)
          intro hh
          have h2 : a * 1 = a * b := by rw [mul_one]; exact hh
          have h3 : b = 1 := (mul_left_cancel h2).symm
          exact h1 (h3 ▸ hp2)
        have hadj3 : (SimpleGraph.mulCayley (↑S : Set Γ)).Adj (a * b) c := by
          apply hadj _ hq2 (Or.inr hpq)
          intro hh
          have h2 : c * d = c * 1 := by rw [mul_one]; exact hpq.symm.trans hh
          have h3 : d = 1 := mul_left_cancel h2
          exact h1 (h3 ▸ hq2)
        have hadj4 : (SimpleGraph.mulCayley (↑S : Set Γ)).Adj c 1 := by
          apply hadj _ hq1 (Or.inr (one_mul c).symm)
          exact fun hh => h1 (hh.symm ▸ hq1)
        exact hC4 1 a (a * b) c h14 hac ⟨hadj1, hadj2, hadj3, hadj4⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ] at hle1
    exact hle1
  rwa [hPcard] at hle

end Cayley

end Erdos159
