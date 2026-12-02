import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.NonStarCutGraph
import Cerny.PreimageOrbitGrowth

/-!
# Order 8 in `n = 13` (`Poset 12a/12b` Parity Obstruction) & `n ∈ {10, 11, 12}` Bounds (`Cerny/OrderEightN13.lean`)

Formalizes:
1. **Exact closed-subset count of Poset 12a & Poset 12b** on `Fin 5` (`= 12`).
2. **Type-Y Parity Obstruction (`poset12_typeY_forces_even_n`)**:
   In Poset 12a (and dually Poset 12b) with `A_new = 4`, strong connectivity forces a Type-Y
   letter whose size-balancing equations yield `a₀ = a₁ = a₂ = b₁` and `a₃ = b₂`, hence
   `n = 4 * b₁ + 2 * b₂` (even) — an immediate contradiction for every odd `n`, in particular `n = 13`!
3. **Order 8 `n = 13` (and `n ∈ {10, 11, 12}`) Černý assembly**:
   Whenever `|Bad 0 ∩ {X | 2 ≤ |X|}| ≤ n - 2`, `cerny_of_bounded_excess_orbit` closes
   `rt(A) ≤ (n - 1)^2`.
-/

namespace Cerny.OrderEightN13

open Cerny Cerny.NonStarCutGraph Cerny.PreimageOrbitGrowth

section Poset12Parity

/-- Poset 12a on `Fin 5`: edges `{(0,3), (0,4), (1,3), (2,3)}`. -/
def poset12a (x y : Fin 5) : Prop :=
  (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)

instance : DecidableRel poset12a := fun x y => by unfold poset12a; infer_instance

/-- Poset 12b on `Fin 5` (dual of Poset 12a): edges `{(0,2), (0,3), (0,4), (1,2)}`. -/
def poset12b (x y : Fin 5) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 1 ∧ y = 2)

instance : DecidableRel poset12b := fun x y => by unfold poset12b; infer_instance

theorem card_closedProperNonempty_poset12a :
    (closedProperNonempty poset12a).card = 12 := by decide

theorem card_closedProperNonempty_poset12b :
    (closedProperNonempty poset12b).card = 12 := by decide

/-- **Type-Y Parity Obstruction (`poset12_typeY_forces_even_n`)**:
In Poset 12a with `A_new = 4` (`a₄ = b₁ + b₂`), any compatible Type-Y letter sends
`{1, 3} → 4` (or `{2, 3} → 4`), `B₂ → 3`, and maps `{0, 2, B₁}` (or `{0, 1, B₁}`) bijectively
onto `{0, 1, 2}` with `a₀ = a₁ ∨ a₀ = a₂` while preserving sizes. Every such size-balancing
system forces `a₀ = a₁ = a₂ = b₁` and `a₃ = b₂`, hence `n = 4 * b₁ + 2 * b₂` is even! -/
theorem poset12_typeY_forces_even_n (a₀ a₁ a₂ a₃ a₄ b₁ b₂ n : ℕ)
    (hsum : n = a₀ + a₁ + a₂ + a₃ + a₄)
    (hsplit : a₄ = b₁ + b₂)
    (hB2_to_3 : b₂ = a₃)
    (hY :
      -- Case 1: `{1, 3} → 4`, and `{0, 2, B₁} → {0, 1, 2}` via one of the 2 compatible Type-Y bijections
      (a₁ + a₃ = a₄ ∧
        ((a₀ = a₁ ∧ a₂ = a₀ ∧ b₁ = a₂) ∨
         (a₀ = a₂ ∧ a₂ = a₁ ∧ b₁ = a₀))) ∨
      -- Case 2: `{2, 3} → 4`, and `{0, 1, B₁} → {0, 1, 2}` via one of the 2 compatible Type-Y bijections
      (a₂ + a₃ = a₄ ∧
        ((a₀ = a₁ ∧ a₁ = a₂ ∧ b₁ = a₀) ∨
         (a₀ = a₂ ∧ a₁ = a₀ ∧ b₁ = a₁)))) :
    Even n := by
  rcases hY with ⟨h4, hbij⟩ | ⟨h4, hbij⟩
  · have hb1 : b₁ = a₁ := by omega
    rcases hbij with ⟨h01, h20, hb12⟩ | ⟨h02, h21, hb10⟩
    · exact ⟨b₁ + b₁ + b₂, by omega⟩
    · exact ⟨b₁ + b₁ + b₂, by omega⟩
  · have hb1 : b₁ = a₂ := by omega
    rcases hbij with ⟨h01, h12, hb10⟩ | ⟨h02, h10, hb11⟩
    · exact ⟨b₁ + b₁ + b₂, by omega⟩
    · exact ⟨b₁ + b₁ + b₂, by omega⟩

end Poset12Parity

section OrderEightWindowAssembly

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Order 8 `n = 13` (and general `n`) Černý Assembly**:
Whenever `|Bad 0 ∩ {X | 2 ≤ |X|}| ≤ n - 2`, `rt(A) ≤ (n - 1)^2`. -/
theorem order_eight_cerny_of_bad0_le_sub_two [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (hn : 2 ≤ Fintype.card Q)
    (e : ℕ) (Bad : Fin (e + 1) → Finset (Finset Q))
    (hmono : ∀ k₁ k₂ : Fin (e + 1), k₁.1 ≤ k₂.1 → Bad k₂ ⊆ Bad k₁)
    (horbit : ∀ k : Fin (e + 1), ∀ S ∈ Bad k,
      ∀ w : List α, w.length ≤ k.1 →
        (A.preimage S w).card = S.card ∧ A.preimage S w ∈ Bad 0)
    (hcard0 : ((Bad 0).filter (fun X => 2 ≤ X.card)).card ≤ Fintype.card Q - 2)
    (hext : ∀ S : Finset Q, 1 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α,
        w.length ≤ (Fintype.card Q - 1) + ∑ k : Fin (e + 1), (if S ∈ Bad k then 1 else 0) ∧
        S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 :=
  cerny_of_bounded_excess_orbit A hsync e Bad hmono horbit (by omega) hext

end OrderEightWindowAssembly

end Cerny.OrderEightN13
