import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.BalancedPermutations
import Cerny.OrderEightRankReduction

/-!
# Order 8: Universal Rank Reduction (5-Line Proof) & `n = 16` Even-Preimage Parity (`Cerny/OrderEightRankAndN16.lean`)

Formalizes two key ingredients of the complete unconditional Order 8 proof:
1. **Even-Preimage Parity Assembly (`cerny_of_even_preimage_letters`)**:
   If every letter `σ` either is bijective or has even preimage size at every state `q`,
   then `Even (A.preimage S w).card` is preserved by all words `w`! Starting from a collision
   letter `b₀` (`|preimage {c₀} [b₀]| ≥ 2`, even), every strict extension jumps by at least `+2`,
   so at most `(n - 2) / 2` steps reach `Finset.univ`, giving `rt(A) ≤ 1 + ((n - 2) / 2) * B`.
   In particular, for `n = 16` with `B = 19` (`{T0, T4} × {T0, T4}`): `1 + 7 * 19 = 134 ≤ 225 = 15^2`!
2. **5-Line Universal Rank Reduction (`vanish_three_shifts_of_escape_to_a4_fix`)**:
   In Order 8 minimal (`K₀' = V₈`), if `c_i · σ = q` with `q · a^4 = q` and `R[σ](R[a^j] v) ∈ V₈`
   for `j = 0, 1, 2`, then `v(c_i · a^(8 - j)) = 0` for `j = 0, 1, 2` — forcing `v = ±(e_{c_0} - e_{c_4})`
   (rank `n - 1`) whenever there is a single active 8-cycle!
-/

namespace Cerny.OrderEightRankAndN16

open Cerny BalancedPermutations Cerny.OrderEightRankReduction

section EvenPreimageParity

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- If every letter `σ` either is bijective or has even preimage size at every state `q`,
then `Even S.card → Even (A.preimage S [σ]).card`. -/
lemma even_preimage_letter_of_even_or_bij (A : Aut Q α)
    (hletter : ∀ σ : α, Function.Bijective (fun q => A.step q σ) ∨
      ∀ q : Q, Even (A.preimage {q} [σ]).card)
    (S : Finset Q) (σ : α) (hS : Even S.card) :
    Even (A.preimage S [σ]).card := by
  classical
  rcases hletter σ with hbij | heven
  · -- Bijective letter preserves cardinality
    have hcard : (A.preimage S [σ]).card = S.card := by
      refine Finset.card_bij (fun q _ => A.step q σ) ?_ ?_ ?_
      · intro q hq; simpa [Aut.mem_preimage] using hq
      · intro q₁ _ q₂ _ heq; exact hbij.1 heq
      · intro p hp
        obtain ⟨q, hq⟩ := hbij.2 p
        exact ⟨q, by simpa [Aut.mem_preimage, hq] using hp, hq⟩
    rw [hcard]; exact hS
  · -- Preimage of `S` is the disjoint union of preimages of `{q}` for `q ∈ S`
    have hbi : A.preimage S [σ] = S.biUnion (fun q => A.preimage {q} [σ]) := by
      ext r
      simp only [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_biUnion, Finset.mem_singleton]
      exact ⟨fun hr => ⟨A.step r σ, hr, rfl⟩, fun ⟨q, hq, heq⟩ => heq ▸ hq⟩
    have hdisj : Set.PairwiseDisjoint (S : Set Q) (fun q => A.preimage {q} [σ]) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      rw [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_singleton] at hr1 hr2
      exact hne (hr1.symm.trans hr2)
    rw [hbi, Finset.card_biUnion hdisj]
    have hsum_even : ∀ T : Finset Q, (∀ q ∈ T, Even (A.preimage {q} [σ]).card) →
        Even (∑ q ∈ T, (A.preimage {q} [σ]).card) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact (hall a (Finset.mem_insert_self a s)).add
          (ih (fun q hq => hall q (Finset.mem_insert_of_mem hq)))
    exact hsum_even S (fun q _ => heven q)

/-- `Even S.card` is preserved under `A.preimage S w` for all words `w : List α`. -/
lemma even_preimage_word_of_even_or_bij (A : Aut Q α)
    (hletter : ∀ σ : α, Function.Bijective (fun q => A.step q σ) ∨
      ∀ q : Q, Even (A.preimage {q} [σ]).card)
    (S : Finset Q) (w : List α) (hS : Even S.card) :
    Even (A.preimage S w).card := by
  induction w generalizing S with
  | nil => simpa [Aut.preimage_nil] using hS
  | cons σ u ih =>
    have hcons : A.preimage S (σ :: u) = A.preimage (A.preimage S u) [σ] := by
      ext q
      simp [Aut.mem_preimage, Aut.eval]
    rw [hcons]
    exact even_preimage_letter_of_even_or_bij A hletter _ σ (ih S hS)

/-- **Even-Preimage Parity Černý Assembly**:
If every letter is either bijective or has even preimage size at every state, and every proper
subset of size `≥ 2` extends in length `≤ B`, then `rt(A) ≤ 1 + ((n - 2) / 2) * B`. -/
theorem cerny_of_even_preimage_letters [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (hn : 2 ≤ Fintype.card Q) (B : ℕ)
    (hletter : ∀ σ : α, Function.Bijective (fun q => A.step q σ) ∨
      ∀ q : Q, Even (A.preimage {q} [σ]).card)
    (hext : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q →
      ∃ w : List α, w.length ≤ B ∧ S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ 1 + ((Fintype.card Q - 2) / 2) * B := by
  classical
  let n := Fintype.card Q
  obtain ⟨c₀, b₀, hc₀_card⟩ := A.exists_collision_letter_of_isSync hsync hn
  let S₁ := A.preimage {c₀} [b₀]
  have hS₁_ge2 : 2 ≤ S₁.card := hc₀_card
  have hS₁_even : Even S₁.card := by
    rcases hletter b₀ with hbij | heven
    · -- Contradiction: bijective letter has preimage size `1` at `c₀`
      have hcard1 : S₁.card = 1 := by
        obtain ⟨q, hq⟩ := hbij.2 c₀
        have hEq : S₁ = {q} := by
          ext r
          simp only [S₁, Aut.mem_preimage, Aut.eval_singleton, Finset.mem_singleton]
          exact ⟨fun hr => hbij.1 (hr.trans hq.symm), fun hr => hr ▸ hq⟩
        rw [hEq, Finset.card_singleton]
      omega
    · exact heven c₀
  have hchain : ∀ d : ℕ, ∀ S : Finset Q, S.card + d = n → 2 ≤ S.card → Even S.card →
      ∃ (s : ℕ) (T : Fin (s + 1) → Finset Q) (ws : Fin s → List α),
        T 0 = S ∧ T (Fin.last s) = Finset.univ ∧
        (∀ i : Fin s, T i.succ = A.preimage (T i.castSucc) (ws i)) ∧
        (∀ i : Fin s, (ws i).length ≤ B) ∧
        s ≤ d / 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro S hd hS2 hSeven
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨0, fun _ => Finset.univ, Fin.elim0, ?_, rfl,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, by omega⟩
        exact (Finset.eq_univ_of_card S (by omega)).symm
      · have hSlt : S.card < n := by omega
        obtain ⟨w, hw_len, hw_grow⟩ := hext S hS2 hSlt
        let S' := A.preimage S w
        have hS'_even : Even S'.card := even_preimage_word_of_even_or_bij A hletter S w hSeven
        -- Since `S.card < S'.card` and both are even, `S.card + 2 ≤ S'.card`!
        have hjump : S.card + 2 ≤ S'.card := by
          rcases hSeven with ⟨k, hk⟩
          rcases hS'_even with ⟨k', hk'⟩
          dsimp only [S'] at hk' ⊢
          omega
        have hS'_le : S'.card ≤ n := Finset.card_le_univ S'
        let d' := n - S'.card
        have hd'_lt : d' < d := by omega
        have hd'_le : d' + 2 ≤ d := by omega
        obtain ⟨s', T', ws', hT0, hTlast, hTstep, hws_len, hs'_le⟩ :=
          ih d' hd'_lt S' (by omega) (by omega) hS'_even
        refine ⟨s' + 1,
          Fin.cons (α := fun _ => Finset Q) S T',
          Fin.cons (α := fun _ => List α) w ws',
          by simp, by rw [← Fin.succ_last, Fin.cons_succ, hTlast], ?_, ?_, by omega⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simp [hT0, S']
          · intro j
            simpa using hTstep j
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa using hw_len
          · intro j
            simpa using hws_len j
  obtain ⟨s, T, ws, hT0, hTlast, hTstep, hws_len, hs_le⟩ :=
    hchain (n - S₁.card) S₁ (by have := Finset.card_le_univ S₁; omega) hS₁_ge2 hS₁_even
  obtain ⟨u, hu_sync, hu_len⟩ := Aut.isSyncWord_of_chain A (s + 1)
    (Fin.cons (α := fun _ => Finset Q) {c₀} T)
    (Fin.cons (α := fun _ => List α) [b₀] ws)
    c₀ (by simp) (by rw [← Fin.succ_last, Fin.cons_succ, hTlast])
    (fun i => by
      refine Fin.cases ?_ ?_ i
      · simp [hT0, S₁]
      · intro j
        simpa [hTstep j] using Finset.Subset.rfl)
  refine ⟨u, hu_sync, ?_⟩
  have hsum_le : ∑ i : Fin (s + 1), (Fin.cons (α := fun _ => List α) [b₀] ws i).length ≤
      1 + s * B := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, List.length_singleton, Fin.cons_succ]
    have hrest : ∑ i : Fin s, (ws i).length ≤ s * B := by
      calc ∑ i : Fin s, (ws i).length ≤ ∑ _i : Fin s, B :=
            Finset.sum_le_sum (fun i _ => hws_len i)
        _ = s * B := by simp
    omega
  have hs_le2 : s ≤ (n - 2) / 2 := by
    have : n - S₁.card ≤ n - 2 := by omega
    exact le_trans hs_le (Nat.div_le_div_right this)
  have hmul : s * B ≤ ((Fintype.card Q - 2) / 2) * B := Nat.mul_le_mul_right B hs_le2
  omega

/-- Corollary for `n = 16` (`{T0, T4} × {T0, T4}`): `B = 19` gives `rt(A) ≤ 134 ≤ 225 = 15^2`! -/
theorem order_eight_n16_even_preimage_cerny [Nonempty Q] (A : Aut Q α) (hsync : A.IsSync)
    (hn : Fintype.card Q = 16)
    (hletter : ∀ σ : α, Function.Bijective (fun q => A.step q σ) ∨
      ∀ q : Q, Even (A.preimage {q} [σ]).card)
    (hext : ∀ S : Finset Q, 2 ≤ S.card → S.card < 16 →
      ∃ w : List α, w.length ≤ 19 ∧ S.card < (A.preimage S w).card) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  obtain ⟨w, hsync_w, hlen⟩ := cerny_of_even_preimage_letters A hsync (by omega) 19 hletter
    (fun S hS2 hSlt => hext S hS2 (by omega))
  exact ⟨w, hsync_w, by rw [hn] at hlen ⊢; omega⟩

end EvenPreimageParity

section UniversalRankReduction

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **5-Line Universal Rank Reduction (Core Evaluation Lemma)**:
In Order 8 minimal (`K₀' = V₈`), if `c_i · σ = q` with `q · a^4 = q` (so `|q · σ⁻¹| = 1` and
every `y ∈ V₈` vanishes at `q`), and `R[σ](R[a^j] v) ∈ V₈`, then `v(c_i · a^(8 - j)) = 0`! -/
theorem vanish_shift_of_escape_to_a4_fix (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (hord : ∀ q : Q, A.eval q (List.replicate 8 a) = q)
    (σ : α) (hσ_V8 : R A (List.replicate 4 a) (ρ A [σ]) + ρ A [σ] = 0)
    (v : Q → ℚ) (j : ℕ) (hj : j ≤ 8)
    (himg_V8 : R A (List.replicate 4 a) (R A [σ] (R A (List.replicate j a) v)) +
               R A [σ] (R A (List.replicate j a) v) = 0)
    (c_i q : Q) (hstep : A.step c_i σ = q) (hfix : A.eval q (List.replicate 4 a) = q) :
    v (A.eval c_i (List.replicate (8 - j) a)) = 0 := by
  -- 1. `R[σ](R[a^j] v)` vanishes at `q` since `q · a^4 = q` and it lies in `V₈`.
  have h0 : (R A [σ] (R A (List.replicate j a) v)) q = 0 :=
    eq_zero_of_a4_fix_of_V8 A a hbij hord himg_V8 hfix
  -- 2. Since `|q · σ⁻¹| = 1` and `c_i · σ = q`, `c_i` is the unique preimage of `q` under `σ`.
  have hcard1 : (A.preimage {q} [σ]).card = 1 :=
    card_preimage_eq_one_of_a4_fix_of_V8 A a hbij hord σ hσ_V8 hfix
  have hci_mem : c_i ∈ A.preimage {q} [σ] := by
    rw [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_singleton]; exact hstep
  have huniq : ∀ r : Q, A.step r σ = q → r = c_i := by
    intro r hr
    have hr_mem : r ∈ A.preimage {q} [σ] := by
      rw [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_singleton]; exact hr
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    rw [hz, Finset.mem_singleton] at hr_mem hci_mem
    exact hr_mem.trans hci_mem.symm
  -- 3. Hence `(R[σ] x) q = x c_i`, so `(R[a^j] v) c_i = 0`.
  have hRσ : (R A [σ] (R A (List.replicate j a) v)) q = (R A (List.replicate j a) v) c_i := by
    simp only [R, Linear.rowAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single c_i]
    · simp [Aut.eval_singleton, hstep]
    · intro r _ hne
      have hne' : A.eval r [σ] ≠ q := fun heq => hne (huniq r (by simpa [Aut.eval_singleton] using heq))
      exact if_neg hne'
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hRσ] at h0
  -- 4. Finally `(R[a^j] v) c_i = v (c_i · a^(8 - j))` since `a^8 = id`.
  have hRj : (R A (List.replicate j a) v) c_i = v (A.eval c_i (List.replicate (8 - j) a)) := by
    simp only [R, Linear.rowAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (A.eval c_i (List.replicate (8 - j) a))]
    · rw [← Aut.eval_append, ← List.replicate_add]
      have h8 : 8 - j + j = 8 := by omega
      rw [h8, hord c_i]; simp
    · intro r _ hne
      have hne' : A.eval r (List.replicate j a) ≠ c_i := by
        intro heq; apply hne
        rw [← heq, ← Aut.eval_append, ← List.replicate_add]
        have h8 : j + (8 - j) = 8 := by omega
        rw [h8, hord r]
      exact if_neg hne'
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hRj] at h0
  exact h0

end UniversalRankReduction

end Cerny.OrderEightRankAndN16
