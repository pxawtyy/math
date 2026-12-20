import Mathlib

open Finset

namespace Erdos159

/-- Moore residual trace condition (hydrogen pt1, turn 4, Theorem 2 core):
if `(m₊ - m₋)^2 * (1 + 4q) = (q^2 - 1)^2` with `m₊ ≠ m₋` (encoded by `a ≠ 0`)
and `1 + 4q = s^2`, then `s ∣ 15` and `q ∈ {0, 2, 6, 56}`. -/
theorem moore_residual_trace_condition {q s a : ℤ} (hq : 0 ≤ q) (hs : 0 ≤ s) (_ha : a ≠ 0)
    (h1 : 1 + 4 * q = s ^ 2) (h2 : a ^ 2 * (1 + 4 * q) = (q ^ 2 - 1) ^ 2) :
    s ∣ 15 ∧ (q = 0 ∨ q = 2 ∨ q = 6 ∨ q = 56) := by
  have hs1 : 1 ≤ s := by
    by_contra hcon
    push Not at hcon
    have hs0 : s = 0 := by omega
    subst hs0
    simp at h1
    omega
  by_cases hq0 : q = 0
  · subst hq0
    have hs_eq : s = 1 := by
      have hsq : s ^ 2 = 1 := by linarith [h1]
      have h := (sq_eq_one_iff).mp hsq
      rcases h with h | h
      · exact h
      · omega
    refine ⟨?_, Or.inl rfl⟩
    rw [hs_eq]
    norm_num
  have hq1 : 1 ≤ q := by omega
  have hsq : (a * s) ^ 2 = (q ^ 2 - 1) ^ 2 := by
    have e : (a * s) ^ 2 = a ^ 2 * (1 + 4 * q) := by
      calc (a * s) ^ 2 = a ^ 2 * s ^ 2 := by ring
        _ = a ^ 2 * (1 + 4 * q) := by rw [← h1]
    rw [e, h2]
  have hAa : |a| * s = q ^ 2 - 1 := by
    have habs : |a * s| = |q ^ 2 - 1| := by
      rw [← sq_eq_sq_iff_abs_eq_abs]
      exact hsq
    have hq2ge : (0 : ℤ) ≤ q ^ 2 - 1 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 1 by omega) (show (0 : ℤ) ≤ q + 1 by omega)]
    rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg hq2ge] at habs
    exact habs
  have h16 : 16 * (|a| * s) = (s ^ 2 - 1) ^ 2 - 16 := by
    have e2 : 4 * q = s ^ 2 - 1 := by linarith [h1]
    calc 16 * (|a| * s) = 16 * (q ^ 2 - 1) := by rw [hAa]
      _ = (4 * q) ^ 2 - 16 := by ring
      _ = (s ^ 2 - 1) ^ 2 - 16 := by rw [e2]
  have h15 : (15 : ℤ) = s * (s ^ 3 - 2 * s - 16 * |a|) := by
    linear_combination h16
  have hdvd : s ∣ 15 := ⟨s ^ 3 - 2 * s - 16 * |a|, h15⟩
  refine ⟨hdvd, ?_⟩
  have hsle : s ≤ 15 := Int.le_of_dvd (by norm_num) hdvd
  interval_cases s <;> norm_num at hdvd <;> omega

/-- Bipartite Hoffman combinatorial bound (corrected Lemma A, Section 1;
hydrogen pt1 turns 2–3), in abstract relation form.

Let `R : A → B → Prop`, `S ⊆ A`, `U ⊆ B` (all as finsets), `c b = |S ∩ N(b)|`,
`E_S = ∑ b ∈ U, c b`. Assume:
* `S` and `T ⊆ U` both have card `t`, and `e(S,T) = 0` (empty `K_{t,t}`);
* codegree `≤ 1` inside `S`: two distinct `a₁,a₂ ∈ S` share at most one
  common neighbour in `B` (the bipartite C₄-free condition on `S`);
* every `a ∈ S` has at least `d` neighbours in `U`.
Then `|supp c| ≤ |U| - t`, `E_S ≥ t * d`, and
`E_S^2 ≤ (|U| - t) * (t * (t - 1) + E_S)`. -/
theorem bipartite_hoffman_combinatorial {A B : Type*} [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R]
    (S : Finset A) (U T : Finset B) {t d : ℕ}
    (hScard : S.card = t) (hTcard : T.card = t) (hTsub : T ⊆ U)
    (hempty : ∀ a ∈ S, ∀ b ∈ T, ¬ R a b)
    (hcodeg : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → ∀ b₁ b₂,
      R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂ → b₁ = b₂)
    (hdeg : ∀ a ∈ S, d ≤ (U.filter (fun b => R a b)).card) :
    ((U.filter (fun b => (S.filter (fun a => R a b)).card ≠ 0)).card ≤ U.card - t) ∧
    (t * d ≤ ∑ b ∈ U, (S.filter (fun a => R a b)).card) ∧
    ((∑ b ∈ U, (S.filter (fun a => R a b)).card) ^ 2 ≤
      (U.card - t) * (t * (t - 1) + ∑ b ∈ U, (S.filter (fun a => R a b)).card)) := by
  classical
  -- abbreviation for the codegree function
  set c : B → ℕ := fun b => (S.filter (fun a => R a b)).card with hc
  -- (1) ∑ b, c b * (c b - 1) ≤ t * (t - 1)  via the sigma/offDiag injection
  have hchoose : ∑ b ∈ U, c b * (c b - 1) ≤ t * (t - 1) := by
    have hcardS :
        (U.sigma (fun b => (S.filter (fun a => R a b)).offDiag)).card =
          ∑ b ∈ U, c b * (c b - 1) := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hcardT : (S.offDiag).card = t * (t - 1) := by
      rw [Finset.offDiag_card, hScard, Nat.mul_sub_left_distrib, mul_one]
    have hle : (U.sigma (fun b => (S.filter (fun a => R a b)).offDiag)).card ≤
        (S.offDiag).card := by
      apply Finset.card_le_card_of_injOn (f := fun p : Σ _b : B, A × A => p.2)
      · intro p hp
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        rw [Finset.mem_offDiag] at hp2
        rw [Finset.mem_coe, Finset.mem_offDiag]
        refine ⟨?_, ?_, hp2.2.2⟩
        · exact (Finset.mem_filter.mp hp2.1).1
        · exact (Finset.mem_filter.mp hp2.2.1).1
      · intro p hp q hq hpq
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
        rw [Finset.mem_offDiag] at hp2 hq2
        have hpq2 : p.2 = q.2 := hpq
        obtain ⟨b₁, a₁, a₂⟩ := p
        obtain ⟨b₂, a₁', a₂'⟩ := q
        simp only [Prod.mk.injEq] at hpq2
        obtain ⟨rfl, rfl⟩ := hpq2
        have ha1 : a₁ ∈ S := (Finset.mem_filter.mp hp2.1).1
        have ha2 : a₂ ∈ S := (Finset.mem_filter.mp hp2.2.1).1
        have hbb : b₁ = b₂ := by
          apply hcodeg a₁ ha1 a₂ ha2 hp2.2.2
          · exact (Finset.mem_filter.mp hp2.1).2
          · exact (Finset.mem_filter.mp hp2.2.1).2
          · exact (Finset.mem_filter.mp hq2.1).2
          · exact (Finset.mem_filter.mp hq2.2.1).2
        subst hbb
        rfl
    rw [hcardS, hcardT] at hle
    exact hle
  -- (2) support bound: supp c ⊆ U \ T
  have hsupp : (U.filter (fun b => c b ≠ 0)).card ≤ U.card - t := by
    have hsub : U.filter (fun b => c b ≠ 0) ⊆ U \ T := by
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_sdiff]
      refine ⟨hb.1, ?_⟩
      intro hbT
      apply hb.2
      have hemp : S.filter (fun a => R a b) = ∅ := by
        rw [Finset.filter_false_of_mem]
        intro a ha
        exact hempty a ha b hbT
      show c b = 0
      rw [hc]
      simp [hemp]
    calc (U.filter (fun b => c b ≠ 0)).card ≤ (U \ T).card := Finset.card_le_card hsub
      _ = U.card - T.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
      _ = U.card - t := by rw [hTcard]
  -- (3) E_S = ∑_{a∈S} deg_U(a) ≥ t * d  (double counting)
  have hES : ∑ b ∈ U, c b = ∑ a ∈ S, (U.filter (fun b => R a b)).card := by
    have e1 : ∀ b : B, c b = ∑ a ∈ S, (if R a b then 1 else 0) := by
      intro b
      exact Finset.card_filter (fun a => R a b) S
    simp_rw [e1, Finset.card_filter]
    exact Finset.sum_comm
  have hEd : t * d ≤ ∑ b ∈ U, c b := by
    rw [hES]
    calc t * d = ∑ _a ∈ S, d := by rw [Finset.sum_const, hScard, smul_eq_mul]
      _ ≤ ∑ a ∈ S, (U.filter (fun b => R a b)).card := Finset.sum_le_sum hdeg
  -- (4) combine Cauchy–Schwarz on the support with the upper bound
  have hupper : ∑ b ∈ U, (c b) ^ 2 ≤ t * (t - 1) + ∑ b ∈ U, c b := by
    have hid : ∑ b ∈ U, (c b) ^ 2 =
        (∑ b ∈ U, c b * (c b - 1)) + ∑ b ∈ U, c b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      cases hb : c b with
      | zero => simp
      | succ k =>
        change (k + 1) ^ 2 = (k + 1) * k + (k + 1)
        ring
    rw [hid]
    exact Nat.add_le_add_right hchoose _
  have hsum_supp : ∑ b ∈ U.filter (fun b => c b ≠ 0), c b = ∑ b ∈ U, c b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : c b ≠ 0
    · simp [hb]
    · have hb0 : c b = 0 := not_not.mp hb
      simp [hb0]
  have hsq_supp : ∑ b ∈ U.filter (fun b => c b ≠ 0), (c b) ^ 2 = ∑ b ∈ U, (c b) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : c b ≠ 0
    · simp [hb]
    · have hb0 : c b = 0 := not_not.mp hb
      simp [hb0]
  have hcauchy : (∑ b ∈ U, c b) ^ 2 ≤
      (U.filter (fun b => c b ≠ 0)).card * (∑ b ∈ U, (c b) ^ 2) := by
    rw [← hsum_supp, ← hsq_supp]
    simpa using (sq_sum_le_card_mul_sum_sq (s := U.filter (fun b => c b ≠ 0)) (f := c))
  have hmain : (∑ b ∈ U, c b) ^ 2 ≤
      (U.card - t) * (t * (t - 1) + ∑ b ∈ U, c b) := by
    calc (∑ b ∈ U, c b) ^ 2
        ≤ (U.filter (fun b => c b ≠ 0)).card * (∑ b ∈ U, (c b) ^ 2) := hcauchy
      _ ≤ (U.card - t) * (∑ b ∈ U, (c b) ^ 2) :=
          Nat.mul_le_mul_right _ hsupp
      _ ≤ (U.card - t) * (t * (t - 1) + ∑ b ∈ U, c b) :=
          Nat.mul_le_mul_left _ hupper
  exact ⟨hsupp, hEd, hmain⟩


end Erdos159
