import Mathlib

open Finset

namespace Erdos159

/-- Upper bound in the corrected Lemma A (hydrogen pt1, turn 2): if
`∑ b, c b * (c b - 1) ≤ t * (t - 1)` (each pair counted at most once across
the `c b`'s), then `∑ b, (c b)^2 ≤ t * (t - 1) + ∑ b, c b`. -/
theorem sum_sq_le_of_choose_le {B : Type*} (s : Finset B) (c : B → ℕ) (t : ℕ)
    (hchoose : ∑ b ∈ s, c b * (c b - 1) ≤ t * (t - 1)) :
    ∑ b ∈ s, (c b) ^ 2 ≤ t * (t - 1) + ∑ b ∈ s, c b := by
  have hid : ∑ b ∈ s, (c b) ^ 2 =
      (∑ b ∈ s, c b * (c b - 1)) + ∑ b ∈ s, c b := by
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

/-- Cauchy–Schwarz over ℕ, in the form used by Lemma A:
`(∑ b ∈ s, c b)^2 ≤ #s * ∑ b ∈ s, (c b)^2`. -/
theorem sq_sum_le_card_mul_sum_sq_nat {B : Type*} (s : Finset B) (c : B → ℕ) :
    (∑ b ∈ s, c b) ^ 2 ≤ s.card * ∑ b ∈ s, (c b) ^ 2 := by
  simpa using (sq_sum_le_card_mul_sum_sq (s := s) (f := c))

/-- **Corrected Lemma A** (hydrogen pt1 turn 2, repaired by the bridge audit):
the lower bound involves the *support* `|{b | c b ≠ 0}|`, not `N - t + 1`.
(Indeed `∑ c^2 ≥ E_S^2 / |B₊|` from Cauchy–Schwarz; replacing `|B₊|` by the
smaller `N - t + 1` would strengthen the inequality in the wrong direction —
countermodel: `c ≡ 1`.) -/
theorem lemmaA_corrected {B : Type*} (s : Finset B) (c : B → ℕ) (t : ℕ)
    (hchoose : ∑ b ∈ s, c b * (c b - 1) ≤ t * (t - 1)) :
    ((∑ b ∈ s, c b) ^ 2 ≤
        (s.filter (fun b => c b ≠ 0)).card * (∑ b ∈ s, (c b) ^ 2)) ∧
    (∑ b ∈ s, (c b) ^ 2 ≤ t * (t - 1) + ∑ b ∈ s, c b) := by
  refine ⟨?_, sum_sq_le_of_choose_le s c t hchoose⟩
  have hsum : ∑ b ∈ s.filter (fun b => c b ≠ 0), c b = ∑ b ∈ s, c b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : c b ≠ 0
    · simp [hb]
    · have hb0 : c b = 0 := not_not.mp hb
      simp [hb0]
  have hsq : ∑ b ∈ s.filter (fun b => c b ≠ 0), (c b) ^ 2 = ∑ b ∈ s, (c b) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : c b ≠ 0
    · simp [hb]
    · have hb0 : c b = 0 := not_not.mp hb
      simp [hb0]
  rw [← hsum, ← hsq]
  exact sq_sum_le_card_mul_sum_sq_nat _ _


end Erdos159
