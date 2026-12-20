import Mathlib

open Finset BigOperators
open scoped BigOperators

namespace Erdos159

section Incidence

variable {Point Line : Type*} [Fintype Point] [Fintype Line]
variable [DecidableEq Point] [DecidableEq Line]
variable (inc : Point → Line → Prop) [DecidableRel inc]

/-- Number of lines through a point. -/
def pointDegree (p : Point) : ℕ :=
  (Finset.univ.filter (fun l : Line => inc p l)).card

/-- Number of points of `P` lying on a line. -/
def lineCount (P : Finset Point) (l : Line) : ℕ :=
  (P.filter (fun p => inc p l)).card

/-- Number of lines with no point of `P` (external lines of `P`). -/
def externalLines (P : Finset Point) : ℕ :=
  (Finset.univ.filter (fun l : Line => lineCount inc P l = 0)).card

/-- First moment identity for a finite projective plane: the total number of
incidences between `P` and the lines is `|P| * (q + 1)`. -/
theorem moments_one (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1) :
    (∑ l : Line, lineCount inc P l) = P.card * (q + 1) := by
  classical
  calc
    (∑ l : Line, lineCount inc P l)
        = ∑ l : Line, ∑ p ∈ P, (if inc p l then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [lineCount, Finset.card_filter]
    _ = ∑ p ∈ P, ∑ l : Line, (if inc p l then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ p ∈ P, pointDegree inc p := by
          apply Finset.sum_congr rfl
          intro p _
          rw [pointDegree, Finset.card_filter]
    _ = ∑ p ∈ P, (q + 1) := by
          apply Finset.sum_congr rfl
          intro p _
          exact hpoint p
    _ = P.card * (q + 1) := by simp

/-- Second moment identity for a finite projective plane: the sum of squares
of the line counts is `|P| * (q + |P|)`. -/
theorem moments_two (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l) :
    (∑ l : Line, (lineCount inc P l) ^ 2) = P.card * (q + P.card) := by
  classical
  have hsq : ∀ l : Line, (lineCount inc P l) ^ 2 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P,
        (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0) := by
    intro l
    have hlin : lineCount inc P l =
        ∑ p ∈ P, (if inc p l then (1 : ℕ) else 0) := by
      rw [lineCount, Finset.card_filter]
    rw [hlin, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p₁ _
    apply Finset.sum_congr rfl
    intro p₂ _
    by_cases h1 : inc p₁ l <;> by_cases h2 : inc p₂ l <;> simp [h1, h2]
  have hswap :
      (∑ l : Line, ∑ p₁ ∈ P, ∑ p₂ ∈ P,
        (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0))
      = ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ l : Line,
        (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p₁ _
    rw [Finset.sum_comm]
  have hfilter : ∀ p₁ p₂ : Point,
      (∑ l : Line, (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0)) =
        (Finset.univ.filter (fun l : Line => inc p₁ l ∧ inc p₂ l)).card := by
    intro p₁ p₂
    rw [Finset.card_filter]
  have hdiag : ∀ p : Point,
      (Finset.univ.filter (fun l : Line => inc p l ∧ inc p l)).card = q + 1 := by
    intro p
    have : (Finset.univ.filter (fun l : Line => inc p l ∧ inc p l)) =
        (Finset.univ.filter (fun l : Line => inc p l)) := by
      ext l
      simp
    rw [this]
    exact hpoint p
  have hoff : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      (Finset.univ.filter (fun l : Line => inc p₁ l ∧ inc p₂ l)).card = 1 := by
    intro p₁ p₂ hne
    obtain ⟨l0, hl0, huniq⟩ := hpair p₁ p₂ hne
    rw [Finset.card_eq_one]
    refine ⟨l0, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      exact huniq l hl
    · intro hl
      rw [hl]
      exact hl0
  have hinner : ∀ p₁ ∈ P,
      (∑ p₂ ∈ P, (Finset.univ.filter
        (fun l : Line => inc p₁ l ∧ inc p₂ l)).card) = q + P.card := by
    intro p₁ hp₁
    rw [← Finset.add_sum_erase _ _ hp₁]
    have hdiag' : (Finset.univ.filter
        (fun l : Line => inc p₁ l ∧ inc p₁ l)).card = q + 1 := hdiag p₁
    rw [hdiag']
    have hoffsum :
        (∑ p₂ ∈ P.erase p₁, (Finset.univ.filter
          (fun l : Line => inc p₁ l ∧ inc p₂ l)).card) = P.card - 1 := by
      calc
        (∑ p₂ ∈ P.erase p₁, (Finset.univ.filter
            (fun l : Line => inc p₁ l ∧ inc p₂ l)).card)
            = ∑ p₂ ∈ P.erase p₁, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro p₂ hp₂
                have hne : p₁ ≠ p₂ := by
                  have h := (Finset.mem_erase.mp hp₂).1
                  exact fun h' => h h'.symm
                exact hoff p₁ p₂ hne
        _ = P.card - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem hp₁]
    rw [hoffsum]
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p₁, hp₁⟩
    omega
  calc
    (∑ l : Line, (lineCount inc P l) ^ 2)
        = ∑ l : Line, ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          exact hsq l
    _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ l : Line,
          (if inc p₁ l ∧ inc p₂ l then (1 : ℕ) else 0) := hswap
    _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P, (Finset.univ.filter
          (fun l : Line => inc p₁ l ∧ inc p₂ l)).card := by
          apply Finset.sum_congr rfl
          intro p₁ _
          apply Finset.sum_congr rfl
          intro p₂ _
          exact hfilter p₁ p₂
    _ = ∑ p₁ ∈ P, (q + P.card) := by
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          exact hinner p₁ hp₁
    _ = P.card * (q + P.card) := by simp

/-- The quadratic weight `w_k(x) = (x-k)(x-k-1)` in `ℤ`. -/
def quadWeight (k : ℕ) (x : ℕ) : ℤ :=
  ((x : ℤ) - (k : ℤ)) * ((x : ℤ) - (k : ℤ) - 1)

/-- Cost of the lines meeting `P`, i.e. the sum of `w_k` over nonzero line
counts. -/
noncomputable def quadraticCost (P : Finset Point) (k : ℕ) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Line => lineCount inc P l ≠ 0),
    quadWeight k (lineCount inc P l)

/-- Splitting the total quadratic cost into the contribution of external
lines (`k(k+1)` each) and the cost of nonempty lines. -/
theorem quadratic_budget_split (P : Finset Point) (k : ℕ) :
    (∑ l : Line, quadWeight k (lineCount inc P l)) =
      (k : ℤ) * ((k : ℤ) + 1) * (externalLines inc P) +
        quadraticCost inc P k := by
  classical
  unfold quadraticCost externalLines
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Line))
      (f := fun l : Line => quadWeight k (lineCount inc P l))
      (p := fun l : Line => lineCount inc P l = 0)]
  congr 1
  · have hterm : ∀ l ∈ Finset.univ.filter
        (fun l : Line => lineCount inc P l = 0),
        quadWeight k (lineCount inc P l) = (k : ℤ) * ((k : ℤ) + 1) := by
      intro l hl
      have hx : lineCount inc P l = 0 := (Finset.mem_filter.mp hl).2
      simp [quadWeight, hx]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring

/-- **Exact Quadratic Budget Identity** for any finite projective plane of
order `q`: for a point set `P` and any `k`,
`k(k+1) n0 + Σ_{X≠0} (X-k)(X-k-1) = |P|(q+|P|) - (2k+1)|P|(q+1) + k(k+1)(q²+q+1)`. -/
theorem quadratic_budget (P : Finset Point) (q k : ℕ)
    (hline_card : Fintype.card Line = q ^ 2 + q + 1)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l) :
    (k : ℤ) * ((k : ℤ) + 1) * (externalLines inc P) +
        quadraticCost inc P k =
      (P.card : ℤ) * ((q : ℤ) + P.card) -
        (2 * (k : ℤ) + 1) * ((P.card : ℤ) * ((q : ℤ) + 1)) +
        (k : ℤ) * ((k : ℤ) + 1) * ((q : ℤ) ^ 2 + q + 1) := by
  classical
  have hm1 := moments_one inc P q hpoint
  have hm2 := moments_two inc P q hpoint hpair
  have hm1z : (∑ l : Line, (lineCount inc P l : ℤ)) =
      (P.card : ℤ) * ((q : ℤ) + 1) := by
    have hcast : ((∑ l : Line, lineCount inc P l : ℕ) : ℤ) =
        ∑ l : Line, (lineCount inc P l : ℤ) := by
      push_cast
      rfl
    rw [← hcast, hm1]
    push_cast
    ring
  have hm2z : (∑ l : Line, (lineCount inc P l : ℤ) ^ 2) =
      (P.card : ℤ) * ((q : ℤ) + P.card) := by
    have hcast : ((∑ l : Line, (lineCount inc P l) ^ 2 : ℕ) : ℤ) =
        ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 := by
      push_cast
      rfl
    rw [← hcast, hm2]
    push_cast
    ring
  have hsum : (∑ l : Line, quadWeight k (lineCount inc P l)) =
      (P.card : ℤ) * ((q : ℤ) + P.card) -
        (2 * (k : ℤ) + 1) * ((P.card : ℤ) * ((q : ℤ) + 1)) +
        (k : ℤ) * ((k : ℤ) + 1) * ((q : ℤ) ^ 2 + q + 1) := by
    have hw : ∀ l : Line, quadWeight k (lineCount inc P l) =
        (lineCount inc P l : ℤ) ^ 2 -
          (2 * (k : ℤ) + 1) * (lineCount inc P l : ℤ) +
          (k : ℤ) * ((k : ℤ) + 1) := by
      intro l
      unfold quadWeight
      ring
    rw [Finset.sum_congr rfl (fun l _ => hw l)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hm2z, hm1z, hline_card]
    push_cast
    ring
  rw [← quadratic_budget_split inc P k]
  exact hsum

/-- Quadratic arc bound: if every line meets `P` in at most `K` points, then
`K n0 ≥ |P|(q+|P|) - (K+1)|P|(q+1) + K(q²+q+1)`. -/
theorem quadratic_arc_bound (P : Finset Point) (q K : ℕ)
    (hline_card : Fintype.card Line = q ^ 2 + q + 1)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l)
    (hK : ∀ l : Line, lineCount inc P l ≤ K) :
    (K : ℤ) * (externalLines inc P) ≥
      (P.card : ℤ) * ((q : ℤ) + P.card) -
        ((K : ℤ) + 1) * ((P.card : ℤ) * ((q : ℤ) + 1)) +
        (K : ℤ) * ((q : ℤ) ^ 2 + q + 1) := by
  classical
  have hm1 := moments_one inc P q hpoint
  have hm2 := moments_two inc P q hpoint hpair
  have hm1z : (∑ l : Line, (lineCount inc P l : ℤ)) =
      (P.card : ℤ) * ((q : ℤ) + 1) := by
    have hcast : ((∑ l : Line, lineCount inc P l : ℕ) : ℤ) =
        ∑ l : Line, (lineCount inc P l : ℤ) := by push_cast; rfl
    rw [← hcast, hm1]; push_cast; ring
  have hm2z : (∑ l : Line, (lineCount inc P l : ℤ) ^ 2) =
      (P.card : ℤ) * ((q : ℤ) + P.card) := by
    have hcast : ((∑ l : Line, (lineCount inc P l) ^ 2 : ℕ) : ℤ) =
        ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 := by push_cast; rfl
    rw [← hcast, hm2]; push_cast; ring
  have hineq : ∀ x : ℕ, x ≤ K →
      (x : ℤ) ^ 2 ≤
        ((K : ℤ) + 1) * (x : ℤ) - (K : ℤ) +
          (if x = 0 then (K : ℤ) else 0) := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0; simp
    · have hxint : (1 : ℤ) ≤ x := by exact_mod_cast hpos
      have hxK : (x : ℤ) ≤ K := by exact_mod_cast hx
      have hxne : x ≠ 0 := by omega
      simp only [hxne, if_false]
      have hmul : ((x : ℤ) - 1) * ((x : ℤ) - K) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos <;> linarith
      nlinarith
  have hsum_le : (∑ l : Line, (lineCount inc P l : ℤ) ^ 2) ≤
      ∑ l : Line, (((K : ℤ) + 1) * (lineCount inc P l : ℤ) -
        (K : ℤ) + (if lineCount inc P l = 0 then (K : ℤ) else 0)) := by
    apply Finset.sum_le_sum
    intro l _
    exact hineq (lineCount inc P l) (hK l)
  have hifsum : (∑ l : Line, (if lineCount inc P l = 0 then (K : ℤ) else 0)) =
      (K : ℤ) * (externalLines inc P) := by
    rw [← Finset.sum_filter]
    unfold externalLines
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrhs : (∑ l : Line, (((K : ℤ) + 1) * (lineCount inc P l : ℤ) -
        (K : ℤ) + (if lineCount inc P l = 0 then (K : ℤ) else 0))) =
      ((K : ℤ) + 1) * (∑ l : Line, (lineCount inc P l : ℤ)) -
        (K : ℤ) * (Fintype.card Line : ℤ) +
        (∑ l : Line, (if lineCount inc P l = 0 then (K : ℤ) else 0)) := by
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hrhs, hm2z, hm1z, hifsum, hline_card] at hsum_le
  push_cast at hsum_le
  linarith

/-- The cubic auxiliary polynomial `P_3(x) = 1 + (x-r)^2(x-1)/r^2`, expanded
as `(x^3 - (2r+1)x^2 + (r^2+2r)x)/r^2`. -/
noncomputable def cubicWeight (r : ℝ) (x : ℕ) : ℝ :=
  1 + (((x : ℝ) - r) ^ 2 * ((x : ℝ) - 1)) / r ^ 2

lemma cubicWeight_zero {r : ℝ} (hr : r ≠ 0) : cubicWeight r 0 = 0 := by
  unfold cubicWeight
  field_simp [hr]
  ring

lemma cubicWeight_ge_one {r : ℝ} (hr : 0 < r) {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ cubicWeight r x := by
  unfold cubicWeight
  have hr2 : 0 < r ^ 2 := by positivity
  have hxr : 0 ≤ (x : ℝ) - 1 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hnum : 0 ≤ ((x : ℝ) - r) ^ 2 * ((x : ℝ) - 1) := by positivity
  have hdiv : 0 ≤ (((x : ℝ) - r) ^ 2 * ((x : ℝ) - 1)) / r ^ 2 :=
    div_nonneg hnum (le_of_lt hr2)
  linarith

/-- **Cubic External-Lines Theorem** for any finite projective plane of order
`q`: for any real `r > 0`,
`n0(P) ≥ N - (M3 - (2r+1)M2 + (r²+2r)M1) / r²`,
where `M1, M2, M3` are the first three moments of the line-count function. -/
theorem cubic_external_lines_bound (P : Finset Point) (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l) :
    (externalLines inc P : ℝ) ≥
      (Fintype.card Line : ℝ) -
        ((∑ l : Line, (lineCount inc P l : ℝ) ^ 3) -
          (2 * r + 1) * ((P.card : ℝ) * ((q : ℝ) + P.card)) +
          (r ^ 2 + 2 * r) * ((P.card : ℝ) * ((q : ℝ) + 1))) / r ^ 2 := by
  classical
  have hrne : r ≠ 0 := ne_of_gt hr
  have hm1 := moments_one inc P q hpoint
  have hm2 := moments_two inc P q hpoint hpair
  -- pointwise: `1 ≤ cubicWeight r (X l)` for nonempty lines, and `0` for empty lines
  have hpointwise : ∀ l : Line,
      (if lineCount inc P l = 0 then (0 : ℝ) else 1) ≤ cubicWeight r (lineCount inc P l) := by
    intro l
    by_cases h0 : lineCount inc P l = 0
    · simp [h0, cubicWeight_zero hrne]
    · simp only [h0, if_false]
      exact cubicWeight_ge_one hr (Nat.pos_of_ne_zero h0)
  have hsum_le :
      (∑ l : Line, (if lineCount inc P l = 0 then (0 : ℝ) else 1)) ≤
        ∑ l : Line, cubicWeight r (lineCount inc P l) :=
    Finset.sum_le_sum (fun l _ => hpointwise l)
  have hcount :
      (∑ l : Line, (if lineCount inc P l = 0 then (0 : ℝ) else 1)) =
        (Fintype.card Line : ℝ) - (externalLines inc P : ℝ) := by
    have hcardmax : (Finset.univ.filter
        (fun l : Line => ¬ lineCount inc P l = 0)).card =
        Fintype.card Line - externalLines inc P := by
      unfold externalLines
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset Line))
        (p := fun l : Line => lineCount inc P l = 0)
      rw [Finset.card_univ] at h
      omega
    have hsum : (∑ l : Line, (if lineCount inc P l = 0 then (0 : ℝ) else 1)) =
        ((Finset.univ.filter (fun l : Line => ¬ lineCount inc P l = 0)).card : ℝ) := by
      rw [Finset.sum_ite]
      simp
    rw [hsum, hcardmax]
    have hle : externalLines inc P ≤ Fintype.card Line := by
      unfold externalLines
      rw [← Finset.card_univ]
      exact Finset.card_filter_le _ _
    exact_mod_cast (Nat.cast_sub hle : ((Fintype.card Line - externalLines inc P : ℕ) : ℝ) =
      (Fintype.card Line : ℝ) - (externalLines inc P : ℝ))
  have hsum_cubic :
      (∑ l : Line, cubicWeight r (lineCount inc P l)) =
        ((∑ l : Line, (lineCount inc P l : ℝ) ^ 3) -
          (2 * r + 1) * ((P.card : ℝ) * ((q : ℝ) + P.card)) +
          (r ^ 2 + 2 * r) * ((P.card : ℝ) * ((q : ℝ) + 1))) / r ^ 2 := by
    have hw : ∀ l : Line, cubicWeight r (lineCount inc P l) =
        ((lineCount inc P l : ℝ) ^ 3 -
          (2 * r + 1) * (lineCount inc P l : ℝ) ^ 2 +
          (r ^ 2 + 2 * r) * (lineCount inc P l : ℝ)) / r ^ 2 := by
      intro l
      unfold cubicWeight
      field_simp [hrne]
      ring
    rw [Finset.sum_congr rfl (fun l _ => hw l)]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hm1r : (∑ l : Line, (lineCount inc P l : ℝ)) =
        (P.card : ℝ) * ((q : ℝ) + 1) := by
      have hcast : ((∑ l : Line, lineCount inc P l : ℕ) : ℝ) =
          ∑ l : Line, (lineCount inc P l : ℝ) := by push_cast; rfl
      rw [← hcast, hm1]; push_cast; ring
    have hm2r : (∑ l : Line, (lineCount inc P l : ℝ) ^ 2) =
        (P.card : ℝ) * ((q : ℝ) + P.card) := by
      have hcast : ((∑ l : Line, (lineCount inc P l) ^ 2 : ℕ) : ℝ) =
          ∑ l : Line, (lineCount inc P l : ℝ) ^ 2 := by push_cast; rfl
      rw [← hcast, hm2]; push_cast; ring
    rw [hm1r, hm2r]
  rw [hcount, hsum_cubic] at hsum_le
  linarith

end Incidence

end Erdos159
