import Erdos159.ProjectiveMoments

open Finset BigOperators
open scoped BigOperators

namespace Erdos159

section SwapM3

variable {Point Line : Type*} [Fintype Point] [Fintype Line]
variable [DecidableEq Point] [DecidableEq Line]
variable (inc : Point → Line → Prop) [DecidableRel inc]

/-- Sum of squared line-counts over all lines through `p`. -/
noncomputable def S2m (P : Finset Point) (p : Point) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
    (lineCount inc P l : ℤ) ^ 2

/-- Sum of line-counts over all lines through `p`. -/
noncomputable def S1m (P : Finset Point) (p : Point) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
    (lineCount inc P l : ℤ)

/-- Third moment of the line-count function. -/
noncomputable def M3 (P : Finset Point) : ℤ :=
  ∑ l : Line, (lineCount inc P l : ℤ) ^ 3

/-- Set obtained by swapping `u ∈ P` for `v ∉ P`. -/
def swapSet (P : Finset Point) (u v : Point) : Finset Point :=
  insert v (P.erase u)

lemma card_filter_insert_erase_of_mem_notMem {α : Type*} [DecidableEq α]
    (s : Finset α) {u v : α} (hu : u ∈ s) (hv : v ∉ s)
    (q : α → Prop) [DecidablePred q] :
    ((insert v (s.erase u)).filter q).card =
      (s.filter q).card + (if q v then 1 else 0) - (if q u then 1 else 0) := by
  classical
  have herase : (s.erase u).filter q = (s.filter q).erase u := by
    ext x
    by_cases hxu : x = u <;> simp [Finset.mem_erase, Finset.mem_filter, hxu]
  rw [Finset.filter_insert, herase]
  have hv_filter : v ∉ (s.filter q).erase u := by
    intro h
    have hv' : v ∈ s.filter q := Finset.mem_of_mem_erase h
    exact hv (Finset.mem_filter.mp hv' |>.1)
  by_cases hqv : q v <;> by_cases hqu : q u
  · have hu_mem : u ∈ s.filter q := by simp [hu, hqu]
    simp [hqv, hqu, Finset.card_insert_of_notMem hv_filter,
      Finset.card_erase_of_mem hu_mem]
    have hpos : 0 < (s.filter q).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    omega
  · have hu_not : u ∉ s.filter q := by simp [hqu]
    have her : (s.filter q).erase u = s.filter q := by
      ext x; simp [hu_not]
    have hvsf : v ∉ s.filter q := by
      intro h; exact hv (Finset.mem_filter.mp h).1
    simp [hqv, hqu, Finset.card_insert_of_notMem hvsf, her]
  · have hu_mem : u ∈ s.filter q := by simp [hu, hqu]
    simp [hqv, hqu, Finset.card_erase_of_mem hu_mem]
  · have hu_not : u ∉ s.filter q := by simp [hqu]
    have her : (s.filter q).erase u = s.filter q := by
      ext x; simp [hu_not]
    simp [hqv, hqu, her]

lemma lineCount_swap (P : Finset Point) {u v : Point}
    (hu : u ∈ P) (hv : v ∉ P) (l : Line) :
    (lineCount inc (swapSet P u v) l : ℤ) =
      (lineCount inc P l : ℤ) -
        (if inc u l then (1 : ℤ) else 0) +
        (if inc v l then (1 : ℤ) else 0) := by
  classical
  unfold lineCount swapSet
  have h := card_filter_insert_erase_of_mem_notMem P hu hv (fun x : Point => inc x l)
  have hz : (((insert v (P.erase u)).filter (fun x : Point => inc x l)).card : ℤ) =
      (((P.filter (fun x : Point => inc x l)).card + (if inc v l then 1 else 0) -
        (if inc u l then 1 else 0) : ℕ) : ℤ) := by exact_mod_cast h
  rw [hz]
  by_cases huv : inc u l <;> by_cases hvv : inc v l
  · have hpos : 0 < (P.filter (fun x : Point => inc x l)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩
    simp only [huv, hvv, ite_true, ite_false]
    rw [Nat.add_sub_cancel]
    have h1 : (1 : ℤ) ≤ ((P.filter (fun x : Point => inc x l)).card : ℤ) := by
      exact_mod_cast hpos
    omega
  · have hpos : 0 < (P.filter (fun x : Point => inc x l)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩
    simp only [huv, hvv, ite_true, ite_false, Nat.add_zero]
    have hc : (((P.filter (fun x : Point => inc x l)).card - 1 : ℕ) : ℤ) =
        ((P.filter (fun x : Point => inc x l)).card : ℤ) - 1 := by
      rw [Nat.cast_sub hpos]
      norm_num
    rw [hc]
    ring
  · simp only [huv, hvv, ite_true, ite_false, Nat.sub_zero]
    push_cast
    ring
  · simp only [huv, hvv, ite_false, Nat.add_zero, Nat.sub_zero]
    omega

/-- First-moment identity through a point: the sum of line-counts over lines
through `p` is `|P|` if `p ∉ P`, and `|P| + q` if `p ∈ P`. -/
lemma S1m_eq (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l) (p : Point) :
    S1m inc P p = (P.card : ℤ) + (if p ∈ P then (q : ℤ) else 0) := by
  classical
  -- rewrite each line count as a sum over points of P
  have hline : ∀ l : Line, (lineCount inc P l : ℤ) =
      ∑ x ∈ P, (if inc x l then (1 : ℤ) else 0) := by
    intro l
    unfold lineCount
    have h := (Finset.card_filter (s := P) (p := fun x : Point => inc x l))
    -- cast card_filter to ℤ
    have hz : ((P.filter (fun x : Point => inc x l)).card : ℤ) =
        ∑ x ∈ P, (if inc x l then (1 : ℤ) else 0) := by
      rw [h]
      push_cast
      rfl
    exact hz
  unfold S1m
  calc
    (∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
        (lineCount inc P l : ℤ))
        = ∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
            ∑ x ∈ P, (if inc x l then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          exact hline l
    _ = ∑ x ∈ P, ∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
            (if inc x l then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ x ∈ P, (if x = p then ((q : ℤ) + 1) else 1) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxp : x = p
          · subst hxp
            have hcount :
                (∑ l ∈ Finset.univ.filter (fun l : Line => inc x l),
                    (if inc x l then (1 : ℤ) else 0)) =
                  ((Finset.univ.filter (fun l : Line => inc x l)).card : ℤ) := by
              have hsum1 : (∑ l ∈ Finset.univ.filter (fun l : Line => inc x l),
                    (1 : ℤ)) =
                  ((Finset.univ.filter (fun l : Line => inc x l)).card : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [← hsum1]
              apply Finset.sum_congr rfl
              intro l hl
              have hinc : inc x l := (Finset.mem_filter.mp hl).2
              simp [hinc]
            rw [if_pos rfl, hcount]
            have hd := hpoint x
            unfold pointDegree at hd
            rw [hd]
            push_cast
            ring
          · obtain ⟨l0, hl0, huniq⟩ := hpair x p hxp
            have hsum : (∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
                  (if inc x l then (1 : ℤ) else 0)) = 1 := by
              have hfilter :
                  (Finset.univ.filter (fun l : Line => inc p l)).filter
                    (fun l : Line => inc x l) = {l0} := by
                ext l
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨hlp, hlx⟩
                  exact huniq l ⟨hlx, hlp⟩
                · intro hl
                  rw [hl]
                  exact ⟨hl0.2, hl0.1⟩
              have hsumif : (∑ l ∈ Finset.univ.filter (fun l : Line => inc p l),
                  (if inc x l then (1 : ℤ) else 0)) =
                  (((Finset.univ.filter (fun l : Line => inc p l)).filter
                    (fun l : Line => inc x l)).card : ℤ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hsumif, hfilter]
              simp
            rw [if_neg hxp, hsum]
    _ = (P.card : ℤ) + (if p ∈ P then (q : ℤ) else 0) := by
          by_cases hp : p ∈ P
          · simp [hp]
            rw [← Finset.add_sum_erase _ _ hp]
            simp only [ite_true]
            have hrest :
                (∑ x ∈ P.erase p, (if x = p then ((q : ℤ) + 1) else (1 : ℤ))) =
                  ((P.erase p).card : ℤ) := by
              have hterm : ∀ x ∈ P.erase p,
                  (if x = p then ((q : ℤ) + 1) else (1 : ℤ)) = 1 := by
                intro x hx
                have hne : x ≠ p := (Finset.mem_erase.mp hx).1
                simp [hne]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hrest]
            have hce : ((P.erase p).card : ℤ) = ((P.card - 1 : ℕ) : ℤ) := by
              rw [Finset.card_erase_of_mem hp]
            rw [hce]
            have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p, hp⟩
            have hnat : P.card - 1 + 1 = P.card := Nat.sub_add_cancel hpos
            have hcast : ((P.card - 1 : ℕ) : ℤ) + 1 = (P.card : ℤ) := by
              exact_mod_cast hnat
            linarith
          · simp [hp]
            have hterm : ∀ x ∈ P,
                (if x = p then ((q : ℤ) + 1) else (1 : ℤ)) = 1 := by
              intro x hx
              have hne : x ≠ p := fun h => hp (h ▸ hx)
              simp [hne]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]


lemma cube_shift (X a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (X - a + b) ^ 3 - X ^ 3 =
      3 * X ^ 2 * (b - a) + 3 * X * (a + b - 2 * a * b) + (b - a) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring

lemma sum_inc_indicator (p : Point) (f : Line → ℤ) :
    (∑ l : Line, f l * (if inc p l then (1 : ℤ) else 0)) =
      ∑ l ∈ Finset.univ.filter (fun l : Line => inc p l), f l := by
  have hfun : (fun l : Line => f l * (if inc p l then (1 : ℤ) else 0)) =
      (fun l : Line => if inc p l then f l else 0) := by
    funext l
    by_cases hp : inc p l <;> simp [hp]
  rw [hfun, ← Finset.sum_filter]

lemma sum_inc_eq_pointDegree (p : Point) :
    (∑ l : Line, (if inc p l then (1 : ℤ) else 0)) =
      (pointDegree inc p : ℤ) := by
  have h := sum_inc_indicator inc p (fun _ : Line => (1 : ℤ))
  simp only [one_mul] at h
  rw [h]
  unfold pointDegree
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact one-swap formula for the third moment `M3` in a finite projective
plane of order `q`: swapping `u ∈ P` for `v ∉ P` along their common line
`l0` changes `M3` by
`3 (S2(v) - S2(u)) + 3 (2 |P| + q) - 6 X(l0)`. -/
lemma deltaM3_swap (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l)
    {u v : Point} (hu : u ∈ P) (hv : v ∉ P)
    (l0 : Line) (hl0u : inc u l0) (hl0v : inc v l0) :
    M3 inc (swapSet P u v) - M3 inc P =
      3 * (S2m inc P v - S2m inc P u) +
        3 * (2 * (P.card : ℤ) + (q : ℤ)) -
        6 * (lineCount inc P l0 : ℤ) := by
  classical
  have huv : u ≠ v := by
    intro h
    exact hv (h ▸ hu)
  have hcommon : ∀ l : Line, inc u l ∧ inc v l → l = l0 := by
    intro l hl
    obtain ⟨l1, _, huniq⟩ := hpair u v huv
    have hll1 : l = l1 := huniq l hl
    have hl0l1 : l0 = l1 := huniq l0 ⟨hl0u, hl0v⟩
    rw [hll1, hl0l1]
  have hstep : M3 inc (swapSet P u v) - M3 inc P =
      ∑ l : Line, (3 * (lineCount inc P l : ℤ) ^ 2 *
          ((if inc v l then (1 : ℤ) else 0) - (if inc u l then (1 : ℤ) else 0)) +
        3 * (lineCount inc P l : ℤ) *
          ((if inc u l then (1 : ℤ) else 0) + (if inc v l then (1 : ℤ) else 0) -
            2 * (if inc u l then (1 : ℤ) else 0) * (if inc v l then (1 : ℤ) else 0)) +
        ((if inc v l then (1 : ℤ) else 0) - (if inc u l then (1 : ℤ) else 0))) := by
    unfold M3
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [lineCount_swap inc P hu hv l]
    have hcu : (if inc u l then (1 : ℤ) else 0) = 0 ∨ (if inc u l then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    have hcv : (if inc v l then (1 : ℤ) else 0) = 0 ∨ (if inc v l then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    exact cube_shift (lineCount inc P l : ℤ) _ _ hcu hcv
  rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : (∑ l : Line, 3 * (lineCount inc P l : ℤ) ^ 2 *
      ((if inc v l then (1 : ℤ) else 0) - (if inc u l then (1 : ℤ) else 0))) =
      3 * (S2m inc P v - S2m inc P u) := by
    have hterm : ∀ l : Line,
        3 * (lineCount inc P l : ℤ) ^ 2 *
          ((if inc v l then (1 : ℤ) else 0) - (if inc u l then (1 : ℤ) else 0)) =
        3 * ((lineCount inc P l : ℤ) ^ 2 * (if inc v l then (1 : ℤ) else 0)) -
          3 * ((lineCount inc P l : ℤ) ^ 2 * (if inc u l then (1 : ℤ) else 0)) := by
      intro l
      ring
    rw [Finset.sum_congr rfl (fun l _ => hterm l)]
    rw [Finset.sum_sub_distrib]
    have hvsum : (∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
        (if inc v l then (1 : ℤ) else 0)) = S2m inc P v := by
      unfold S2m
      exact sum_inc_indicator inc v (fun l : Line => (lineCount inc P l : ℤ) ^ 2)
    have husum : (∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
        (if inc u l then (1 : ℤ) else 0)) = S2m inc P u := by
      unfold S2m
      exact sum_inc_indicator inc u (fun l : Line => (lineCount inc P l : ℤ) ^ 2)
    have hvsum3 : (∑ l : Line, 3 * ((lineCount inc P l : ℤ) ^ 2 *
        (if inc v l then (1 : ℤ) else 0))) = 3 * S2m inc P v := by
      rw [← Finset.mul_sum]
      rw [hvsum]
    have husum3 : (∑ l : Line, 3 * ((lineCount inc P l : ℤ) ^ 2 *
        (if inc u l then (1 : ℤ) else 0))) = 3 * S2m inc P u := by
      rw [← Finset.mul_sum]
      rw [husum]
    rw [hvsum3, husum3]
    ring
  have hB : (∑ l : Line, 3 * (lineCount inc P l : ℤ) *
        ((if inc u l then (1 : ℤ) else 0) + (if inc v l then (1 : ℤ) else 0) -
          2 * (if inc u l then (1 : ℤ) else 0) * (if inc v l then (1 : ℤ) else 0))) =
      3 * (S1m inc P u + S1m inc P v - 2 * (lineCount inc P l0 : ℤ)) := by
    have hcross : (∑ l : Line, (lineCount inc P l : ℤ) *
        (if inc u l then (1 : ℤ) else 0) * (if inc v l then (1 : ℤ) else 0)) =
        (lineCount inc P l0 : ℤ) := by
      have hterm : ∀ l : Line,
          (lineCount inc P l : ℤ) * (if inc u l then (1 : ℤ) else 0) *
            (if inc v l then (1 : ℤ) else 0) =
          (if l = l0 then (lineCount inc P l0 : ℤ) else 0) := by
        intro l
        by_cases h : l = l0
        · subst h
          simp [hl0u, hl0v]
        · have hnot : ¬ (inc u l ∧ inc v l) := fun hh => h (hcommon l hh)
          by_cases hiu : inc u l
          · have hiv : ¬ inc v l := fun hvv => hnot ⟨hiu, hvv⟩
            simp [h, hiu, hiv]
          · simp [h, hiu]
      rw [Finset.sum_congr rfl (fun l _ => hterm l)]
      simp
    have hterm : ∀ l : Line,
        3 * (lineCount inc P l : ℤ) *
          ((if inc u l then (1 : ℤ) else 0) + (if inc v l then (1 : ℤ) else 0) -
            2 * (if inc u l then (1 : ℤ) else 0) * (if inc v l then (1 : ℤ) else 0)) =
        3 * ((lineCount inc P l : ℤ) * (if inc u l then (1 : ℤ) else 0)) +
          3 * ((lineCount inc P l : ℤ) * (if inc v l then (1 : ℤ) else 0)) -
            6 * ((lineCount inc P l : ℤ) * (if inc u l then (1 : ℤ) else 0) *
              (if inc v l then (1 : ℤ) else 0)) := by
      intro l
      ring
    rw [Finset.sum_congr rfl (fun l _ => hterm l)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have husum : (∑ l : Line, (lineCount inc P l : ℤ) *
        (if inc u l then (1 : ℤ) else 0)) = S1m inc P u := by
      unfold S1m
      exact sum_inc_indicator inc u (fun l : Line => (lineCount inc P l : ℤ))
    have hvsum : (∑ l : Line, (lineCount inc P l : ℤ) *
        (if inc v l then (1 : ℤ) else 0)) = S1m inc P v := by
      unfold S1m
      exact sum_inc_indicator inc v (fun l : Line => (lineCount inc P l : ℤ))
    have husum3 : (∑ l : Line, 3 * ((lineCount inc P l : ℤ) *
        (if inc u l then (1 : ℤ) else 0))) = 3 * S1m inc P u := by
      rw [← Finset.mul_sum]
      rw [husum]
    have hvsum3 : (∑ l : Line, 3 * ((lineCount inc P l : ℤ) *
        (if inc v l then (1 : ℤ) else 0))) = 3 * S1m inc P v := by
      rw [← Finset.mul_sum]
      rw [hvsum]
    have hcross6 : (∑ l : Line, 6 * ((lineCount inc P l : ℤ) *
        (if inc u l then (1 : ℤ) else 0) * (if inc v l then (1 : ℤ) else 0))) =
        6 * (lineCount inc P l0 : ℤ) := by
      rw [← Finset.mul_sum]
      rw [hcross]
    rw [husum3, hvsum3, hcross6]
    ring
  have hC : (∑ l : Line,
      ((if inc v l then (1 : ℤ) else 0) - (if inc u l then (1 : ℤ) else 0))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hvsum : (∑ l : Line, (if inc v l then (1 : ℤ) else 0)) =
        (pointDegree inc v : ℤ) := sum_inc_eq_pointDegree inc v
    have husum : (∑ l : Line, (if inc u l then (1 : ℤ) else 0)) =
        (pointDegree inc u : ℤ) := sum_inc_eq_pointDegree inc u
    rw [hvsum, husum, hpoint v, hpoint u]
    push_cast
    ring
  rw [hA, hB, hC]
  have huS1 := S1m_eq inc P q hpoint hpair u
  have hvS1 := S1m_eq inc P q hpoint hpair v
  rw [huS1, hvS1]
  simp [hu, hv]
  ring


/-- Consequence of the exact one-swap formula: if a single swap `u -> v`
cannot decrease `M3`, then `S2(u) - S2(v) ≤ 2 |P| + q`. -/
lemma one_swap_local_min_bound (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l)
    {u v : Point} (hu : u ∈ P) (hv : v ∉ P)
    (l0 : Line) (hl0u : inc u l0) (hl0v : inc v l0)
    (hlocal : 0 ≤ M3 inc (swapSet P u v) - M3 inc P) :
    S2m inc P u - S2m inc P v ≤ 2 * (P.card : ℤ) + (q : ℤ) := by
  have h := deltaM3_swap inc P q hpoint hpair hu hv l0 hl0u hl0v
  have hx : (0 : ℤ) ≤ (lineCount inc P l0 : ℤ) := by
    exact_mod_cast Nat.zero_le (lineCount inc P l0)
  linarith


lemma sum_inc_points (P : Finset Point) (l : Line) :
    (∑ u ∈ P, (if inc u l then (1 : ℤ) else 0)) =
      (lineCount inc P l : ℤ) := by
  classical
  have h := Finset.card_filter (s := P) (p := fun u : Point => inc u l)
  unfold lineCount
  rw [h]
  push_cast
  rfl

/-- Double-counting identity: the sum of `S2` over the points of `P` is `M3(P)`. -/
lemma sum_S2m_eq_M3 (P : Finset Point) :
    (∑ u ∈ P, S2m inc P u) = M3 inc P := by
  classical
  have hS : ∀ u : Point, S2m inc P u =
      ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
        (if inc u l then (1 : ℤ) else 0) := by
    intro u
    unfold S2m
    exact (sum_inc_indicator inc u
      (fun l : Line => (lineCount inc P l : ℤ) ^ 2)).symm
  calc
    (∑ u ∈ P, S2m inc P u)
        = ∑ u ∈ P, ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
            (if inc u l then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          exact hS u
    _ = ∑ l : Line, ∑ u ∈ P, (lineCount inc P l : ℤ) ^ 2 *
            (if inc u l then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
            (∑ u ∈ P, (if inc u l then (1 : ℤ) else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [← Finset.mul_sum]
    _ = ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
            (lineCount inc P l : ℤ) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [sum_inc_points]
    _ = M3 inc P := by
          unfold M3
          apply Finset.sum_congr rfl
          intro l _
          ring


/-- Second moment of the line-count function. -/
noncomputable def M2 (P : Finset Point) : ℤ :=
  ∑ l : Line, (lineCount inc P l : ℤ) ^ 2

/-- Total sum of `S2` over all points: each line contributes `q+1` times its
squared line count. -/
lemma sum_S2m_all (P : Finset Point) (q : ℕ)
    (hline : ∀ l : Line,
      (Finset.univ.filter (fun p : Point => inc p l)).card = q + 1) :
    (∑ v : Point, S2m inc P v) = ((q : ℤ) + 1) * M2 inc P := by
  classical
  have hS : ∀ v : Point, S2m inc P v =
      ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
        (if inc v l then (1 : ℤ) else 0) := by
    intro v
    unfold S2m
    exact (sum_inc_indicator inc v
      (fun l : Line => (lineCount inc P l : ℤ) ^ 2)).symm
  have hcol : ∀ l : Line,
      (∑ v : Point, (if inc v l then (1 : ℤ) else 0)) = (q : ℤ) + 1 := by
    intro l
    have hc : ((Finset.univ.filter (fun p : Point => inc p l)).card : ℤ) =
        ∑ v : Point, (if inc v l then (1 : ℤ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [← hc, hline l]
    push_cast
    rfl
  calc
    (∑ v : Point, S2m inc P v)
        = ∑ v : Point, ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
            (if inc v l then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro v _
          exact hS v
    _ = ∑ l : Line, ∑ v : Point, (lineCount inc P l : ℤ) ^ 2 *
            (if inc v l then (1 : ℤ) else 0) := Finset.sum_comm
    _ = ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 *
            (∑ v : Point, (if inc v l then (1 : ℤ) else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [← Finset.mul_sum]
    _ = ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 * ((q : ℤ) + 1) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [hcol l]
    _ = ((q : ℤ) + 1) * M2 inc P := by
          unfold M2
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring

/-- Sum of `S2` over the points outside `P`: equals `(q+1) M2(P) - M3(P)`. -/
lemma sum_S2m_compl (P : Finset Point) (q : ℕ)
    (hline : ∀ l : Line,
      (Finset.univ.filter (fun p : Point => inc p l)).card = q + 1) :
    (∑ v ∈ Finset.univ.filter (fun v : Point => v ∉ P), S2m inc P v)
      = ((q : ℤ) + 1) * M2 inc P - M3 inc P := by
  classical
  have hall := sum_S2m_all inc P q hline
  have hP := sum_S2m_eq_M3 inc P
  have hsplit : (∑ v : Point, S2m inc P v) =
      (∑ v ∈ P, S2m inc P v) +
        (∑ v ∈ Finset.univ.filter (fun v : Point => v ∉ P), S2m inc P v) := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Point))
      (f := fun v : Point => S2m inc P v) (p := fun v : Point => v ∈ P)
    rw [← h]
    have hf : Finset.univ.filter (fun v : Point => v ∈ P) = P := by
      ext v
      simp
    rw [hf]
  rw [hP, hall] at hsplit
  linarith


/-- Global form of the one-swap local-minimum bound: if every swap `u -> v`
with `u ∈ P`, `v ∉ P` has `M3` nondecreasing, then every such pair satisfies
`S2(u) - S2(v) ≤ 2 |P| + q`. -/
lemma one_swap_local_min_global (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l)
    (hlocal : ∀ u ∈ P, ∀ v ∉ P,
      0 ≤ M3 inc (swapSet P u v) - M3 inc P) :
    ∀ u ∈ P, ∀ v ∉ P, S2m inc P u - S2m inc P v ≤ 2 * (P.card : ℤ) + (q : ℤ) := by
  classical
  intro u hu v hv
  have huv : u ≠ v := by
    intro h
    exact hv (h ▸ hu)
  obtain ⟨l0, hl0, _⟩ := hpair u v huv
  exact one_swap_local_min_bound inc P q hpoint hpair hu hv l0 hl0.1 hl0.2
    (hlocal u hu v hv)


/-- Integer form of the second-moment identity: `M2(P) = |P| (q + |P|)`. -/
lemma M2_eq_moments_two (P : Finset Point) (q : ℕ)
    (hpoint : ∀ p : Point, pointDegree inc p = q + 1)
    (hpair : ∀ p₁ p₂ : Point, p₁ ≠ p₂ →
      ∃! l : Line, inc p₁ l ∧ inc p₂ l) :
    M2 inc P = (P.card : ℤ) * ((q : ℤ) + (P.card : ℤ)) := by
  classical
  have h := moments_two inc P q hpoint hpair
  have hcast : ((∑ l : Line, (lineCount inc P l) ^ 2 : ℕ) : ℤ) =
      ∑ l : Line, (lineCount inc P l : ℤ) ^ 2 := by
    push_cast
    rfl
  unfold M2
  rw [← hcast, h]
  push_cast
  ring

end SwapM3

end Erdos159
