import Mathlib

/-!
# Erdős #28: Exact quadruple identities `(I₁)` and `(I₂)`

For a finite `F : Finset ℕ`, the squared representation count and its second
moment are expressed in terms of the difference coefficients `c_d(r)` and
`c'_d(r)`. Also contains the elementary growth bound and the pointwise
polynomial identities for `K = 5, 7, 9`.
-/

open scoped BigOperators
open Finset

namespace Erdos28

/-- Ordered representation count of `n` restricted to a finite set `F ⊆ ℕ`. -/
def repCount (F : Finset ℕ) (n : ℕ) : ℕ :=
  ((F ×ˢ F).filter (fun p => p.1 + p.2 = n)).card

/-- Difference coefficient `c_d(r) = ∑_{a,b ∈ F, a - b = d} r^(a + b)`. -/
def diffCoeff (F : Finset ℕ) (r : ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ (F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d), r ^ (p.1 + p.2)

/-- Radial derivative `c'_d(r) = ∑_{a,b ∈ F, a - b = d} (a + b) r^(a + b)`. -/
def diffCoeffDeriv (F : Finset ℕ) (r : ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ (F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
    ((p.1 + p.2 : ℕ) : ℝ) * r ^ (p.1 + p.2)

/-- Even symmetry: `c_{-d}(r) = c_d(r)`. -/
lemma diffCoeff_neg (F : Finset ℕ) (r : ℝ) (d : ℤ) :
    diffCoeff F r (-d) = diffCoeff F r d := by
  unfold diffCoeff
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p _
    simp [Nat.add_comm]

/-- Pointwise algebraic identity generating the Dirichlet energy `(I₂)`. -/
lemma quadruple_dirichlet_algebra {a b c e : ℝ} (h : a + b = c + e) :
    2 * (a + b) ^ 2 =
      ((a + c) * (b + e) + (a - c) * (e - b)) +
      ((a + e) * (b + c) + (a - e) * (c - b)) := by
  have h1 : 2 * (a + b) ^ 2 = 2 * (a + b) * (c + e) := by
    rw [h]; ring
  rw [h1]
  ring

/-- Quadruple sum `a + b = c + e` parametrized by `n` vs. by `d = a - c`. -/
lemma sum_quadruples_eq_diff (F : Finset ℕ) (g : ℕ × ℕ × ℕ × ℕ → ℝ) :
    ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        g (q.1.1, q.1.2, q.2.1, q.2.2) =
    ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter
        (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ)),
        g (q.1.1, q.2.2, q.1.2, q.2.1) := by
  refine Finset.sum_bij
    (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, by omega⟩
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, e₁⟩⟩
    rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, e₂⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, by omega⟩
  · intro q _; rfl

/-- Expand a sum of two squares over a finite index set. -/
lemma sq_add_sq_sum {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (d : ℝ) :
    (∑ p ∈ S, f p) ^ 2 + d ^ 2 * (∑ p ∈ S, g p) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (f p * f q + d ^ 2 * (g p * g q)) := by
  have hf : (∑ p ∈ S, f p) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, f p * f q := by
    rw [sq, Finset.sum_mul_sum]
  have hg : (∑ p ∈ S, g p) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, g p * g q := by
    rw [sq, Finset.sum_mul_sum]
  rw [hf, hg]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]

/-- Exact combinatorial identity (I₁) over any `F : Finset ℕ` and any `r : ℝ`:
    `∑_n r_F(n)^2 r^(2n) = ∑_d c_d(r)^2`. -/
theorem identity_I1_finset (F : Finset ℕ) (S_n : Finset ℕ) (S_d : Finset ℤ) (r : ℝ)
    (hSn : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ S_n)
    (hSd : ∀ a ∈ F, ∀ c ∈ F, (a : ℤ) - (c : ℤ) ∈ S_d) :
    ∑ n ∈ S_n, ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
    ∑ d ∈ S_d, (diffCoeff F r d) ^ 2 := by
  have hLHS :
      ∑ n ∈ S_n, ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
      ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
    have h1 : ∀ n ∈ S_n,
        ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
        ∑ q ∈ (((F ×ˢ F).filter (fun p => p.1 + p.2 = n)) ×ˢ
               ((F ×ˢ F).filter (fun p => p.1 + p.2 = n))),
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
      intro n _
      have hconst : ∀ q ∈ (((F ×ˢ F).filter (fun p => p.1 + p.2 = n)) ×ˢ
                           ((F ×ˢ F).filter (fun p => p.1 + p.2 = n))),
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) = r ^ (2 * n) := by
        intro q hq
        simp only [mem_product, mem_filter] at hq
        congr 1; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      unfold repCount
      push_cast; ring
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext q
      simp only [mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨n, _, ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩⟩
        exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨q.1.1 + q.1.2, hSn _ h1.1 _ h1.2, ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
    · intro n₁ _ n₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [mem_product, mem_filter] at hq₁ hq₂
      exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  have hRHS :
      ∑ d ∈ S_d, (diffCoeff F r d) ^ 2 =
      ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter
          (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ)),
        r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
    have h2 : ∀ d ∈ S_d,
        (diffCoeff F r d) ^ 2 =
        ∑ q ∈ (((F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)) ×ˢ
               ((F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d))),
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
      intro d _
      unfold diffCoeff
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl h2]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext q
      simp only [mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨d, _, ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩⟩
        exact ⟨⟨h1, h2⟩, heq1.trans heq2.symm⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨(q.1.1 : ℤ) - (q.1.2 : ℤ), hSd _ h1.1 _ h1.2, ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [mem_product, mem_filter] at hq₁ hq₂
      exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  rw [hLHS, hRHS]
  calc ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)
      = ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2),
          (fun t : ℕ × ℕ × ℕ × ℕ => r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2))
            (q.1.1, q.1.2, q.2.1, q.2.2) := rfl
    _ = ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter
          (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ)),
          (fun t : ℕ × ℕ × ℕ × ℕ => r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2))
            (q.1.1, q.2.2, q.1.2, q.2.1) :=
        sum_quadruples_eq_diff F (fun t => r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2))
    _ = ∑ q ∈ ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter
          (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ)),
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
        refine Finset.sum_congr rfl ?_
        intro q _
        dsimp only
        rw [show q.1.1 + q.2.2 + q.1.2 + q.2.1 = q.1.1 + q.1.2 + q.2.1 + q.2.2 by omega]

/-- Exact Dirichlet-energy combinatorial identity (I₂) over any `F : Finset ℕ`:
    `∑_n n^2 r_F(n)^2 r^(2n) = ∑_d (c'_d(r)^2 + d^2 c_d(r)^2)`. -/
theorem identity_I2_finset (F : Finset ℕ) (S_n : Finset ℕ) (S_d : Finset ℤ) (r : ℝ)
    (hSn : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ S_n)
    (hSd : ∀ a ∈ F, ∀ c ∈ F, (a : ℤ) - (c : ℤ) ∈ S_d) :
    ∑ n ∈ S_n, ((n : ℝ) ^ 2) * ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
    ∑ d ∈ S_d, ((diffCoeffDeriv F r d) ^ 2 + (d : ℝ) ^ 2 * (diffCoeff F r d) ^ 2) := by
  let Q := ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let D := ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter
      (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ))
  have hLHS :
      ∑ n ∈ S_n, ((n : ℝ) ^ 2) * ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
      ∑ q ∈ Q, (((q.1.1 + q.1.2 : ℕ) : ℝ) ^ 2) * r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
    have h1 : ∀ n ∈ S_n,
        ((n : ℝ) ^ 2) * ((repCount F n : ℝ) ^ 2) * r ^ (2 * n) =
        ∑ q ∈ (((F ×ˢ F).filter (fun p => p.1 + p.2 = n)) ×ˢ
               ((F ×ˢ F).filter (fun p => p.1 + p.2 = n))),
          (((q.1.1 + q.1.2 : ℕ) : ℝ) ^ 2) * r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) := by
      intro n _
      have hconst : ∀ q ∈ (((F ×ˢ F).filter (fun p => p.1 + p.2 = n)) ×ˢ
                           ((F ×ˢ F).filter (fun p => p.1 + p.2 = n))),
          (((q.1.1 + q.1.2 : ℕ) : ℝ) ^ 2) * r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) =
          ((n : ℝ) ^ 2) * r ^ (2 * n) := by
        intro q hq
        simp only [mem_product, mem_filter] at hq
        rw [hq.1.2]
        congr 2; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      unfold repCount; push_cast; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
    · congr 1; ext q
      simp only [Q, mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨n, _, ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨q.1.1 + q.1.2, hSn _ h1.1 _ h1.2, ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
    · intro n₁ _ n₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [mem_product, mem_filter] at hq₁ hq₂
      exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  have hRHS :
      ∑ d ∈ S_d, ((diffCoeffDeriv F r d) ^ 2 + (d : ℝ) ^ 2 * (diffCoeff F r d) ^ 2) =
      ∑ q ∈ D,
        ((((q.1.1 + q.1.2 : ℕ) : ℝ) * ((q.2.1 + q.2.2 : ℕ) : ℝ) +
          ((q.1.1 : ℝ) - (q.1.2 : ℝ)) * ((q.2.1 : ℝ) - (q.2.2 : ℝ))) *
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)) := by
    have h2 : ∀ d ∈ S_d,
        ((diffCoeffDeriv F r d) ^ 2 + (d : ℝ) ^ 2 * (diffCoeff F r d) ^ 2) =
        ∑ q ∈ (((F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)) ×ˢ
               ((F ×ˢ F).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d))),
          ((((q.1.1 + q.1.2 : ℕ) : ℝ) * ((q.2.1 + q.2.2 : ℕ) : ℝ) +
            ((q.1.1 : ℝ) - (q.1.2 : ℝ)) * ((q.2.1 : ℝ) - (q.2.2 : ℝ))) *
            r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)) := by
      intro d _
      unfold diffCoeffDeriv diffCoeff
      rw [sq_add_sq_sum]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun s hs => ?_
      simp only [mem_filter] at hp hs
      have hdp' : (p.1 : ℝ) - (p.2 : ℝ) = (d : ℝ) := by exact_mod_cast hp.2
      have hds' : (s.1 : ℝ) - (s.2 : ℝ) = (d : ℝ) := by exact_mod_cast hs.2
      have hdp : (d : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := hdp'.symm
      have hds : (d : ℝ) = (s.1 : ℝ) - (s.2 : ℝ) := hds'.symm
      have hd2 : (d : ℝ) ^ 2 =
          ((p.1 : ℝ) - (p.2 : ℝ)) * ((s.1 : ℝ) - (s.2 : ℝ)) := by
        nth_rewrite 1 [sq]
        nth_rewrite 1 [hdp]
        nth_rewrite 1 [hds]
        rfl
      have hpw : r ^ (p.1 + p.2) * r ^ (s.1 + s.2) =
          r ^ (p.1 + p.2 + s.1 + s.2) := by
        rw [← pow_add]
        rw [show p.1 + p.2 + (s.1 + s.2) = p.1 + p.2 + s.1 + s.2 by omega]
      rw [hd2]
      calc (((p.1 + p.2 : ℕ) : ℝ) * r ^ (p.1 + p.2)) *
              (((s.1 + s.2 : ℕ) : ℝ) * r ^ (s.1 + s.2)) +
            (((p.1 : ℝ) - (p.2 : ℝ)) * ((s.1 : ℝ) - (s.2 : ℝ))) *
              (r ^ (p.1 + p.2) * r ^ (s.1 + s.2))
          = (((p.1 + p.2 : ℕ) : ℝ) * ((s.1 + s.2 : ℕ) : ℝ) +
              ((p.1 : ℝ) - (p.2 : ℝ)) * ((s.1 : ℝ) - (s.2 : ℝ))) *
              (r ^ (p.1 + p.2) * r ^ (s.1 + s.2)) := by ring
        _ = (((p.1 + p.2 : ℕ) : ℝ) * ((s.1 + s.2 : ℕ) : ℝ) +
              ((p.1 : ℝ) - (p.2 : ℝ)) * ((s.1 : ℝ) - (s.2 : ℝ))) *
              r ^ (p.1 + p.2 + s.1 + s.2) := by
          rw [hpw]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_biUnion]
    · congr 1; ext q
      simp only [D, mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨d, _, ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩⟩; exact ⟨⟨h1, h2⟩, heq1.trans heq2.symm⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨(q.1.1 : ℤ) - (q.1.2 : ℤ), hSd _ h1.1 _ h1.2, ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [mem_product, mem_filter] at hq₁ hq₂
      exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  rw [hLHS, hRHS]
  -- Symmetrize `Q` by the involution `((a,b),(c,e)) ↦ ((a,b),(e,c))`
  let f₁ : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun q =>
    (((q.1.1 : ℝ) + (q.2.1 : ℝ)) * ((q.1.2 : ℝ) + (q.2.2 : ℝ)) +
      ((q.1.1 : ℝ) - (q.2.1 : ℝ)) * ((q.2.2 : ℝ) - (q.1.2 : ℝ))) *
    r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)
  let f₂ : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun q =>
    (((q.1.1 : ℝ) + (q.2.2 : ℝ)) * ((q.1.2 : ℝ) + (q.2.1 : ℝ)) +
      ((q.1.1 : ℝ) - (q.2.2 : ℝ)) * ((q.2.1 : ℝ) - (q.1.2 : ℝ))) *
    r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)
  have hsym : ∑ q ∈ Q, f₁ q = ∑ q ∈ Q, f₂ q := by
    refine Finset.sum_bij (fun q _ => (q.1, (q.2.2, q.2.1))) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Q, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, ⟨hq.1.2.2, hq.1.2.1⟩⟩, by omega⟩
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, e₁⟩⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, e₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro q hq
      simp only [Q, mem_filter, mem_product] at hq
      refine ⟨(q.1, (q.2.2, q.2.1)), ?_, rfl⟩
      simp only [Q, mem_filter, mem_product]
      exact ⟨⟨hq.1.1, ⟨hq.1.2.2, hq.1.2.1⟩⟩, by omega⟩
    · intro q _
      dsimp only [f₁, f₂]
      congr 2; omega
  have h2LHS : 2 * ∑ q ∈ Q, (((q.1.1 + q.1.2 : ℕ) : ℝ) ^ 2) * r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2) =
      ∑ q ∈ Q, f₁ q + ∑ q ∈ Q, f₂ q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp only [Q, mem_filter] at hq
    have heqR : (q.1.1 : ℝ) + (q.1.2 : ℝ) = (q.2.1 : ℝ) + (q.2.2 : ℝ) := by exact_mod_cast hq.2
    have halg := quadruple_dirichlet_algebra heqR
    dsimp only [f₁, f₂]
    push_cast
    linear_combination halg * r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)
  have hQ_eq_D : ∑ q ∈ Q, f₁ q =
      ∑ q ∈ D,
        ((((q.1.1 + q.1.2 : ℕ) : ℝ) * ((q.2.1 + q.2.2 : ℕ) : ℝ) +
          ((q.1.1 : ℝ) - (q.1.2 : ℝ)) * ((q.2.1 : ℝ) - (q.2.2 : ℝ))) *
          r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)) := by
    have hmap := sum_quadruples_eq_diff F (fun t =>
      (((t.1 : ℝ) + (t.2.2.1 : ℝ)) * ((t.2.1 : ℝ) + (t.2.2.2 : ℝ)) +
        ((t.1 : ℝ) - (t.2.2.1 : ℝ)) * ((t.2.2.2 : ℝ) - (t.2.1 : ℝ))) *
      r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2))
    have hleft : ∑ q ∈ Q, f₁ q =
        ∑ q ∈ Q, (fun t : ℕ × ℕ × ℕ × ℕ =>
          (((t.1 : ℝ) + (t.2.2.1 : ℝ)) * ((t.2.1 : ℝ) + (t.2.2.2 : ℝ)) +
            ((t.1 : ℝ) - (t.2.2.1 : ℝ)) * ((t.2.2.2 : ℝ) - (t.2.1 : ℝ))) *
          r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2)) (q.1.1, q.1.2, q.2.1, q.2.2) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [f₁]
    have hright : ∑ q ∈ D, (fun t : ℕ × ℕ × ℕ × ℕ =>
          (((t.1 : ℝ) + (t.2.2.1 : ℝ)) * ((t.2.1 : ℝ) + (t.2.2.2 : ℝ)) +
            ((t.1 : ℝ) - (t.2.2.1 : ℝ)) * ((t.2.2.2 : ℝ) - (t.2.1 : ℝ))) *
          r ^ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2)) (q.1.1, q.2.2, q.1.2, q.2.1)
        = ∑ q ∈ D,
          ((((q.1.1 + q.1.2 : ℕ) : ℝ) * ((q.2.1 + q.2.2 : ℕ) : ℝ) +
            ((q.1.1 : ℝ) - (q.1.2 : ℝ)) * ((q.2.1 : ℝ) - (q.2.2 : ℝ))) *
            r ^ (q.1.1 + q.1.2 + q.2.1 + q.2.2)) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      have hexp : q.1.1 + q.2.2 + q.1.2 + q.2.1 = q.1.1 + q.1.2 + q.2.1 + q.2.2 := by omega
      dsimp only
      rw [hexp]
      push_cast
      ring
    exact hleft.trans (hmap.trans hright)
  linarith [h2LHS, hsym, hQ_eq_D]

/-- Elementary growth bound: `|F|^2 = ∑_{n ≤ 2N} r_F(n)`. -/
lemma card_sq_eq_sum_repCount (F : Finset ℕ) (S_n : Finset ℕ)
    (hSn : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ S_n) :
    F.card ^ 2 = ∑ n ∈ S_n, repCount F n := by
  unfold repCount
  rw [← Finset.card_biUnion]
  · have hEq : S_n.biUnion (fun n => (F ×ˢ F).filter (fun p => p.1 + p.2 = n)) = F ×ˢ F := by
      ext p; simp only [mem_biUnion, mem_filter, mem_product]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp; exact ⟨p.1 + p.2, hSn p.1 hp.1 p.2 hp.2, hp, rfl⟩
    rw [hEq, Finset.card_product, sq]
  · intro n₁ _ n₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)

/-- Pointwise polynomial identities for `r_A(n)` (Theorems A, B and C). -/
lemma poly_K5 {r : ℕ} (hr : r = 0 ∨ r = 2 ∨ r = 4) :
    (r : ℝ) ^ 2 = 6 * (r : ℝ) - 8 + 8 * (if r = 0 then (1 : ℝ) else 0) := by
  rcases hr with rfl | rfl | rfl <;> norm_num

lemma poly_K7 {r : ℕ} (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6) :
    (r : ℝ) ^ 2 ≤ 8 * (r : ℝ) - 12 + 12 * (if r = 0 then (1 : ℝ) else 0) := by
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

lemma poly_K9 {r : ℕ} (hr : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8) :
    (r : ℝ) ^ 2 = 10 * (r : ℝ) - 16 - 8 * (if r = 4 ∨ r = 6 then (1 : ℝ) else 0) := by
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

end Erdos28
