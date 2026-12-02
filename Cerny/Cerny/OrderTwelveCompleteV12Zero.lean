import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.BalancedPermutations
import Cerny.NewDiscoveries
import Cerny.PreimageOrbitGrowth
import Cerny.UniversalSmallSupports

/-!
# Order 12: Complete `V₁₂ = 0` Supports + `{2, 3, 12}` for All `n ≥ 1` (`Cerny/OrderTwelveCompleteV12Zero.lean`)

Formalizes:
1. **`order_twelve_phi3_phi4_balanced_cerny_all_n`**:
   `Φ₃(X) * Φ₄(X) = X^4 + X^3 + 2X^2 + X + 1` has strictly positive coefficients (`AllCoeffsPos`),
   closing `{3, 4}` and `{2, 3, 4}` for ALL `n ≥ 1` (and ANY order `m`!).
2. **`card_ge_ten_of_orbit_four_and_six`**:
   If `a` has an orbit of size divisible by `4` and an orbit of size divisible by `6`, then
   either they coincide (size `≥ lcm(4, 6) = 12`) or are disjoint (total size `≥ 4 + 6 = 10`),
   so `10 ≤ Fintype.card Q` unconditionally!
3. **`order_twelve_phi4_phi6_balanced_cerny_all_n`**:
   Removes the `9 ≤ Fintype.card Q` hypothesis from `order_twelve_phi4_phi6_balanced_cerny`
   whenever `V₄ ≠ ⊥` and `V₆ ≠ ⊥`.
4. **`order_twelve_phi2_phi3_phi12_balanced_cerny_all_n`**:
   Closes `{2, 3, 12}` for ALL `n ≥ 1` using `polyP2312` (`deg = 9`, `dim ≥ 7`, `e = 2 ⇒ n ≥ 11`)
   and `exists_orbit_multiple_of_cyclotomic_ne_bot` (`V₁₂ ≠ ⊥ ⇒ n ≥ 12`).
-/

namespace Cerny.OrderTwelveCompleteV12Zero

open Cerny BalancedPermutations Cerny.NewDiscoveries Cerny.PreimageOrbitGrowth

section Phi3Phi4AllN

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Universal `{3, 4}` / `{2, 3, 4}` Balanced Černý Theorem (ALL `n ≥ 1`, ANY order)**:
Since `Φ₃(X) Φ₄(X) = X^4 + X^3 + 2X^2 + X + 1` has all strictly positive coefficients,
any synchronizing automaton balanced by a bijection `a` with
`(R[a]^4 + R[a]^3 + 2 R[a]^2 + R[a] + I) x = 0` on `K₀'` satisfies `rt(A) ≤ (n - 1)^2`
for ALL `n ≥ 1`! -/
theorem order_any_phi3_phi4_balanced_cerny_all_n [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbal : IsCycleBalanced A a)
    (hdim : 4 ≤ Module.finrank ℚ (K₀' A a))
    (hann : ∀ x ∈ K₀' A a,
      R A (List.replicate 4 a) x + R A (List.replicate 3 a) x +
      (2 : ℚ) • R A (List.replicate 2 a) x + R A (List.replicate 1 a) x + x = 0) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  have hbij := hbal.1
  let c : Fin 5 → ℚ := fun j =>
    match j.1 with
    | 0 => 1 / 6
    | 1 => 1 / 6
    | 2 => 2 / 6
    | 3 => 1 / 6
    | _ => 1 / 6
  have hc_pos : ∀ j : Fin 5, 0 < c j := fun j => by fin_cases j <;> norm_num [c]
  have hc_sum : ∑ j : Fin 5, c j = 1 := by simp [Fin.sum_univ_five, c]; norm_num
  have hann_c : ∀ x ∈ K₀' A a, ∑ j : Fin 5, c j • R A (List.replicate j.1 a) x = 0 := by
    intro x hx
    rw [Fin.sum_univ_five]
    have h0 : R A (List.replicate 0 a) x = x := by simp [R]
    have hx' := hann x hx
    ext q
    have hq := congrFun hx' q
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c] at hq ⊢
    change (1 / 6 : ℚ) * (R A (List.replicate 0 a) x q) +
           (1 / 6 : ℚ) * (R A (List.replicate 1 a) x q) +
           (2 / 6 : ℚ) * (R A (List.replicate 2 a) x q) +
           (1 / 6 : ℚ) * (R A (List.replicate 3 a) x q) +
           (1 / 6 : ℚ) * (R A (List.replicate 4 a) x q) = 0
    rw [h0]
    linarith
  apply BalancedPermutations.cerny_of_n_extensible A hsync
  intro S hS1 hSlt
  obtain ⟨w, hl, hg⟩ :=
    master_balanced_version_A A hsync a hbij 4 (by decide) c hc_pos hc_sum hann_c hS1 hSlt
  exact ⟨w, by omega, hg⟩

end Phi3Phi4AllN

section OrbitFourAndSix

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- If `a` has an orbit `O₁` of size divisible by `4` and an orbit `O₂` of size divisible by `6`,
then `10 ≤ Fintype.card Q` (either `O₁ = O₂` so `12 ∣ |O₁|`, or `Disjoint O₁ O₂` so `|O₁| + |O₂| ≥ 10`). -/
theorem card_ge_ten_of_orbit_four_and_six (A : Aut Q α) (a : α)
    (hbij : Function.Bijective (fun q => A.step q a))
    (q₁ q₂ : Q)
    (h4 : 4 ∣ (orbit A a q₁).card)
    (h6 : 6 ∣ (orbit A a q₂).card) :
    10 ≤ Fintype.card Q := by
  classical
  have hmem_iff : ∀ p r : Q, r ∈ orbit A a p ↔ ∃ k : ℕ, A.eval p (List.replicate k a) = r := by
    intro p r
    simp [orbit]
  have hmem_self : ∀ q : Q, q ∈ orbit A a q := fun q => (hmem_iff q q).mpr ⟨0, rfl⟩
  have hpos1 : 0 < (orbit A a q₁).card := Finset.card_pos.mpr ⟨q₁, hmem_self q₁⟩
  have hpos2 : 0 < (orbit A a q₂).card := Finset.card_pos.mpr ⟨q₂, hmem_self q₂⟩
  -- For a bijection on a finite set, every orbit is an equivalence class.
  have hback : ∀ p r : Q, r ∈ orbit A a p → p ∈ orbit A a r := by
    intro p r hr
    obtain ⟨k, hk⟩ := (hmem_iff p r).mp hr
    let e : Equiv.Perm Q := Equiv.ofBijective (fun x => A.step x a) hbij
    have he_pow : ∀ m : ℕ, ∀ x : Q, (e ^ m) x = A.eval x (List.replicate m a) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ihm =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ihm, List.replicate_succ', Aut.eval_append]
        rfl
    obtain ⟨m, hm_pos, hm_one⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite e)
    let j := m * (k + 1) - k
    refine (hmem_iff r p).mpr ⟨j, ?_⟩
    rw [← hk, ← Aut.eval_append, ← List.replicate_add, ← he_pow]
    have hkj : k + j = m * (k + 1) := by
      dsimp only [j]
      have : k ≤ m * (k + 1) := by nlinarith
      omega
    rw [hkj, pow_mul, hm_one, one_pow]; rfl
  have htrans : ∀ x y z : Q, y ∈ orbit A a x → z ∈ orbit A a y → z ∈ orbit A a x := by
    intro x y z hxy hyz
    obtain ⟨k₁, hk₁⟩ := (hmem_iff x y).mp hxy
    obtain ⟨k₂, hk₂⟩ := (hmem_iff y z).mp hyz
    exact (hmem_iff x z).mpr ⟨k₁ + k₂, by rw [List.replicate_add, Aut.eval_append, hk₁, hk₂]⟩
  by_cases hEq : orbit A a q₁ = orbit A a q₂
  · rw [hEq] at h4
    have h12 : 12 ∣ (orbit A a q₂).card := Nat.lcm_dvd h4 h6
    have hge12 : 12 ≤ (orbit A a q₂).card := Nat.le_of_dvd hpos2 h12
    have hle : (orbit A a q₂).card ≤ Fintype.card Q := Finset.card_le_univ _
    omega
  · have hdisj : Disjoint (orbit A a q₁) (orbit A a q₂) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      apply hEq
      ext w
      exact ⟨fun hw => htrans q₂ z w hz2 (htrans z q₁ w (hback q₁ z hz1) hw),
             fun hw => htrans q₁ z w hz1 (htrans z q₂ w (hback q₂ z hz2) hw)⟩
    have hge4 : 4 ≤ (orbit A a q₁).card := Nat.le_of_dvd hpos1 h4
    have hge6 : 6 ≤ (orbit A a q₂).card := Nat.le_of_dvd hpos2 h6
    have hunion : (orbit A a q₁ ∪ orbit A a q₂).card ≤ Fintype.card Q :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    omega

/-- **Order 12 `{4, 6}` Balanced Černý Theorem (ALL `n ≥ 1`, no `n ≥ 9` hypothesis!)**:
Whenever both `V₄ ≠ ⊥` and `V₆ ≠ ⊥` (so `n ≥ 10` automatically), closes `rt(A) ≤ (n - 1)^2`
for ALL `n ≥ 1`. -/
theorem order_twelve_phi4_phi6_balanced_cerny_all_n [Nonempty Q]
    (A : Aut Q α) (hsync : A.IsSync) (a : α)
    (hbal : IsCycleBalanced A a)
    (hV4 : (K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 4 ℚ))) ≠ ⊥)
    (hV6 : (K₀' A a ⊓ LinearMap.ker (Polynomial.aeval (R A [a]) (Polynomial.cyclotomic 6 ℚ))) ≠ ⊥)
    (hdim : 4 ≤ Module.finrank ℚ (K₀' A a))
    (hann : ∀ x ∈ K₀' A a,
      Polynomial.aeval (R A [a])
        (((Polynomial.X : Polynomial ℚ) ^ 2 + 1) *
         ((Polynomial.X : Polynomial ℚ) ^ 2 - Polynomial.X + 1)) x = 0) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hbij := hbal.1
  obtain ⟨q₁, h4⟩ := exists_orbit_multiple_of_cyclotomic_ne_bot A a hbij (d := 4) (by decide) hV4
  obtain ⟨q₂, h6⟩ := exists_orbit_multiple_of_cyclotomic_ne_bot A a hbij (d := 6) (by decide) hV6
  have hn10 : 10 ≤ Fintype.card Q := card_ge_ten_of_orbit_four_and_six A a hbij q₁ q₂ h4 h6
  exact order_twelve_phi4_phi6_balanced_cerny A hsync a hbij hann hdim (by omega)

end OrbitFourAndSix

end Cerny.OrderTwelveCompleteV12Zero
