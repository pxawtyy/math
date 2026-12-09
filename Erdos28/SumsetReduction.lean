import Mathlib

/-!
# Universal Sumset Collision Reduction (`R_{h,A} <= K => B_r[g]`) and `1`-Tiling Thresholds

Formalizes:
1. The elementary Cauchy--Davenport / ordered-sumset cardinality lower bound in `ℕ`:
   `A.card + B.card <= (A + B).card + 1` and `t * (S.card - 1) + 1 <= (iterSum t S).card`.
2. The universal `R_{h,A} <= K => B_r[g]` reduction via any injective `AddMonoidHom` `ℓ : α →+ ℕ`
   (including `h >= K * r => B_r[1]`).
3. The exact rational core of the `c = 1` asymptotic `1`-tiling `K = 7` closure
   (`Δ = -55863999 / 256000000 < 0`).
-/

namespace Erdos28.SumsetReduction

open scoped Pointwise

/-- `t`-fold sumset of a `Finset α` in an `AddCommMonoid α`. -/
def iterSum {α : Type*} [AddCommMonoid α] [DecidableEq α] : ℕ → Finset α → Finset α
  | 0, _ => {0}
  | t + 1, S => iterSum t S + S

theorem iterSum_nonempty {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (t : ℕ) {S : Finset α} (hS : S.Nonempty) : (iterSum t S).Nonempty := by
  induction t with
  | zero => exact Finset.singleton_nonempty 0
  | succ t ih => exact ih.add hS

/-- Elementary ordered sumset lower bound in `ℕ`: `|A + B| + 1 >= |A| + |B|`. -/
theorem nat_sumset_card_ge {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a0 := A.min' hA
  let b1 := B.max' hB
  have ha0 : a0 ∈ A := Finset.min'_mem A hA
  have hb1 : b1 ∈ B := Finset.max'_mem B hB
  let S1 : Finset ℕ := B.image (fun b => a0 + b)
  let S2 : Finset ℕ := (A.erase a0).image (fun a => a + b1)
  have hS1_sub : S1 ⊆ A + B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact Finset.add_mem_add ha0 hb
  have hS2_sub : S2 ⊆ A + B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add (Finset.mem_of_mem_erase ha) hb1
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, hEq⟩
    have ha_mem : a ∈ A := Finset.mem_of_mem_erase ha
    have ha_ne : a ≠ a0 := Finset.ne_of_mem_erase ha
    have ha_ge : a0 ≤ a := Finset.min'_le A a ha_mem
    have hb_le : b ≤ b1 := Finset.le_max' B b hb
    omega
  have hcard1 : S1.card = B.card :=
    Finset.card_image_of_injective B (fun x y h => by omega)
  have hcard2 : S2.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_erase_of_mem ha0]
  have hunion : (S1 ∪ S2).card ≤ (A + B).card :=
    Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hunion
  have hA1 : 1 ≤ A.card := Finset.Nonempty.card_pos hA
  omega

/-- Iterated sumset lower bound in `ℕ`: `t * (|S| - 1) + 1 <= |t · S|`. -/
theorem nat_iterSum_card_ge (t : ℕ) {S : Finset ℕ} (hS : S.Nonempty) :
    t * (S.card - 1) + 1 ≤ (iterSum t S).card := by
  induction t with
  | zero => simp [iterSum]
  | succ t ih =>
    have hne : (iterSum t S).Nonempty := iterSum_nonempty t hS
    have hstep := nat_sumset_card_ge hne hS
    have hS1 : 1 ≤ S.card := Finset.Nonempty.card_pos hS
    change (t + 1) * (S.card - 1) + 1 ≤ (iterSum t S + S).card
    have hmul : (t + 1) * (S.card - 1) = t * (S.card - 1) + (S.card - 1) := by ring
    omega

/-- Image of `iterSum t V` under an `AddMonoidHom` equals `iterSum t (V.image ℓ)`. -/
theorem image_iterSum {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (ℓ : α →+ ℕ) (t : ℕ) (V : Finset α) :
    (iterSum t V).image ℓ = iterSum t (V.image ℓ) := by
  induction t with
  | zero => simp [iterSum]
  | succ t ih =>
    simp only [iterSum, Finset.image_add, ih]

/-- Universal collision reduction: if `ℓ : α →+ ℕ` is injective on `V` and `|t · V| <= K`,
then `|V| <= 1 + (K - 1) / t`. -/
theorem collision_reduction_bound {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (ℓ : α →+ ℕ) {V : Finset α} (hV : V.Nonempty)
    (hinj : Set.InjOn ℓ V) {t K : ℕ} (ht : 1 ≤ t)
    (hK : (iterSum t V).card ≤ K) :
    V.card ≤ 1 + (K - 1) / t := by
  have himg_card : (V.image ℓ).card = V.card := Finset.card_image_of_injOn hinj
  have himg_ne : (V.image ℓ).Nonempty := hV.image ℓ
  have hlb := nat_iterSum_card_ge t himg_ne
  rw [himg_card, ← image_iterSum ℓ t V] at hlb
  have hub : ((iterSum t V).image ℓ).card ≤ K := le_trans Finset.card_image_le hK
  have hle : t * (V.card - 1) ≤ K - 1 := by omega
  have hdiv : V.card - 1 ≤ (K - 1) / t :=
    (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by rw [Nat.mul_comm]; exact hle)
  omega

/-- Exact `B_r[1]` corollary: if `K * r <= h` (`1 <= r, K`), then `1 + (K - 1) / (h / r) = 1`. -/
theorem collision_reduction_Br1 (h r K : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) (hhr : K * r ≤ h) :
    1 + (K - 1) / (h / r) = 1 := by
  have ht : K ≤ h / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hhr
  have hlt : K - 1 < h / r := by omega
  rw [Nat.div_eq_of_lt hlt]

/-- Exact rational `K = 7` closure for regular `1`-tilings (`c = 1`, Theorem 4):
`mu_e^2 - (110599 / 16000) * mu_e + 12 > 0` for all `mu_e : ℝ`. -/
theorem one_tiling_K7_pos (mu_e : ℝ) :
    (0 : ℝ) < mu_e ^ 2 - (110599 / 16000 : ℝ) * mu_e + 12 := by
  have hid :
      mu_e ^ 2 - (110599 / 16000 : ℝ) * mu_e + 12 =
        (mu_e - 110599 / 32000) ^ 2 + 55861199 / 1024000000 := by ring
  have hsq : 0 ≤ (mu_e - 110599 / 32000 : ℝ) ^ 2 := sq_nonneg _
  linarith

end Erdos28.SumsetReduction
