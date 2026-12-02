import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Cerny.Defs
import Cerny.NonStarCutGraph

/-!
# NO-STAR Theorem via Infinite Descent on Cut-Graph Partitions (`Cerny/NoStar.lean`)

Formalizes the complete NO-STAR theorem (Case A + Case B via infinite descent on the
nested partition chain `P m₀ ≻ P (m₀ - 1) ≻ ... ≻ P r`) for all `r ≥ 3`, all `n ≥ 2r + 2`,
all block sizes `|B₁|, |B₂|`, and arbitrary alphabets.

The core combinatorial engine `no_sink_star_of_partition_chain` is abstracted over a
`PartitionChainSetup`, so both pure sink-stars and pure source-stars are eliminated
without duplicating a single line of proof.
-/

namespace Cerny.NoStar

open Cerny

/-- A family `P : Finset (Finset Q)` is a partition of `Finset.univ` into nonempty pairwise
disjoint blocks. -/
structure IsPartition {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Finset (Finset Q)) : Prop where
  nonempty : ∀ B ∈ P, B.Nonempty
  disjoint : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂
  cover : ∀ q : Q, ∃ B ∈ P, q ∈ B

lemma IsPartition.unique_block {Q : Type*} [Fintype Q] [DecidableEq Q] {P : Finset (Finset Q)}
    (hP : IsPartition P) {B₁ B₂ : Finset Q} (h₁ : B₁ ∈ P) (h₂ : B₂ ∈ P)
    {q : Q} (hq₁ : q ∈ B₁) (hq₂ : q ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.disjoint B₁ h₁ B₂ h₂ hne) hq₁ hq₂

/-- Abstract setup capturing the nested cut-graph partition chain `P m₀ ≻ ... ≻ P r`
and edge-propagation into a digraph `H` on the atoms `P m₀`. -/
structure PartitionChainSetup {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Aut Q α) where
  r : ℕ
  m₀ : ℕ
  hr : 3 ≤ r
  hm₀ : r + 1 ≤ m₀
  hSC : A.StronglyConnected
  P : ℕ → Finset (Finset Q)
  hpart : ∀ ℓ, r ≤ ℓ → ℓ ≤ m₀ → IsPartition (P ℓ)
  /-- At each step `ℓ - 1 → ℓ`, exactly one block `X ∈ P ℓ` splits into `B₁ ∪ B₂` in `P (ℓ - 1)`,
  and every other block of `P ℓ` remains unchanged in `P (ℓ - 1)`. -/
  hsplit : ∀ ℓ, r + 1 ≤ ℓ → ℓ ≤ m₀ →
    ∃ X ∈ P ℓ, ∃ B₁ ∈ P (ℓ - 1), ∃ B₂ ∈ P (ℓ - 1),
      B₁ ≠ B₂ ∧ X = B₁ ∪ B₂ ∧
      (∀ Z ∈ P ℓ, Z ≠ X → Z ∈ P (ℓ - 1)) ∧
      (∀ Z ∈ P (ℓ - 1), Z ≠ B₁ → Z ≠ B₂ → Z ∈ P ℓ)
  /-- Every letter `σ` maps each block of `P (ℓ - 1)` into a single block of `P ℓ`. -/
  hmap : ∀ ℓ, r + 1 ≤ ℓ → ℓ ≤ m₀ → ∀ σ : α, ∀ B ∈ P (ℓ - 1),
    ∃ C ∈ P ℓ, B.image (fun q => A.step q σ) ⊆ C
  /-- Every block of `P ℓ` (`r ≤ ℓ ≤ m₀`) is preimage-balanced under every letter `σ`. -/
  hbal : ∀ ℓ, r ≤ ℓ → ℓ ≤ m₀ → ∀ σ : α, ∀ X ∈ P ℓ,
    (A.preimage X [σ]).card = X.card
  /-- At the bottom level `P r`, no block is invariant under all letters (every singleton moves
  by strong connectivity, and every antipodal pair moves under `a`). -/
  hPr_move : ∀ Y ∈ P r, ∃ σ : α, Disjoint (Y.image (fun q => A.step q σ)) Y
  /-- The digraph `H` on `P m₀` and its short-word subgraph `H_short`. -/
  H : Finset Q → Finset Q → Prop
  H_short : Finset Q → Finset Q → Prop
  /-- Short-word edges have a witness pair `(u, v) ∈ U × V` that propagates by one letter into `H`. -/
  hshort_prop : ∀ U V : Finset Q, U ∈ P m₀ → V ∈ P m₀ → H_short U V →
    ∃ u ∈ U, ∃ v ∈ V, ∀ U' V' : Finset Q, ∀ σ : α,
      U' ∈ P m₀ → V' ∈ P m₀ → A.step u σ ∈ U' → A.step v σ ∈ V' → U' ≠ V' → H U' V'
  /-- For any candidate sink-star center `A_* ∈ P m₀`, `H_short` has at least two distinct
  leaves pointing into `A_*`. -/
  hshort_two_leaves : ∀ Astar ∈ P m₀,
    (∀ U V, U ∈ P m₀ → V ∈ P m₀ → H U V → V = Astar) →
    ∃ L₁ ∈ P m₀, ∃ L₂ ∈ P m₀, L₁ ≠ Astar ∧ L₂ ≠ Astar ∧ L₁ ≠ L₂ ∧
      H_short L₁ Astar ∧ H_short L₂ Astar
  /-- Merging edge `edge k = (u_k, v_k)` at level `m₀ - k + 1` (`1 ≤ k ≤ m₀ - r`),
  connecting the two blocks of `P (m₀ - k)` that merge into `P (m₀ - k + 1)`. -/
  edge : ℕ → Q × Q
  hedge_connects : ∀ k, 1 ≤ k → k ≤ m₀ - r →
    ∀ X ∈ P (m₀ - k + 1), ∀ B₁ ∈ P (m₀ - k), ∀ B₂ ∈ P (m₀ - k),
      B₁ ≠ B₂ → X = B₁ ∪ B₂ →
      ((edge k).1 ∈ B₁ ∧ (edge k).2 ∈ B₂) ∨ ((edge k).1 ∈ B₂ ∧ (edge k).2 ∈ B₁)
  /-- Edge propagation: applying any word `w` of length `≤ r + k - 1` to `edge k` yields
  an edge in `H` whenever the endpoints land in distinct atoms of `P m₀`. -/
  hprop : ∀ k, 1 ≤ k → k ≤ m₀ - r → ∀ w : List α, w.length ≤ r + k - 1 →
    ∀ U ∈ P m₀, ∀ V ∈ P m₀,
      A.eval (edge k).1 w ∈ U → A.eval (edge k).2 w ∈ V → U ≠ V → H U V

section DescentProof

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Aut Q α}

/-- Image of a block `B ∈ P (ℓ - 1)` under a letter `σ` lies in a unique block of `P ℓ`. -/
private lemma exists_unique_target (S : PartitionChainSetup A) {ℓ : ℕ}
    (hℓ1 : S.r + 1 ≤ ℓ) (hℓ2 : ℓ ≤ S.m₀) (σ : α) {B : Finset Q} (hB : B ∈ S.P (ℓ - 1)) :
    ∃! C, C ∈ S.P ℓ ∧ B.image (fun q => A.step q σ) ⊆ C := by
  obtain ⟨C, hC, hsub⟩ := S.hmap ℓ hℓ1 hℓ2 σ B hB
  refine ⟨C, ⟨hC, hsub⟩, ?_⟩
  rintro C' ⟨hC', hsub'⟩
  obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B hB
  have h1 : A.step q σ ∈ C := hsub (Finset.mem_image_of_mem _ hq)
  have h2 : A.step q σ ∈ C' := hsub' (Finset.mem_image_of_mem _ hq)
  exact (S.hpart ℓ (by omega) hℓ2).unique_block hC' hC h2 h1

/-- If `B.image (· · σ) ⊆ C` with `C ∈ P ℓ`, then `B ⊆ A.preimage C [σ]`. -/
private lemma subset_preimage_of_image_subset {B C : Finset Q} {σ : α}
    (h : B.image (fun q => A.step q σ) ⊆ C) : B ⊆ A.preimage C [σ] := by
  intro q hq
  rw [Aut.mem_preimage, Aut.eval_singleton]
  exact h (Finset.mem_image_of_mem _ hq)

/-- If `q ∈ B ∈ P (ℓ - 1)` and `A.step q σ ∈ C ∈ P ℓ`, then `B.image (· · σ) ⊆ C`. -/
private lemma image_subset_of_mem_step (S : PartitionChainSetup A) {ℓ : ℕ}
    (hℓ1 : S.r + 1 ≤ ℓ) (hℓ2 : ℓ ≤ S.m₀) (σ : α)
    {B C : Finset Q} (hB : B ∈ S.P (ℓ - 1)) (hC : C ∈ S.P ℓ)
    {q : Q} (hqB : q ∈ B) (hqC : A.step q σ ∈ C) :
    B.image (fun p => A.step p σ) ⊆ C := by
  obtain ⟨C', hC', hsub'⟩ := S.hmap ℓ hℓ1 hℓ2 σ B hB
  have h1 : A.step q σ ∈ C' := hsub' (Finset.mem_image_of_mem _ hqB)
  have heq : C' = C := (S.hpart ℓ (by omega) hℓ2).unique_block hC' hC h1 hqC
  exact heq ▸ hsub'

/-- For any `C ∈ P ℓ` (`r + 1 ≤ ℓ ≤ m₀`), `A.preimage C [σ]` is the disjoint union of all
blocks `B ∈ P (ℓ - 1)` that map into `C`, and there is at least one such `B`. -/
private lemma exists_preimage_block (S : PartitionChainSetup A) {ℓ : ℕ}
    (hℓ1 : S.r + 1 ≤ ℓ) (hℓ2 : ℓ ≤ S.m₀) (σ : α) {C : Finset Q} (hC : C ∈ S.P ℓ) :
    ∃ B ∈ S.P (ℓ - 1), B.image (fun q => A.step q σ) ⊆ C := by
  have hpos : 0 < (A.preimage C [σ]).card := by
    rw [S.hbal ℓ (by omega) hℓ2 σ C hC]
    exact ((S.hpart ℓ (by omega) hℓ2).nonempty C hC).card_pos
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  rw [Aut.mem_preimage, Aut.eval_singleton] at hq
  obtain ⟨B, hB, hqB⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).cover q
  exact ⟨B, hB, image_subset_of_mem_step S hℓ1 hℓ2 σ hB hC hqB hq⟩

/-- `|P (ℓ - 1)| = |P ℓ| + 1` for `r + 1 ≤ ℓ ≤ m₀`. -/
private lemma card_P_pred (S : PartitionChainSetup A) {ℓ : ℕ}
    (hℓ1 : S.r + 1 ≤ ℓ) (hℓ2 : ℓ ≤ S.m₀) :
    (S.P (ℓ - 1)).card = (S.P ℓ).card + 1 := by
  obtain ⟨X, hX, B₁, hB₁, B₂, hB₂, hne, hXeq, hkeep, hback⟩ := S.hsplit ℓ hℓ1 hℓ2
  have hB₁_not : B₁ ∉ S.P ℓ := by
    intro h
    have hdisj := (S.hpart ℓ (by omega) hℓ2).disjoint X hX B₁ h
    have hXne : X ≠ B₁ := by
      intro heq
      obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B₂ hB₂
      have hqB₁ : q ∈ B₁ := heq ▸ hXeq ▸ Finset.mem_union_right B₁ hq
      exact Finset.disjoint_left.mp
        ((S.hpart (ℓ - 1) (by omega) (by omega)).disjoint B₁ hB₁ B₂ hB₂ hne) hqB₁ hq
    obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B₁ hB₁
    exact Finset.disjoint_left.mp (hdisj hXne) (hXeq ▸ Finset.mem_union_left B₂ hq) hq
  have hB₂_not : B₂ ∉ S.P ℓ := by
    intro h
    have hdisj := (S.hpart ℓ (by omega) hℓ2).disjoint X hX B₂ h
    have hXne : X ≠ B₂ := by
      intro heq
      obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B₁ hB₁
      have hqB₂ : q ∈ B₂ := heq ▸ hXeq ▸ Finset.mem_union_left B₂ hq
      exact Finset.disjoint_left.mp
        ((S.hpart (ℓ - 1) (by omega) (by omega)).disjoint B₁ hB₁ B₂ hB₂ hne) hq hqB₂
    obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B₂ hB₂
    exact Finset.disjoint_left.mp (hdisj hXne) (hXeq ▸ Finset.mem_union_right B₁ hq) hq
  have hX_not : X ∉ S.P (ℓ - 1) := by
    intro h
    have hXne₁ : X ≠ B₁ := fun heq => hB₁_not (heq ▸ hX)
    obtain ⟨q, hq⟩ := (S.hpart (ℓ - 1) (by omega) (by omega)).nonempty B₁ hB₁
    exact Finset.disjoint_left.mp
      ((S.hpart (ℓ - 1) (by omega) (by omega)).disjoint X h B₁ hB₁ hXne₁)
      (hXeq ▸ Finset.mem_union_left B₂ hq) hq
  have heq : S.P (ℓ - 1) = insert B₁ (insert B₂ ((S.P ℓ).erase X)) := by
    ext Z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hZ
      by_cases h1 : Z = B₁
      · exact Or.inl h1
      · by_cases h2 : Z = B₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨fun hZX => hX_not (hZX ▸ hZ), hback Z hZ h1 h2⟩)
    · rintro (rfl | rfl | ⟨hneX, hZ⟩)
      · exact hB₁
      · exact hB₂
      · exact hkeep Z hZ hneX
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_erase_of_mem hX]
  · have hpos : 1 ≤ (S.P ℓ).card := Finset.card_pos.mpr ⟨X, hX⟩
    omega
  · simp only [Finset.mem_erase, not_and]; intro _; exact hB₂_not
  · simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨hne, fun _ => hB₁_not⟩

/-- A surjective map from a finite set of size `m + 1` to a set of size `m` cannot merge
two disjoint pairs OR three distinct elements into one. -/
private lemma not_three_same_of_surj_succ {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset β} {t : Finset γ} {f : β → γ}
    (hcard : s.card = t.card + 1)
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hsurj : ∀ y ∈ t, ∃ x ∈ s, f x = y)
    {a b c : β} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfab : f a = f b) (hfac : f a = f c) : False := by
  have hsub : t ⊆ (s.erase b |>.erase c).image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    by_cases hxb : x = b
    · subst hxb; exact Finset.mem_image.mpr ⟨a, by simp [hab, hac, ha], hfab⟩
    · by_cases hxc : x = c
      · subst hxc; exact Finset.mem_image.mpr ⟨a, by simp [hab, hac, ha], hfac⟩
      · exact Finset.mem_image.mpr ⟨x, by simp [hxb, hxc, hx], rfl⟩
  have hle : t.card ≤ ((s.erase b).erase c).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hge2 : 2 ≤ s.card := by
    calc 2 = ({a, b} : Finset β).card := (Finset.card_pair hab).symm
      _ ≤ s.card := Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hc⟩),
    Finset.card_erase_of_mem hb] at hle
  omega

private lemma not_two_disjoint_merges_of_surj_succ {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset β} {t : Finset γ} {f : β → γ}
    (hcard : s.card = t.card + 1)
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hsurj : ∀ y ∈ t, ∃ x ∈ s, f x = y)
    {a b c d : β} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hcd : c ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (had : a ≠ d)
    (hfab : f a = f b) (hfcd : f c = f d) : False := by
  have hsub : t ⊆ ((s.erase b).erase d).image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    by_cases hxb : x = b
    · subst hxb; exact Finset.mem_image.mpr ⟨a, by simp [hab, had, ha], hfab⟩
    · by_cases hxd : x = d
      · subst hxd; exact Finset.mem_image.mpr ⟨c, by simp [hbc.symm, hcd, hc], hfcd⟩
      · exact Finset.mem_image.mpr ⟨x, by simp [hxb, hxd, hx], rfl⟩
  have hle : t.card ≤ ((s.erase b).erase d).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hge2 : 2 ≤ s.card := by
    calc 2 = ({a, b} : Finset β).card := (Finset.card_pair hab).symm
      _ ≤ s.card := Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbd.symm, hd⟩),
    Finset.card_erase_of_mem hb] at hle
  omega

/-- Strong connectivity implies no proper nonempty subset of `Q` is closed under all letters. -/
private lemma exists_escape_letter {X : Finset Q} (hSC : A.StronglyConnected)
    (hne : X.Nonempty) (hproper : X ≠ Finset.univ) :
    ∃ q ∈ X, ∃ σ : α, A.step q σ ∉ X := by
  by_contra h
  push_neg at h
  obtain ⟨q₀, hq₀⟩ := hne
  have hex_out : ∃ q₁ : Q, q₁ ∉ X := by
    by_contra h1; push_neg at h1
    exact hproper (Finset.eq_univ_iff_forall.mpr h1)
  obtain ⟨q₁, hq₁⟩ := hex_out
  obtain ⟨w, hw⟩ := hSC q₀ q₁
  have hstay : ∀ (u : Q) (v : List α), u ∈ X → A.eval u v ∈ X := by
    intro u v
    induction v generalizing u with
    | nil => intro hu; exact hu
    | cons σ t ih =>
      intro hu
      exact ih (A.step u σ) (h u hu σ)
  exact hq₁ (hw ▸ hstay q₀ w hq₀)

/-- **Main Abstract NO-STAR Theorem (Sink-Star Case):**
Under `PartitionChainSetup A`, the digraph `H` on `P m₀` cannot be a pure sink-star. -/
theorem no_sink_star_of_partition_chain (S : PartitionChainSetup A) :
    ¬ ∃ Astar ∈ S.P S.m₀, ∀ U V, U ∈ S.P S.m₀ → V ∈ S.P S.m₀ → S.H U V → V = Astar := by
  classical
  have hr := S.hr
  have hm₀ := S.hm₀
  rintro ⟨Astar, hAstar, hsink⟩
  -- Let `Anew = B₁ ∪ B₂` be the unique block of `P m₀` that splits in `P (m₀ - 1)`
  obtain ⟨Anew, hAnew, B₁₀, hB₁₀, B₂₀, hB₂₀, hBne₀, hAnew_eq, hkeep₀, hback₀⟩ :=
    S.hsplit S.m₀ S.hm₀ (le_refl S.m₀)
  -- Two distinct leaves `L₁, L₂` in `H_short` pointing to `Astar`
  obtain ⟨L₁, hL₁, L₂, hL₂, hL₁ne, hL₂ne, hL₁₂ne, hL₁s, hL₂s⟩ :=
    S.hshort_two_leaves Astar hAstar hsink
  -- Induced map `f σ : Finset Q → Finset Q` from `P (m₀ - 1)` to `P m₀`
  let f (σ : α) (B : Finset Q) : Finset Q :=
    if hB : B ∈ S.P (S.m₀ - 1) then (S.hmap S.m₀ S.hm₀ (le_refl S.m₀) σ B hB).choose else ∅
  have hf_mem : ∀ σ B (hB : B ∈ S.P (S.m₀ - 1)), f σ B ∈ S.P S.m₀ := by
    intro σ B hB; simp only [f, dif_pos hB]
    exact (S.hmap S.m₀ S.hm₀ (le_refl S.m₀) σ B hB).choose_spec.1
  have hf_sub : ∀ σ B (hB : B ∈ S.P (S.m₀ - 1)), B.image (fun q => A.step q σ) ⊆ f σ B := by
    intro σ B hB; simp only [f, dif_pos hB]
    exact (S.hmap S.m₀ S.hm₀ (le_refl S.m₀) σ B hB).choose_spec.2
  have hf_surj : ∀ σ, ∀ C ∈ S.P S.m₀, ∃ B ∈ S.P (S.m₀ - 1), f σ B = C := by
    intro σ C hC
    obtain ⟨B, hB, hsub⟩ := exists_preimage_block S S.hm₀ (le_refl S.m₀) σ hC
    refine ⟨B, hB, ?_⟩
    obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty B hB
    exact (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block
      (hf_mem σ B hB) hC (hf_sub σ B hB (Finset.mem_image_of_mem _ hq))
      (hsub (Finset.mem_image_of_mem _ hq))
  have hcard_m0 : (S.P (S.m₀ - 1)).card = (S.P S.m₀).card + 1 :=
    card_P_pred S S.hm₀ (le_refl S.m₀)
  -- `Astar` is proper and nonempty
  have hAstar_ne_univ : Astar ≠ Finset.univ := by
    intro heq
    obtain ⟨q, hq⟩ := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).nonempty L₁ hL₁
    exact Finset.disjoint_left.mp
      ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₁ hL₁ Astar hAstar hL₁ne)
      hq (heq ▸ Finset.mem_univ q)
  have hAstar_nonempty : Astar.Nonempty :=
    (S.hpart S.m₀ (by omega) (le_refl S.m₀)).nonempty Astar hAstar
  -- **Case A:** `Astar ≠ Anew`
  by_cases hAB : Astar ≠ Anew
  · -- Then `Astar ∈ P (m₀ - 1)` as well, and `L₁, L₂` are in `P (m₀ - 1)` (Wait: one of `L₁, L₂`
    -- could equal `Anew`, in which case both `B₁₀, B₂₀ ⊆ Anew` still give a point in `Lᵢ`!)
    -- Actually, for any `σ : α`, we show `f σ Astar = Astar`:
    have hAstar_in_pred : Astar ∈ S.P (S.m₀ - 1) := hkeep₀ Astar hAstar hAB
    have hstay : ∀ σ : α, f σ Astar = Astar := by
      intro σ
      by_contra hne
      -- Both `L₁` and `L₂` must have a block in `P (m₀ - 1)` contained in them mapping to `f σ Astar`
      have hleaf_to : ∀ L ∈ S.P S.m₀, L ≠ Astar → S.H_short L Astar →
          ∃ B ∈ S.P (S.m₀ - 1), B ⊆ L ∧ f σ B = f σ Astar := by
        intro L hL hLne hLs
        obtain ⟨q, hq, qa, hqa, hprop_qa⟩ := S.hshort_prop L Astar hL hAstar hLs
        obtain ⟨B, hB, hqB⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).cover q
        have hBsubL : B ⊆ L := by
          by_cases h1 : B = B₁₀
          · subst h1
            have : Anew = L := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block hAnew hL
              (hAnew_eq ▸ Finset.mem_union_left B₂₀ hqB) hq
            exact this ▸ hAnew_eq ▸ Finset.subset_union_left
          · by_cases h2 : B = B₂₀
            · subst h2
              have : Anew = L := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block hAnew hL
                (hAnew_eq ▸ Finset.mem_union_right B₁₀ hqB) hq
              exact this ▸ hAnew_eq ▸ Finset.subset_union_right
            · have hBL : B = L := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block
                (hback₀ B hB h1 h2) hL hqB hq
              exact hBL ▸ Finset.Subset.refl L
        refine ⟨B, hB, hBsubL, ?_⟩
        by_contra hfne
        have hH := hprop_qa (f σ B) (f σ Astar) σ
          (hf_mem σ B hB) (hf_mem σ Astar hAstar_in_pred)
          (hf_sub σ B hB (Finset.mem_image_of_mem _ hqB))
          (hf_sub σ Astar hAstar_in_pred (Finset.mem_image_of_mem _ hqa)) hfne
        exact hne (hsink (f σ B) (f σ Astar) (hf_mem σ B hB) (hf_mem σ Astar hAstar_in_pred) hH)
      obtain ⟨BL₁, hBL₁, hBL₁sub, hBL₁f⟩ := hleaf_to L₁ hL₁ hL₁ne hL₁s
      obtain ⟨BL₂, hBL₂, hBL₂sub, hBL₂f⟩ := hleaf_to L₂ hL₂ hL₂ne hL₂s
      have hBL₁_ne_A : BL₁ ≠ Astar := by
        intro heq; obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty BL₁ hBL₁
        exact Finset.disjoint_left.mp
          ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₁ hL₁ Astar hAstar hL₁ne)
          (hBL₁sub hq) (heq ▸ hq)
      have hBL₂_ne_A : BL₂ ≠ Astar := by
        intro heq; obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty BL₂ hBL₂
        exact Finset.disjoint_left.mp
          ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₂ hL₂ Astar hAstar hL₂ne)
          (hBL₂sub hq) (heq ▸ hq)
      have hBL₁₂_ne : BL₁ ≠ BL₂ := by
        intro heq; obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty BL₁ hBL₁
        exact Finset.disjoint_left.mp
          ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₁ hL₁ L₂ hL₂ hL₁₂ne)
          (hBL₁sub hq) (hBL₂sub (heq ▸ hq))
      exact not_three_same_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
        hAstar_in_pred hBL₁ hBL₂ hBL₁_ne_A.symm hBL₂_ne_A.symm hBL₁₂_ne
        hBL₁f.symm hBL₂f.symm
    obtain ⟨q, hq, σ, hq_out⟩ := exists_escape_letter S.hSC hAstar_nonempty hAstar_ne_univ
    have hin : A.step q σ ∈ f σ Astar := hf_sub σ Astar hAstar_in_pred (Finset.mem_image_of_mem _ hq)
    rw [hstay σ] at hin
    exact hq_out hin
  -- **Case B:** `Astar = Anew = B₁₀ ∪ B₂₀`
  push_neg at hAB
  subst hAB
  -- Orient `(B₁, B₂)` so that `edge 1 = (u₁, v₁)` has `u₁ ∈ B₁` and `v₁ ∈ B₂`!
  have horient : ∃ B₁ B₂ : Finset Q,
      B₁ ∈ S.P (S.m₀ - 1) ∧ B₂ ∈ S.P (S.m₀ - 1) ∧ B₁ ≠ B₂ ∧ Astar = B₁ ∪ B₂ ∧
      (S.edge 1).1 ∈ B₁ ∧ (S.edge 1).2 ∈ B₂ := by
    have hconn1 := S.hedge_connects 1 (le_refl 1) (by omega) Astar (by convert hAstar using 2; omega)
      B₁₀ hB₁₀ B₂₀ hB₂₀ hBne₀ hAnew_eq
    rcases hconn1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨B₁₀, B₂₀, hB₁₀, hB₂₀, hBne₀, hAnew_eq, h1, h2⟩
    · exact ⟨B₂₀, B₁₀, hB₂₀, hB₁₀, hBne₀.symm, by rw [hAnew_eq, Finset.union_comm], h1, h2⟩
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂_ne, hAstar_eq, hu₁_mem, hv₁_mem⟩ := horient
  have hkeep : ∀ Z ∈ S.P S.m₀, Z ≠ Astar → Z ∈ S.P (S.m₀ - 1) := hkeep₀
  have hback : ∀ Z ∈ S.P (S.m₀ - 1), Z ≠ B₁ → Z ≠ B₂ → Z ∈ S.P S.m₀ := by
    intro Z hZ h1 h2
    have hdisj₁₂ : Disjoint B₁ B₂ :=
      (S.hpart (S.m₀ - 1) (by omega) (by omega)).disjoint B₁ hB₁ B₂ hB₂ hB₁₂_ne
    have hZnot1 : Z ≠ B₁₀ := by
      intro heq; subst heq
      obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty Z hZ
      have hqA : q ∈ Astar := hAnew_eq ▸ Finset.mem_union_left B₂₀ hq
      rw [hAstar_eq] at hqA
      rcases Finset.mem_union.mp hqA with hq1 | hq2
      · exact h1 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₁ hq hq1)
      · exact h2 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₂ hq hq2)
    have hZnot2 : Z ≠ B₂₀ := by
      intro heq; subst heq
      obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty Z hZ
      have hqA : q ∈ Astar := hAnew_eq ▸ Finset.mem_union_right B₁₀ hq
      rw [hAstar_eq] at hqA
      rcases Finset.mem_union.mp hqA with hq1 | hq2
      · exact h1 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₁ hq hq1)
      · exact h2 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₂ hq hq2)
    exact hback₀ Z hZ hZnot1 hZnot2
  -- **Step 0 (B0 / B2 classification):**
  -- For every letter `σ`, `f σ B₂ = Astar`!
  -- And either `f σ B₁ = Astar` (Type B0, bijective on leaves)
  -- or `f σ B₁ ≠ Astar` (Type B2, `B₁` is the unique preimage block of `f σ B₁`, and there is a
  -- unique leaf `L₀` with `f σ L₀ = Astar` and `L₀.card = B₁.card`).
  have hStep0_B2_to_Astar : ∀ σ : α, f σ B₂ = Astar := by
    intro σ
    by_contra hB2_ne
    -- First, `f σ B₁` cannot equal `Astar` (otherwise `edge 1 · σ` gives `Astar → f σ B₂ ≠ Astar`!)
    by_cases hB1_eq : f σ B₁ = Astar
    · have hH := S.hprop 1 (le_refl 1) (by omega) [σ] (by simp; omega)
        (f σ B₁) (hf_mem σ B₁ hB₁) (f σ B₂) (hf_mem σ B₂ hB₂)
        (by simpa [Aut.eval_singleton] using hf_sub σ B₁ hB₁ (Finset.mem_image_of_mem _ hu₁_mem))
        (by simpa [Aut.eval_singleton] using hf_sub σ B₂ hB₂ (Finset.mem_image_of_mem _ hv₁_mem))
        (by rw [hB1_eq]; exact Ne.symm hB2_ne)
      exact hB2_ne (hsink (f σ B₁) (f σ B₂) (hf_mem σ B₁ hB₁) (hf_mem σ B₂ hB₂) hH)
    · -- Both `f σ B₁ ≠ Astar` and `f σ B₂ ≠ Astar`!
      -- First, `f σ B₁ = f σ B₂` (otherwise `edge 1 · σ` gives an edge in `H` with head `f σ B₂ ≠ Astar`!)
      have hfB12 : f σ B₁ = f σ B₂ := by
        by_contra hne
        have hH := S.hprop 1 (le_refl 1) (by omega) [σ] (by simp; omega)
          (f σ B₁) (hf_mem σ B₁ hB₁) (f σ B₂) (hf_mem σ B₂ hB₂)
          (by simpa [Aut.eval_singleton] using hf_sub σ B₁ hB₁ (Finset.mem_image_of_mem _ hu₁_mem))
          (by simpa [Aut.eval_singleton] using hf_sub σ B₂ hB₂ (Finset.mem_image_of_mem _ hv₁_mem)) hne
        exact hB2_ne (hsink (f σ B₁) (f σ B₂) (hf_mem σ B₁ hB₁) (hf_mem σ B₂ hB₂) hH)
      have hL₁_in : L₁ ∈ S.P (S.m₀ - 1) := hkeep L₁ hL₁ hL₁ne
      have hL₂_in : L₂ ∈ S.P (S.m₀ - 1) := hkeep L₂ hL₂ hL₂ne
      -- Since `f σ B₁ = f σ B₂`, EVERY `v ∈ Astar = B₁ ∪ B₂` maps into `f σ B₁`, so `f σ Lᵢ = f σ B₁`!
      have hL_eq : ∀ L (hL : L ∈ S.P S.m₀) (hL_in : L ∈ S.P (S.m₀ - 1)),
          S.H_short L Astar → f σ L = f σ B₁ := by
        intro L hL hL_in hLs
        obtain ⟨qL, hqL, qa, hqa, hprop_qa⟩ := S.hshort_prop L Astar hL hAstar hLs
        have hqa_img : A.step qa σ ∈ f σ B₁ := by
          rw [hAstar_eq] at hqa
          rcases Finset.mem_union.mp hqa with hq1 | hq2
          · exact hf_sub σ B₁ hB₁ (Finset.mem_image_of_mem _ hq1)
          · rw [hfB12]; exact hf_sub σ B₂ hB₂ (Finset.mem_image_of_mem _ hq2)
        by_contra hne
        have hH := hprop_qa (f σ L) (f σ B₁) σ
          (hf_mem σ L hL_in) (hf_mem σ B₁ hB₁)
          (hf_sub σ L hL_in (Finset.mem_image_of_mem _ hqL)) hqa_img hne
        exact hB1_eq (hsink _ _ (hf_mem σ L hL_in) (hf_mem σ B₁ hB₁) hH)
      have hL1_1 := hL_eq L₁ hL₁ hL₁_in hL₁s
      have hL2_1 := hL_eq L₂ hL₂ hL₂_in hL₂s
      have hL₁_ne_B₁ : L₁ ≠ B₁ := by
        intro heq; obtain ⟨q, hq⟩ := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).nonempty L₁ hL₁
        exact Finset.disjoint_left.mp
          ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₁ hL₁ Astar hAstar hL₁ne)
          hq (hAstar_eq ▸ Finset.mem_union_left B₂ (heq ▸ hq))
      have hL₂_ne_B₁ : L₂ ≠ B₁ := by
        intro heq; obtain ⟨q, hq⟩ := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).nonempty L₂ hL₂
        exact Finset.disjoint_left.mp
          ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint L₂ hL₂ Astar hAstar hL₂ne)
          hq (hAstar_eq ▸ Finset.mem_union_left B₂ (heq ▸ hq))
      exact not_three_same_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
        hB₁ hL₁_in hL₂_in hL₁_ne_B₁.symm hL₂_ne_B₁.symm hL₁₂ne hL1_1.symm hL2_1.symm
  -- Type B0: if `f σ B₁ = Astar`, then no leaf maps to `Astar`
  have hB0_leaf : ∀ σ : α, f σ B₁ = Astar →
      ∀ L ∈ S.P (S.m₀ - 1), L ≠ B₁ → L ≠ B₂ → f σ L ≠ Astar := by
    intro σ hB1_eq L hL hLB1 hLB2 hLA
    exact not_three_same_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
      hB₁ hB₂ hL hB₁₂_ne hLB1.symm hLB2.symm
      (by rw [hB1_eq, hStep0_B2_to_Astar σ]) (by rw [hB1_eq, hLA])
  -- Type B2: if `f σ B₁ ≠ Astar`, then:
  -- (a) `B₁` is the UNIQUE block in `P (m₀ - 1)` mapping to `f σ B₁`
  -- (b) there is a UNIQUE leaf `L₀` mapping to `Astar`, and `L₀.card = B₁.card`
  have hB2_props : ∀ σ : α, f σ B₁ ≠ Astar →
      (∀ B ∈ S.P (S.m₀ - 1), f σ B = f σ B₁ → B = B₁) ∧
      (∀ L ∈ S.P (S.m₀ - 1), L ≠ B₁ → L ≠ B₂ → f σ L = Astar → L.card = B₁.card) := by
    intro σ hB2type
    have hdisj_B : Disjoint B₁ B₂ :=
      (S.hpart (S.m₀ - 1) (by omega) (by omega)).disjoint B₁ hB₁ B₂ hB₂ hB₁₂_ne
    have hAstar_card : Astar.card = B₁.card + B₂.card := by
      rw [hAstar_eq, Finset.card_union_of_disjoint hdisj_B]
    have hB1_pos : 0 < B₁.card := ((S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty B₁ hB₁).card_pos
    -- Since `|Astar · σ⁻¹| = |B₁| + |B₂| > |B₂|`, there exists some `L₀ ≠ B₂` in `P (m₀ - 1)` with `f σ L₀ = Astar`
    have hex_L0 : ∃ L₀ ∈ S.P (S.m₀ - 1), L₀ ≠ B₁ ∧ L₀ ≠ B₂ ∧ f σ L₀ = Astar := by
      have hlt : B₂.card < (A.preimage Astar [σ]).card := by
        rw [S.hbal S.m₀ (by omega) (le_refl S.m₀) σ Astar hAstar, hAstar_card]; omega
      have hnot_sub : ¬ A.preimage Astar [σ] ⊆ B₂ := fun h =>
        not_le.mpr hlt (Finset.card_le_card h)
      obtain ⟨q, hq_pre, hq_notB2⟩ := Finset.not_subset.mp hnot_sub
      rw [Aut.mem_preimage, Aut.eval_singleton] at hq_pre
      obtain ⟨L₀, hL₀, hqL₀⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).cover q
      have hfL₀ : f σ L₀ = Astar :=
        (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem σ L₀ hL₀) hAstar
          (hf_sub σ L₀ hL₀ (Finset.mem_image_of_mem _ hqL₀)) hq_pre
      have hL₀_ne_B2 : L₀ ≠ B₂ := fun h => hq_notB2 (h ▸ hqL₀)
      have hL₀_ne_B1 : L₀ ≠ B₁ := fun h => hB2type (h ▸ hfL₀)
      exact ⟨L₀, hL₀, hL₀_ne_B1, hL₀_ne_B2, hfL₀⟩
    obtain ⟨L₀, hL₀, hL₀_ne1, hL₀_ne2, hL₀_f⟩ := hex_L0
    -- `{B₂, L₀}` is the UNIQUE merged pair of `f σ`!
    constructor
    · intro B hB hfB
      by_contra hBne1
      have hBne2 : B ≠ B₂ := fun h => hB2type (by rw [← hfB, h, hStep0_B2_to_Astar σ])
      have hBneL0 : B ≠ L₀ := fun h => hB2type (by rw [← hfB, h, hL₀_f])
      exact not_two_disjoint_merges_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
        hB₁ hB hB₂ hL₀ (Ne.symm hBne1) hL₀_ne2.symm hBne2 hBneL0 hL₀_ne1.symm
        hfB.symm (by rw [hStep0_B2_to_Astar σ, hL₀_f])
    · intro L hL hLne1 hLne2 hLf
      -- `L` must equal `L₀` (otherwise `B₂, L₀, L` are 3 distinct blocks mapping to `Astar`)
      have hL_eq : L = L₀ := by
        by_contra hne
        exact not_three_same_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
          hB₂ hL₀ hL hL₀_ne2.symm hLne2.symm (Ne.symm hne)
          (by rw [hStep0_B2_to_Astar σ, hL₀_f]) (by rw [hStep0_B2_to_Astar σ, hLf])
      subst hL_eq
      -- `A.preimage Astar [σ] = B₂ ∪ L`!
      have hpre_eq : A.preimage Astar [σ] = B₂ ∪ L := by
        ext q
        simp only [Aut.mem_preimage, Aut.eval_singleton, Finset.mem_union]
        constructor
        · intro hq
          obtain ⟨Z, hZ, hqZ⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).cover q
          have hfZ : f σ Z = Astar :=
            (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem σ Z hZ) hAstar
              (hf_sub σ Z hZ (Finset.mem_image_of_mem _ hqZ)) hq
          by_cases hZ2 : Z = B₂
          · exact Or.inl (hZ2 ▸ hqZ)
          · by_cases hZL : Z = L
            · exact Or.inr (hZL ▸ hqZ)
            · exfalso
              exact not_three_same_of_surj_succ hcard_m0 (hf_mem σ) (hf_surj σ)
                hB₂ hL hZ hLne2.symm (Ne.symm hZ2) (Ne.symm hZL)
                (by rw [hStep0_B2_to_Astar σ, hLf]) (by rw [hStep0_B2_to_Astar σ, hfZ])
        · rintro (hq | hq)
          · have h1 := hf_sub σ B₂ hB₂ (Finset.mem_image_of_mem _ hq)
            rwa [hStep0_B2_to_Astar σ] at h1
          · have h1 := hf_sub σ L hL (Finset.mem_image_of_mem _ hq)
            rwa [hLf] at h1
      have hdisj_B2L : Disjoint B₂ L :=
        (S.hpart (S.m₀ - 1) (by omega) (by omega)).disjoint B₂ hB₂ L hL hLne2.symm
      have hbalA := S.hbal S.m₀ (by omega) (le_refl S.m₀) σ Astar hAstar
      rw [hpre_eq, Finset.card_union_of_disjoint hdisj_B2L, hAstar_card] at hbalA
      omega
  -- Existence of a Type B2 letter `σ₀` (otherwise `Astar` is closed under all letters!)
  have hex_σ0 : ∃ σ₀ : α, f σ₀ B₁ ≠ Astar := by
    by_contra h; push_neg at h
    obtain ⟨q, hq, σ, hq_out⟩ := exists_escape_letter S.hSC hAstar_nonempty hAstar_ne_univ
    rw [hAstar_eq] at hq
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · have h1 := hf_sub σ B₁ hB₁ (Finset.mem_image_of_mem _ hq1)
      rw [h σ] at h1; exact hq_out h1
    · have h1 := hf_sub σ B₂ hB₂ (Finset.mem_image_of_mem _ hq2)
      rw [hStep0_B2_to_Astar σ] at h1; exact hq_out h1
  obtain ⟨σ₀, hσ₀⟩ := hex_σ0
  -- Key property of `σ₀`: `A.step q σ₀ ∈ f σ₀ B₁ ↔ q ∈ B₁`!
  have hσ₀_iff : ∀ q : Q, A.step q σ₀ ∈ f σ₀ B₁ ↔ q ∈ B₁ := by
    intro q
    constructor
    · intro hq
      obtain ⟨B, hB, hqB⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).cover q
      have hfB : f σ₀ B = f σ₀ B₁ :=
        (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem σ₀ B hB) (hf_mem σ₀ B₁ hB₁)
          (hf_sub σ₀ B hB (Finset.mem_image_of_mem _ hqB)) hq
      have hBeq : B = B₁ := (hB2_props σ₀ hσ₀).1 B hB hfB
      exact hBeq ▸ hqB
    · intro hq; exact hf_sub σ₀ B₁ hB₁ (Finset.mem_image_of_mem _ hq)
  -- Helper: if `w.length ≤ r + k - 1`, `A.eval (edge k).2 w ∈ B₁`, and `A.eval (edge k).1 w ∉ B₁`,
  -- then appending `σ₀` (if `w.length + 1 ≤ r + k - 1`) gives a contradiction with sink-star!
  have hcontra_B1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ S.m₀ - S.r) (w : List α),
      w.length + 1 ≤ S.r + k - 1 →
      A.eval (S.edge k).2 w ∈ B₁ → A.eval (S.edge k).1 w ∉ B₁ → False := by
    intro k hk1 hk2 w hlen hv_in hu_not
    have hv_C : A.eval (S.edge k).2 (w ++ [σ₀]) ∈ f σ₀ B₁ := by
      rw [Aut.eval_append, Aut.eval_singleton]; exact (hσ₀_iff _).mpr hv_in
    have hu_notC : A.eval (S.edge k).1 (w ++ [σ₀]) ∉ f σ₀ B₁ := by
      rw [Aut.eval_append, Aut.eval_singleton]; exact mt (hσ₀_iff _).mp hu_not
    obtain ⟨U, hU, huU⟩ := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).cover (A.eval (S.edge k).1 (w ++ [σ₀]))
    have hUne : U ≠ f σ₀ B₁ := fun h => hu_notC (h ▸ huU)
    have hH := S.hprop k hk1 hk2 (w ++ [σ₀]) (by simp; omega)
      U hU (f σ₀ B₁) (hf_mem σ₀ B₁ hB₁) huU hv_C hUne
    exact hσ₀ (hsink U (f σ₀ B₁) hU (hf_mem σ₀ B₁ hB₁) hH)
  -- **Step 1 (No-Full-Jump at `k = 1`):** `∀ τ : α, ¬ B₂.image (· · τ) ⊆ B₁`
  have hNoJump1 : ∀ τ : α, ¬ B₂.image (fun q => A.step q τ) ⊆ B₁ := by
    intro τ hsub
    by_cases hτ : f τ B₁ = Astar
    · -- Type B0: first show `A.step (edge 1).2 σ₀ ∈ B₂`
      have hv1'_A : A.step (S.edge 1).2 σ₀ ∈ Astar := by
        have h1 := hf_sub σ₀ B₂ hB₂ (Finset.mem_image_of_mem _ hv₁_mem)
        rwa [hStep0_B2_to_Astar σ₀] at h1
      have hv1'_notB1 : A.step (S.edge 1).2 σ₀ ∉ B₁ := by
        intro hv1'_B1
        have hu1'_notB1 : A.step (S.edge 1).1 σ₀ ∉ B₁ := by
          intro h1
          have h2 : A.step (S.edge 1).1 σ₀ ∈ f σ₀ B₁ :=
            hf_sub σ₀ B₁ hB₁ (Finset.mem_image_of_mem _ hu₁_mem)
          have h3 : A.step (S.edge 1).1 σ₀ ∈ Astar := hAstar_eq ▸ Finset.mem_union_left B₂ h1
          exact hσ₀ ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block
            (hf_mem σ₀ B₁ hB₁) hAstar h2 h3)
        exact hcontra_B1 1 (le_refl 1) (by omega) [σ₀] (by simp; have := S.hr; omega)
          (by simpa [Aut.eval_singleton] using hv1'_B1)
          (by simpa [Aut.eval_singleton] using hu1'_notB1)
      have hv1'_B2 : A.step (S.edge 1).2 σ₀ ∈ B₂ := by
        rw [hAstar_eq] at hv1'_A
        exact (Finset.mem_union.mp hv1'_A).resolve_left hv1'_notB1
      -- Now apply `[σ₀, τ]` + `σ₀` (length `3 ≤ r = r + 1 - 1`)!
      have hv_in : A.eval (S.edge 1).2 [σ₀, τ] ∈ B₁ := by
        simpa [Aut.eval] using hsub (Finset.mem_image_of_mem _ hv1'_B2)
      have hu_not : A.eval (S.edge 1).1 [σ₀, τ] ∉ B₁ := by
        intro h1
        have hu1'_C : A.step (S.edge 1).1 σ₀ ∈ f σ₀ B₁ :=
          hf_sub σ₀ B₁ hB₁ (Finset.mem_image_of_mem _ hu₁_mem)
        have hC_in_pred : f σ₀ B₁ ∈ S.P (S.m₀ - 1) := hkeep (f σ₀ B₁) (hf_mem σ₀ B₁ hB₁) hσ₀
        have hC_ne1 : f σ₀ B₁ ≠ B₁ := by
          intro heq
          have hdisj := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint
            (f σ₀ B₁) (hf_mem σ₀ B₁ hB₁) Astar hAstar hσ₀
          exact Finset.disjoint_left.mp hdisj hu1'_C
            (hAstar_eq ▸ Finset.mem_union_left B₂ (heq ▸ hu1'_C))
        have hC_ne2 : f σ₀ B₁ ≠ B₂ := by
          intro heq
          have hdisj := (S.hpart S.m₀ (by omega) (le_refl S.m₀)).disjoint
            (f σ₀ B₁) (hf_mem σ₀ B₁ hB₁) Astar hAstar hσ₀
          exact Finset.disjoint_left.mp hdisj hu1'_C
            (hAstar_eq ▸ Finset.mem_union_right B₁ (heq ▸ hu1'_C))
        have h2 : A.eval (S.edge 1).1 [σ₀, τ] ∈ f τ (f σ₀ B₁) := by
          simpa [Aut.eval] using hf_sub τ (f σ₀ B₁) hC_in_pred (Finset.mem_image_of_mem _ hu1'_C)
        have h3 : A.eval (S.edge 1).1 [σ₀, τ] ∈ Astar :=
          hAstar_eq ▸ Finset.mem_union_left B₂ h1
        have heqA : f τ (f σ₀ B₁) = Astar :=
          (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem τ _ hC_in_pred) hAstar h2 h3
        exact hB0_leaf τ hτ (f σ₀ B₁) hC_in_pred hC_ne1 hC_ne2 heqA
      exact hcontra_B1 1 (le_refl 1) (by omega) [σ₀, τ] (by simp; have := S.hr; omega) hv_in hu_not
    · -- Type B2: apply `[τ]` + `σ₀` (length `2 ≤ r`)!
      have hv_in : A.eval (S.edge 1).2 [τ] ∈ B₁ := by
        simpa [Aut.eval_singleton] using hsub (Finset.mem_image_of_mem _ hv₁_mem)
      have hu_not : A.eval (S.edge 1).1 [τ] ∉ B₁ := by
        intro h1
        have h2 : A.step (S.edge 1).1 τ ∈ f τ B₁ :=
          hf_sub τ B₁ hB₁ (Finset.mem_image_of_mem _ hu₁_mem)
        have h3 : A.step (S.edge 1).1 τ ∈ Astar :=
          hAstar_eq ▸ Finset.mem_union_left B₂ (by simpa [Aut.eval_singleton] using h1)
        exact hτ ((S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem τ B₁ hB₁) hAstar h2 h3)
      exact hcontra_B1 1 (le_refl 1) (by omega) [τ] (by simp; have := S.hr; omega) hv_in hu_not
  -- **Step 2 (Infinite Descent Invariant `I k` for `1 ≤ k ≤ m₀ - r`):**
  -- We package the invariant at level `k` (`1 ≤ k ≤ m₀ - r`):
  let Inv (k : ℕ) : Prop :=
    ∃ (X Y Yprev : Finset Q) (w : List α),
      X ∈ S.P (S.m₀ - k) ∧ Y ∈ S.P (S.m₀ - k) ∧ Yprev ∈ S.P (S.m₀ - k + 1) ∧
      X ≠ Y ∧ Yprev = X ∪ Y ∧ Yprev ⊆ Astar ∧
      X.card = B₁.card ∧
      w.length = k - 1 ∧
      A.preimage B₁ w = X ∧
      (∀ σ : α, Y.image (fun q => A.step q σ) ⊆ Yprev) ∧
      (S.edge k).1 ∈ X ∧ (S.edge k).2 ∈ Y ∧
      -- All blocks of `P (m₀ - k)` contained in `Astar` other than `Y` have size `B₁.card`
      (∀ Z ∈ S.P (S.m₀ - k), Z ⊆ Astar → Z ≠ Y → Z.card = B₁.card) ∧
      -- All leaves of `P m₀` (i.e. blocks of `P (m₀ - 1)` other than `B₁, B₂`) persist in `P (m₀ - k)`
      (∀ L ∈ S.P (S.m₀ - 1), L ≠ B₁ → L ≠ B₂ → L ∈ S.P (S.m₀ - k)) ∧
      -- For `k ≥ 2`, there is a letter `τprev` with `X · τprev ⊆ Q \ Yprev` and `Y · τprev ⊆ Yprev`
      (2 ≤ k → ∃ τprev : α,
        Disjoint (X.image (fun q => A.step q τprev)) Yprev ∧
        Y.image (fun q => A.step q τprev) ⊆ Yprev)
  -- Substep A: `Inv k` implies No-Full-Jump at level `k` (`∀ τ, ¬ Y.image (· · τ) ⊆ X`)!
  have hSubstepA : ∀ k, 1 ≤ k → k ≤ S.m₀ - S.r →
      ∀ (X Y Yprev : Finset Q) (w : List α),
        X ∈ S.P (S.m₀ - k) → Y ∈ S.P (S.m₀ - k) → Yprev ∈ S.P (S.m₀ - k + 1) →
        X ≠ Y → Yprev = X ∪ Y → Yprev ⊆ Astar →
        X.card = B₁.card → w.length = k - 1 → A.preimage B₁ w = X →
        (∀ σ : α, Y.image (fun q => A.step q σ) ⊆ Yprev) →
        (S.edge k).1 ∈ X → (S.edge k).2 ∈ Y →
        (2 ≤ k → ∃ τprev : α,
          Disjoint (X.image (fun q => A.step q τprev)) Yprev ∧
          Y.image (fun q => A.step q τprev) ⊆ Yprev) →
        ∀ τ : α, ¬ Y.image (fun q => A.step q τ) ⊆ X := by
    intro k hk1 hk2 X Y Yprev w hX hY hYprev hXY hYprev_eq hYprev_sub hXcard hwlen hwpre hYstay huk hvk hτprev τ hjump
    by_cases hk_one : k = 1
    · -- At `k = 1`, `w = []`, so `X = B₁` and `Y = B₂`!
      subst hk_one
      have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hX_eq : X = B₁ := by rw [← hwpre, hw_nil]; ext q; simp [Aut.mem_preimage, Aut.eval]
      have hY_eq : Y = B₂ := by
        have hdisj1 : Disjoint X Y :=
          (S.hpart (S.m₀ - 1) (by omega) (by omega)).disjoint X hX Y hY hXY
        have hYprev_A : Yprev = Astar := by
          obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty X hX
          exact (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (by convert hYprev using 2; omega) hAstar
            (hYprev_eq ▸ Finset.mem_union_left Y hq) (hYprev_sub (hYprev_eq ▸ Finset.mem_union_left Y hq))
        have hdisj2 : Disjoint B₁ B₂ :=
          (S.hpart (S.m₀ - 1) (by omega) (by omega)).disjoint B₁ hB₁ B₂ hB₂ hB₁₂_ne
        ext q
        constructor
        · intro hqY
          have hqA : q ∈ B₁ ∪ B₂ := hAstar_eq ▸ hYprev_A ▸ hYprev_eq ▸ Finset.mem_union_right X hqY
          exact (Finset.mem_union.mp hqA).resolve_left
            (fun hq1 => Finset.disjoint_left.mp hdisj1 (hX_eq ▸ hq1) hqY)
        · intro hq2
          have hqA : q ∈ X ∪ Y := hYprev_eq ▸ hYprev_A.symm ▸ hAstar_eq ▸ Finset.mem_union_right B₁ hq2
          exact (Finset.mem_union.mp hqA).resolve_left
            (fun hqX => Finset.disjoint_left.mp hdisj2 (hX_eq ▸ hqX) hq2)
      exact hNoJump1 τ (hX_eq ▸ hY_eq ▸ hjump)
    · -- `k ≥ 2`:
      have hk_ge2 : 2 ≤ k := by omega
      obtain ⟨τprev, hτprev_X, hτprev_Y⟩ := hτprev hk_ge2
      -- 1. `A.step (edge k).1 τ ∈ X` (by applying `τ :: w` + `σ₀`, length `k + 1 ≤ r + k - 1`)
      have huk_τ_in_X : A.step (S.edge k).1 τ ∈ X := by
        by_contra hnot
        have hv_in_B1 : A.eval (S.edge k).2 (τ :: w) ∈ B₁ := by
          have h1 : A.step (S.edge k).2 τ ∈ X := hjump (Finset.mem_image_of_mem _ hvk)
          rw [← hwpre, Aut.mem_preimage] at h1
          simpa [Aut.eval] using h1
        have hu_not_B1 : A.eval (S.edge k).1 (τ :: w) ∉ B₁ := by
          intro h1
          have h2 : A.step (S.edge k).1 τ ∈ A.preimage B₁ w := by
            rw [Aut.mem_preimage]; simpa [Aut.eval] using h1
          rw [hwpre] at h2; exact hnot h2
        exact hcontra_B1 k hk1 hk2 (τ :: w) (by simp [hwlen]; have := S.hr; omega) hv_in_B1 hu_not_B1
      -- 2. Hence `X · τ ⊆ Yprev`, and `Y · τ ⊆ X ⊆ Yprev`, so `Yprev · τ ⊆ Yprev`,
      --    and by balance `A.preimage Yprev [τ] = Yprev`!
      have hX_τ_sub : X.image (fun q => A.step q τ) ⊆ Yprev :=
        image_subset_of_mem_step S (by omega) (by omega) τ hX hYprev huk
          (hYprev_eq ▸ Finset.mem_union_left Y huk_τ_in_X)
      have hYprev_sub_pre : Yprev ⊆ A.preimage Yprev [τ] := by
        conv_lhs => rw [hYprev_eq]
        rw [Finset.union_subset_iff]
        exact ⟨subset_preimage_of_image_subset hX_τ_sub,
          subset_preimage_of_image_subset (hjump.trans (by rw [hYprev_eq]; exact Finset.subset_union_left))⟩
      have hYprev_pre_eq : A.preimage Yprev [τ] = Yprev :=
        (Finset.eq_of_subset_of_card_le hYprev_sub_pre
          (by rw [S.hbal (S.m₀ - k + 1) (by omega) (by omega) τ Yprev hYprev])).symm
      -- 3. `A.step (edge k).2 τprev ∈ Y` (if it were in `X`, apply `τprev :: w` + `σ₀`)
      have hvk_τprev_in_Y : A.step (S.edge k).2 τprev ∈ Y := by
        have h1 : A.step (S.edge k).2 τprev ∈ Yprev := hτprev_Y (Finset.mem_image_of_mem _ hvk)
        rw [hYprev_eq] at h1
        refine (Finset.mem_union.mp h1).resolve_left ?_
        intro hvk_in_X
        have hv_in_B1 : A.eval (S.edge k).2 (τprev :: w) ∈ B₁ := by
          rw [← hwpre, Aut.mem_preimage] at hvk_in_X; simpa [Aut.eval] using hvk_in_X
        have hu_not_B1 : A.eval (S.edge k).1 (τprev :: w) ∉ B₁ := by
          intro h2
          have h3 : A.step (S.edge k).1 τprev ∈ X := by
            rw [← hwpre, Aut.mem_preimage]; simpa [Aut.eval] using h2
          exact Finset.disjoint_left.mp hτprev_X (Finset.mem_image_of_mem _ huk)
            (hYprev_eq ▸ Finset.mem_union_left Y h3)
        exact hcontra_B1 k hk1 hk2 (τprev :: w) (by simp [hwlen]; have := S.hr; omega) hv_in_B1 hu_not_B1
      -- 4. Apply `τprev :: τ :: w` + `σ₀` (length `k + 2 ≤ r + k - 1`, valid for all `r ≥ 3`!)
      have hv_in_B1 : A.eval (S.edge k).2 (τprev :: τ :: w) ∈ B₁ := by
        have h1 : A.step (A.step (S.edge k).2 τprev) τ ∈ X :=
          hjump (Finset.mem_image_of_mem _ hvk_τprev_in_Y)
        rw [← hwpre, Aut.mem_preimage] at h1; simpa [Aut.eval] using h1
      have hu_not_B1 : A.eval (S.edge k).1 (τprev :: τ :: w) ∉ B₁ := by
        intro h1
        have h2 : A.step (A.step (S.edge k).1 τprev) τ ∈ X := by
          rw [← hwpre, Aut.mem_preimage]; simpa [Aut.eval] using h1
        have h3 : A.step (S.edge k).1 τprev ∈ A.preimage Yprev [τ] := by
          rw [Aut.mem_preimage, Aut.eval_singleton]
          exact hYprev_eq ▸ Finset.mem_union_left Y h2
        rw [hYprev_pre_eq] at h3
        exact Finset.disjoint_left.mp hτprev_X (Finset.mem_image_of_mem _ huk) h3
      exact hcontra_B1 k hk1 hk2 (τprev :: τ :: w) (by simp [hwlen]; have := S.hr; omega) hv_in_B1 hu_not_B1
  -- Now prove `∀ k, 1 ≤ k → k ≤ S.m₀ - S.r → Inv k` by induction on `k`!
  have hInv : ∀ k, 1 ≤ k → k ≤ S.m₀ - S.r → Inv k := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk'0 : k' = 0
      · -- Base case `k = 1`
        subst hk'0
        refine ⟨B₁, B₂, Astar, [], hB₁, hB₂, by convert hAstar using 2; omega, hB₁₂_ne, hAstar_eq,
          Finset.Subset.refl Astar, rfl, rfl, ?_, ?_, hu₁_mem, hv₁_mem, ?_, fun L hL _ _ => hL, fun h => by omega⟩
        · ext q; simp [Aut.mem_preimage, Aut.eval]
        · intro σ; rw [← hStep0_B2_to_Astar σ]; exact hf_sub σ B₂ hB₂
        · intro Z hZ hZsub hZne2
          -- `Z ∈ P (m₀ - 1)` and `Z ⊆ Astar = B₁ ∪ B₂` and `Z ≠ B₂` implies `Z = B₁`!
          obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty Z hZ
          have hqA := hZsub hq
          rw [hAstar_eq] at hqA
          rcases Finset.mem_union.mp hqA with hq1 | hq2
          · rw [(S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₁ hq hq1]
          · exact absurd ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hZ hB₂ hq hq2) hZne2
      · -- Inductive step `k' → k' + 1` (`1 ≤ k'`, `k' + 1 ≤ m₀ - r`)
        have hk'1 : 1 ≤ k' := by omega
        have hk'2 : k' ≤ S.m₀ - S.r := by omega
        obtain ⟨X, Y, Yprev, w, hX, hY, hYprev, hXY, hYprev_eq, hYprev_sub, hXcard, hwlen, hwpre,
          hYstay, huk, hvk, hsmall, hleaves, hτprev⟩ := ih hk'1 hk'2
        have hNoJump_k' := hSubstepA k' hk'1 hk'2 X Y Yprev w hX hY hYprev hXY hYprev_eq hYprev_sub
          hXcard hwlen hwpre hYstay huk hvk hτprev
        -- 1. By strong connectivity, `Y` has an escape letter `τ`, which must send some `q ∈ Y` to `X`!
        have hY_nonempty : Y.Nonempty :=
          (S.hpart (S.m₀ - k') (by omega) (by omega)).nonempty Y hY
        have hY_ne_univ : Y ≠ Finset.univ := by
          intro heq
          obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - k') (by omega) (by omega)).nonempty X hX
          exact Finset.disjoint_left.mp
            ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY)
            hq (heq ▸ Finset.mem_univ q)
        obtain ⟨q_esc, hq_esc_Y, τ, hq_esc_notY⟩ := exists_escape_letter S.hSC hY_nonempty hY_ne_univ
        have hq_esc_X : A.step q_esc τ ∈ X := by
          have h1 : A.step q_esc τ ∈ Yprev := hYstay τ (Finset.mem_image_of_mem _ hq_esc_Y)
          rw [hYprev_eq] at h1
          exact (Finset.mem_union.mp h1).resolve_right hq_esc_notY
        -- By No-Full-Jump at `k'`, there is `p_stay ∈ Y` with `A.step p_stay τ ∈ Y`!
        have hex_stay : ∃ p ∈ Y, A.step p τ ∈ Y := by
          by_contra h; push_neg at h
          apply hNoJump_k' τ
          intro r hr
          obtain ⟨p, hpY, rfl⟩ := Finset.mem_image.mp hr
          have h1 : A.step p τ ∈ Yprev := hYstay τ (Finset.mem_image_of_mem _ hpY)
          rw [hYprev_eq] at h1
          exact (Finset.mem_union.mp h1).resolve_right (h p hpY)
        obtain ⟨p_stay, hp_stay_Y, hp_stay_img⟩ := hex_stay
        -- 2. Hence `Y` MUST be the unique block of `P (m₀ - k')` that splits in `P (m₀ - k' - 1)`!
        have hℓ_eq : S.m₀ - k' - 1 = S.m₀ - (k' + 1) := by omega
        obtain ⟨Zsplit, hZsplit, C₁, hC₁, C₂, hC₂, hCne, hZeq, hkeep_k, hback_k⟩ :=
          S.hsplit (S.m₀ - k') (by omega) (by omega)
        have hY_eq_Zsplit : Y = Zsplit := by
          by_contra hne
          have hY_in_next : Y ∈ S.P (S.m₀ - k' - 1) := hkeep_k Y hY hne
          obtain ⟨T, hT, hTsub⟩ := S.hmap (S.m₀ - k') (by omega) (by omega) τ Y hY_in_next
          have h1 : A.step q_esc τ ∈ T := hTsub (Finset.mem_image_of_mem _ hq_esc_Y)
          have h2 : A.step p_stay τ ∈ T := hTsub (Finset.mem_image_of_mem _ hp_stay_Y)
          have hTX : T = X := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT hX h1 hq_esc_X
          have hTY : T = Y := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT hY h2 hp_stay_img
          exact hXY (hTX.symm.trans hTY)
        subst hY_eq_Zsplit
        -- Orient `C₁, C₂` so `q_esc ∈ Xnext` (mapping to `X`) and `p_stay ∈ Ynext` (mapping to `Y`)
        have horient_next : ∃ Xnext Ynext : Finset Q,
            Xnext ∈ S.P (S.m₀ - (k' + 1)) ∧ Ynext ∈ S.P (S.m₀ - (k' + 1)) ∧
            Xnext ≠ Ynext ∧ Y = Xnext ∪ Ynext ∧
            Xnext.image (fun q => A.step q τ) ⊆ X ∧
            Ynext.image (fun q => A.step q τ) ⊆ Y := by
          rw [hZeq] at hq_esc_Y hp_stay_Y
          rcases Finset.mem_union.mp hq_esc_Y with hq1 | hq2
          · have hC1_X : C₁.image (fun q => A.step q τ) ⊆ X :=
              image_subset_of_mem_step S (by omega) (by omega) τ hC₁ hX hq1 hq_esc_X
            have hp2 : p_stay ∈ C₂ := (Finset.mem_union.mp hp_stay_Y).resolve_left (fun hp1 => by
              have h1 : A.step p_stay τ ∈ X := hC1_X (Finset.mem_image_of_mem _ hp1)
              exact Finset.disjoint_left.mp
                ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY) h1 hp_stay_img)
            have hC2_Y : C₂.image (fun q => A.step q τ) ⊆ Y :=
              image_subset_of_mem_step S (by omega) (by omega) τ hC₂ hY hp2 hp_stay_img
            exact ⟨C₁, C₂, hℓ_eq ▸ hC₁, hℓ_eq ▸ hC₂, hCne, hZeq, hC1_X, hC2_Y⟩
          · have hC2_X : C₂.image (fun q => A.step q τ) ⊆ X :=
              image_subset_of_mem_step S (by omega) (by omega) τ hC₂ hX hq2 hq_esc_X
            have hp1 : p_stay ∈ C₁ := (Finset.mem_union.mp hp_stay_Y).resolve_right (fun hp2 => by
              have h1 : A.step p_stay τ ∈ X := hC2_X (Finset.mem_image_of_mem _ hp2)
              exact Finset.disjoint_left.mp
                ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY) h1 hp_stay_img)
            have hC1_Y : C₁.image (fun q => A.step q τ) ⊆ Y :=
              image_subset_of_mem_step S (by omega) (by omega) τ hC₁ hY hp1 hp_stay_img
            exact ⟨C₂, C₁, hℓ_eq ▸ hC₂, hℓ_eq ▸ hC₁, hCne.symm, by rw [hZeq, Finset.union_comm], hC2_X, hC1_Y⟩
        obtain ⟨Xnext, Ynext, hXnext, hYnext, hXYnext, hY_eq, hXnext_τ, hYnext_τ⟩ := horient_next
        -- 3. `A.preimage X [τ] = Xnext` and `Xnext.card = B₁.card`!
        have hXnext_pre : A.preimage X [τ] = Xnext := by
          have hsub : Xnext ⊆ A.preimage X [τ] := subset_preimage_of_image_subset hXnext_τ
          refine Finset.Subset.antisymm ?_ hsub
          intro q hq
          by_contra hq_not
          rw [Aut.mem_preimage, Aut.eval_singleton] at hq
          obtain ⟨Z, hZ, hqZ⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).cover q
          have hZ_ne_Xnext : Z ≠ Xnext := fun h => hq_not (h ▸ hqZ)
          have hZ_sub_pre : Z ⊆ A.preimage X [τ] :=
            subset_preimage_of_image_subset
              (image_subset_of_mem_step S (by omega) (by omega) τ (hℓ_eq.symm ▸ hZ) hX hqZ hq)
          have hZ_ne_Ynext : Z ≠ Ynext := by
            intro h; subst h
            have h1 : A.step q τ ∈ Y := hYnext_τ (Finset.mem_image_of_mem _ hqZ)
            exact Finset.disjoint_left.mp
              ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY) hq h1
          -- `Z ∈ P (m₀ - k')` (since `Z ≠ Xnext, Ynext` and `Y = Xnext ∪ Ynext`)
          have hZ_in_prev : Z ∈ S.P (S.m₀ - k') := by
            have h1 : Z ≠ C₁ := by
              intro heq; subst heq
              obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Z hZ
              have hpY : p ∈ Y := hZeq ▸ Finset.mem_union_left C₂ hp
              rw [hY_eq] at hpY
              rcases Finset.mem_union.mp hpY with hp1 | hp2
              · exact hZ_ne_Xnext ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hXnext hp hp1)
              · exact hZ_ne_Ynext ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hYnext hp hp2)
            have h2 : Z ≠ C₂ := by
              intro heq; subst heq
              obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Z hZ
              have hpY : p ∈ Y := hZeq ▸ Finset.mem_union_right C₁ hp
              rw [hY_eq] at hpY
              rcases Finset.mem_union.mp hpY with hp1 | hp2
              · exact hZ_ne_Xnext ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hXnext hp hp1)
              · exact hZ_ne_Ynext ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hYnext hp hp2)
            exact hback_k Z (hℓ_eq.symm ▸ hZ) h1 h2
          have hZ_ne_Y : Z ≠ Y := by
            intro heq; subst heq
            have h1 : q ∈ Xnext ∪ Ynext := hY_eq ▸ hqZ
            rcases Finset.mem_union.mp h1 with h1' | h2'
            · exact hq_not h1'
            · exact hZ_ne_Ynext ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hYnext hqZ h2')
          -- Show `Z.card = B₁.card` (either `Z ⊆ Astar` so `hsmall` applies, or `Z` is a leaf `L₀` of Type B2!)
          have hZ_card : Z.card = B₁.card := by
            by_cases hZA : Z ⊆ Astar
            · exact hsmall Z hZ_in_prev hZA hZ_ne_Y
            · obtain ⟨q', hq'Z, hq'notA⟩ := Finset.not_subset.mp hZA
              obtain ⟨L, hL, hq'L⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).cover q'
              have hL_ne1 : L ≠ B₁ := fun h => hq'notA (hAstar_eq ▸ Finset.mem_union_left B₂ (h ▸ hq'L))
              have hL_ne2 : L ≠ B₂ := fun h => hq'notA (hAstar_eq ▸ Finset.mem_union_right B₁ (h ▸ hq'L))
              have hL_in_prev : L ∈ S.P (S.m₀ - k') := hleaves L hL hL_ne1 hL_ne2
              have hZL : Z = L :=
                (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hZ_in_prev hL_in_prev hq'Z hq'L
              have hq'τ_X : A.step q' τ ∈ X := by
                have h1 := hZ_sub_pre hq'Z
                rwa [Aut.mem_preimage, Aut.eval_singleton] at h1
              have hq'τ_A : A.step q' τ ∈ Astar := hYprev_sub (hYprev_eq ▸ Finset.mem_union_left Y hq'τ_X)
              have hfL : f τ L = Astar :=
                (S.hpart S.m₀ (by omega) (le_refl S.m₀)).unique_block (hf_mem τ L hL) hAstar
                  (hf_sub τ L hL (Finset.mem_image_of_mem _ hq'L)) hq'τ_A
              have hτ_B2 : f τ B₁ ≠ Astar := fun hB0 => hB0_leaf τ hB0 L hL hL_ne1 hL_ne2 hfL
              rw [hZL]
              exact (hB2_props τ hτ_B2).2 L hL hL_ne1 hL_ne2 hfL
          -- Now `Xnext ∪ Z ⊆ A.preimage X [τ]` with `Disjoint Xnext Z`, giving `Xnext.card + B₁.card ≤ B₁.card`, contradiction!
          have hdisj_XZ : Disjoint Xnext Z :=
            (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).disjoint Xnext hXnext Z hZ hZ_ne_Xnext.symm
          have hcard_le : Xnext.card + Z.card ≤ (A.preimage X [τ]).card := by
            rw [← Finset.card_union_of_disjoint hdisj_XZ]
            exact Finset.card_le_card (Finset.union_subset hsub hZ_sub_pre)
          have hXnext_pos : 0 < Xnext.card :=
            ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Xnext hXnext).card_pos
          rw [S.hbal (S.m₀ - k') (by omega) (by omega) τ X hX, hXcard, hZ_card] at hcard_le
          omega
        have hXnext_card : Xnext.card = B₁.card := by
          rw [← hXnext_pre, S.hbal (S.m₀ - k') (by omega) (by omega) τ X hX, hXcard]
        -- 4. `A.preimage B₁ (τ :: w) = Xnext`
        have hwpre_next : A.preimage B₁ (τ :: w) = Xnext := by
          rw [← hXnext_pre, ← hwpre]
          ext q; simp [Aut.mem_preimage, Aut.eval]
        -- 5. `edge (k' + 1)` is oriented `u ∈ Xnext, v ∈ Ynext`
        have hedge_next : (S.edge (k' + 1)).1 ∈ Xnext ∧ (S.edge (k' + 1)).2 ∈ Ynext := by
          have hconn_next := S.hedge_connects (k' + 1) (by omega) hk2 Y
            (by convert hY using 2; omega) Xnext hXnext Ynext hYnext hXYnext hY_eq
          rcases hconn_next with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exfalso
            -- Apply `τ :: w` + `σ₀` (length `k' + 1 ≤ r + (k' + 1) - 1`)!
            have hv_in_B1 : A.eval (S.edge (k' + 1)).2 (τ :: w) ∈ B₁ := by
              rw [← hwpre_next, Aut.mem_preimage] at h2; exact h2
            have hu_not_B1 : A.eval (S.edge (k' + 1)).1 (τ :: w) ∉ B₁ := by
              intro h3
              have h4 : (S.edge (k' + 1)).1 ∈ Xnext := by
                rw [← hwpre_next, Aut.mem_preimage]; exact h3
              exact Finset.disjoint_left.mp
                ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).disjoint Xnext hXnext Ynext hYnext hXYnext)
                h4 h1
            exact hcontra_B1 (k' + 1) (by omega) hk2 (τ :: w) (by simp [hwlen]; have := S.hr; omega) hv_in_B1 hu_not_B1
        -- 6. For every `σ : α`, `Ynext · σ ⊆ Y`!
        have hYnext_stay : ∀ σ : α, Ynext.image (fun q => A.step q σ) ⊆ Y := by
          intro σ
          obtain ⟨T, hT, hTsub⟩ := S.hmap (S.m₀ - k') (by omega) (by omega) σ Ynext (hℓ_eq.symm ▸ hYnext)
          -- Since `Ynext ⊆ Y` and `Y · σ ⊆ Yprev = X ∪ Y`, we have `T = X` or `T = Y`.
          obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Ynext hYnext
          have hq_T : A.step q σ ∈ T := hTsub (Finset.mem_image_of_mem _ hq)
          have hq_Yp : A.step q σ ∈ X ∪ Y := hYprev_eq ▸ hYstay σ (Finset.mem_image_of_mem _ (hY_eq ▸ Finset.mem_union_right Xnext hq))
          rcases Finset.mem_union.mp hq_Yp with hqX | hqY
          · exfalso
            have hTX : T = X := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT hX hq_T hqX
            have hYn_X : Ynext.image (fun p => A.step p σ) ⊆ X := hTX ▸ hTsub
            -- Check where `Xnext · σ` goes!
            obtain ⟨T', hT', hT'sub⟩ := S.hmap (S.m₀ - k') (by omega) (by omega) σ Xnext (hℓ_eq.symm ▸ hXnext)
            obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Xnext hXnext
            have hp_T' : A.step p σ ∈ T' := hT'sub (Finset.mem_image_of_mem _ hp)
            have hp_Yp : A.step p σ ∈ X ∪ Y := hYprev_eq ▸ hYstay σ (Finset.mem_image_of_mem _ (hY_eq ▸ Finset.mem_union_left Ynext hp))
            rcases Finset.mem_union.mp hp_Yp with hpX | hpY
            · have hT'X : T' = X := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT' hX hp_T' hpX
              have hXn_X : Xnext.image (fun r => A.step r σ) ⊆ X := hT'X ▸ hT'sub
              apply hNoJump_k' σ
              rw [hY_eq, Finset.image_union, Finset.union_subset_iff]
              exact ⟨hXn_X, hYn_X⟩
            · have hT'Y : T' = Y := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT' hY hp_T' hpY
              have hXn_Y : Xnext.image (fun r => A.step r σ) ⊆ Y := hT'Y ▸ hT'sub
              -- Apply `σ :: w` + `σ₀` (length `k' + 1 ≤ r + (k' + 1) - 1`) to `edge (k' + 1)`!
              have hv_in_B1 : A.eval (S.edge (k' + 1)).2 (σ :: w) ∈ B₁ := by
                have h1 : A.step (S.edge (k' + 1)).2 σ ∈ X := hYn_X (Finset.mem_image_of_mem _ hedge_next.2)
                rw [← hwpre, Aut.mem_preimage] at h1; simpa [Aut.eval] using h1
              have hu_not_B1 : A.eval (S.edge (k' + 1)).1 (σ :: w) ∉ B₁ := by
                intro h1
                have h2 : A.step (S.edge (k' + 1)).1 σ ∈ X := by
                  rw [← hwpre, Aut.mem_preimage]; simpa [Aut.eval] using h1
                have h3 : A.step (S.edge (k' + 1)).1 σ ∈ Y := hXn_Y (Finset.mem_image_of_mem _ hedge_next.1)
                exact Finset.disjoint_left.mp
                  ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY) h2 h3
              exact hcontra_B1 (k' + 1) (by omega) hk2 (σ :: w) (by simp [hwlen]; have := S.hr; omega) hv_in_B1 hu_not_B1
          · have hTY : T = Y := (S.hpart (S.m₀ - k') (by omega) (by omega)).unique_block hT hY hq_T hqY
            exact hTY ▸ hTsub
        -- 7. Package `Inv (k' + 1)`!
        refine ⟨Xnext, Ynext, Y, τ :: w, hXnext, hYnext, by convert hY using 2; omega,
          hXYnext, hY_eq, (hYprev_eq ▸ Finset.subset_union_right).trans hYprev_sub,
          hXnext_card, by simp [hwlen]; omega, hwpre_next, hYnext_stay,
          hedge_next.1, hedge_next.2, ?_, ?_, ?_⟩
        · intro Z hZ hZA hZne
          by_cases hZX : Z = Xnext
          · rw [hZX, hXnext_card]
          · -- `Z ∈ P (m₀ - k')` and `Z ≠ Y`
            have hZ_in_prev : Z ∈ S.P (S.m₀ - k') := by
              have h1 : Z ≠ C₁ := by
                intro heq; subst heq
                obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Z hZ
                have hpY : p ∈ Xnext ∪ Ynext := hY_eq ▸ hZeq ▸ Finset.mem_union_left C₂ hp
                rcases Finset.mem_union.mp hpY with hp1 | hp2
                · exact hZX ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hXnext hp hp1)
                · exact hZne ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hYnext hp hp2)
              have h2 : Z ≠ C₂ := by
                intro heq; subst heq
                obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Z hZ
                have hpY : p ∈ Xnext ∪ Ynext := hY_eq ▸ hZeq ▸ Finset.mem_union_right C₁ hp
                rcases Finset.mem_union.mp hpY with hp1 | hp2
                · exact hZX ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hXnext hp hp1)
                · exact hZne ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block hZ hYnext hp hp2)
              exact hback_k Z (hℓ_eq.symm ▸ hZ) h1 h2
            have hZ_ne_Y : Z ≠ Y := by
              intro heq; subst heq
              obtain ⟨p, hp⟩ := (S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).nonempty Xnext hXnext
              exact hZX ((S.hpart (S.m₀ - (k' + 1)) (by omega) (by omega)).unique_block
                hZ hXnext (hY_eq ▸ Finset.mem_union_left Ynext hp) hp)
            exact hsmall Z hZ_in_prev hZA hZ_ne_Y
        · intro L hL hLne1 hLne2
          have hL_in_prev : L ∈ S.P (S.m₀ - k') := hleaves L hL hLne1 hLne2
          have hL_ne_Y : L ≠ Y := by
            intro heq
            obtain ⟨q, hq⟩ := (S.hpart (S.m₀ - 1) (by omega) (by omega)).nonempty L hL
            have hqA : q ∈ Astar := hYprev_sub (hYprev_eq ▸ Finset.mem_union_right X (heq ▸ hq))
            rw [hAstar_eq] at hqA
            rcases Finset.mem_union.mp hqA with hq1 | hq2
            · exact hLne1 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hL hB₁ hq hq1)
            · exact hLne2 ((S.hpart (S.m₀ - 1) (by omega) (by omega)).unique_block hL hB₂ hq hq2)
          exact hℓ_eq ▸ hkeep_k L hL_in_prev hL_ne_Y
        · intro _
          refine ⟨τ, ?_, hYnext_τ⟩
          exact Finset.disjoint_of_subset_left hXnext_τ
            ((S.hpart (S.m₀ - k') (by omega) (by omega)).disjoint X hX Y hY hXY)
  -- **Step 3 (Final Contradiction at `k = m₀ - r`, i.e., in `P r`):**
  have hk_top1 : 1 ≤ S.m₀ - S.r := by have := S.hm₀; omega
  obtain ⟨X, Y, Yprev, w, hX, hY, hYprev, hXY, hYprev_eq, hYprev_sub, hXcard, hwlen, hwpre,
    hYstay, huk, hvk, _, _, hτprev⟩ := hInv (S.m₀ - S.r) hk_top1 (le_refl _)
  have hNoJump_top := hSubstepA (S.m₀ - S.r) hk_top1 (le_refl _) X Y Yprev w
    hX hY hYprev hXY hYprev_eq hYprev_sub hXcard hwlen hwpre hYstay huk hvk hτprev
  have hr_eq : S.m₀ - (S.m₀ - S.r) = S.r := by have := S.hm₀; omega
  obtain ⟨σ, hdisj⟩ := S.hPr_move Y (hr_eq ▸ hY)
  apply hNoJump_top σ
  intro q hq
  have h1 : q ∈ X ∪ Y := hYprev_eq ▸ hYstay σ hq
  exact (Finset.mem_union.mp h1).resolve_right (Finset.disjoint_left.mp hdisj hq)

/-- **Main Abstract NO-STAR Theorem (Source-Star Case):**
Follows immediately from `no_sink_star_of_partition_chain` by reversing `H`, `H_short`,
and swapping the endpoints of `edge k`! -/
theorem no_source_star_of_partition_chain (S : PartitionChainSetup A)
    (hshort_two_src : ∀ Astar ∈ S.P S.m₀,
      (∀ U V, U ∈ S.P S.m₀ → V ∈ S.P S.m₀ → S.H U V → U = Astar) →
      ∃ L₁ ∈ S.P S.m₀, ∃ L₂ ∈ S.P S.m₀, L₁ ≠ Astar ∧ L₂ ≠ Astar ∧ L₁ ≠ L₂ ∧
        S.H_short Astar L₁ ∧ S.H_short Astar L₂) :
    ¬ ∃ Astar ∈ S.P S.m₀, ∀ U V, U ∈ S.P S.m₀ → V ∈ S.P S.m₀ → S.H U V → U = Astar := by
  let S_rev : PartitionChainSetup A :=
    { r := S.r
      m₀ := S.m₀
      hr := S.hr
      hm₀ := S.hm₀
      hSC := S.hSC
      P := S.P
      hpart := S.hpart
      hsplit := S.hsplit
      hmap := S.hmap
      hbal := S.hbal
      hPr_move := S.hPr_move
      H := fun U V => S.H V U
      H_short := fun U V => S.H_short V U
      hshort_prop := fun U V hU hV hs => by
        obtain ⟨v, hv, u, hu, hprop⟩ := S.hshort_prop V U hV hU hs
        exact ⟨u, hu, v, hv, fun U' V' σ hU' hV' hu' hv' hne =>
          hprop V' U' σ hV' hU' hv' hu' hne.symm⟩
      hshort_two_leaves := fun Astar hAstar hsink =>
        hshort_two_src Astar hAstar (fun U V hU hV h => hsink V U hV hU h)
      edge := fun k => ((S.edge k).2, (S.edge k).1)
      hedge_connects := fun k hk1 hk2 X hX B₁ hB₁ B₂ hB₂ hne hXeq => by
        rcases S.hedge_connects k hk1 hk2 X hX B₁ hB₁ B₂ hB₂ hne hXeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      hprop := fun k hk1 hk2 w hw U hU V hV hu hv hne =>
        S.hprop k hk1 hk2 w hw V hV U hU hv hu hne.symm }
  have h := no_sink_star_of_partition_chain S_rev
  rintro ⟨Astar, hAstar, hsrc⟩
  exact h ⟨Astar, hAstar, fun U V hU hV hUV => hsrc V U hV hU hUV⟩

/-- **Combined NO-STAR + Non-Star Cut-Graph Bound:**
Under `PartitionChainSetup A` with `|P m₀| = r + 1` (so `v = r + 1 ≥ 4`), if `H` is irreflexive
and weakly connected on `P m₀` and satisfies the dual short-word two-leaf condition, then the
number of proper nonempty out-closed subsets of `(P m₀, H)` is at most `3 * 2 ^ (r - 2)`. -/
theorem card_closed_nonempty_of_partition_chain_le (S : PartitionChainSetup A)
    (hcard : (S.P S.m₀).card = S.r + 1)
    (hirr : ∀ U ∈ S.P S.m₀, ¬ S.H U U)
    (hconn : ∀ u w : {B : Finset Q // B ∈ S.P S.m₀},
      Relation.ReflTransGen (fun x y : {B : Finset Q // B ∈ S.P S.m₀} => S.H x.1 y.1 ∨ S.H y.1 x.1) u w)
    (hshort_two_src : ∀ Astar ∈ S.P S.m₀,
      (∀ U V, U ∈ S.P S.m₀ → V ∈ S.P S.m₀ → S.H U V → U = Astar) →
      ∃ L₁ ∈ S.P S.m₀, ∃ L₂ ∈ S.P S.m₀, L₁ ≠ Astar ∧ L₂ ≠ Astar ∧ L₁ ≠ L₂ ∧
        S.H_short Astar L₁ ∧ S.H_short Astar L₂)
    [DecidableRel (fun x y : {B : Finset Q // B ∈ S.P S.m₀} => S.H x.1 y.1)] :
    (Cerny.NonStarCutGraph.closedProperNonempty
      (fun x y : {B : Finset Q // B ∈ S.P S.m₀} => S.H x.1 y.1)).card ≤ 3 * 2 ^ (S.r - 2) := by
  have hcard_sub : Fintype.card {B : Finset Q // B ∈ S.P S.m₀} = S.r + 1 := by
    rw [Fintype.card_coe, hcard]
  have hv4 : 4 ≤ Fintype.card {B : Finset Q // B ∈ S.P S.m₀} := by
    have := S.hr; omega
  have hnot_sink : ¬ ∃ c : {B : Finset Q // B ∈ S.P S.m₀},
      ∀ x y : {B : Finset Q // B ∈ S.P S.m₀}, S.H x.1 y.1 → y = c := by
    rintro ⟨c, hc⟩
    exact no_sink_star_of_partition_chain S
      ⟨c.1, c.2, fun U V hU hV hUV => congrArg Subtype.val (hc ⟨U, hU⟩ ⟨V, hV⟩ hUV)⟩
  have hnot_src : ¬ ∃ c : {B : Finset Q // B ∈ S.P S.m₀},
      ∀ x y : {B : Finset Q // B ∈ S.P S.m₀}, S.H x.1 y.1 → x = c := by
    rintro ⟨c, hc⟩
    exact no_source_star_of_partition_chain S hshort_two_src
      ⟨c.1, c.2, fun U V hU hV hUV => congrArg Subtype.val (hc ⟨U, hU⟩ ⟨V, hV⟩ hUV)⟩
  have hle := Cerny.NonStarCutGraph.card_closed_nonempty_nonstar_le
    (fun x y : {B : Finset Q // B ∈ S.P S.m₀} => S.H x.1 y.1)
    hv4 (fun x => hirr x.1 x.2) hconn hnot_sink hnot_src
  have hexp : Fintype.card {B : Finset Q // B ∈ S.P S.m₀} - 3 = S.r - 2 := by omega
  rwa [hexp] at hle

end DescentProof

end Cerny.NoStar
