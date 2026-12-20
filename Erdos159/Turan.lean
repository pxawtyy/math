import Mathlib

open Finset SimpleGraph

namespace Erdos159

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Turán bound in average‑degree form (hydrogen pt1/pt2 bridge target,
closing the Turán step needed by Lemma E): if every independent finset
of `G` has cardinality at most `r`, then
`n^2 ≤ r * (2·|E(G)| + n)` over ℝ, where `n = |V|`.  Proof: the complement
`Gᶜ` is `(r+1)`‑clique‑free, so Mathlib's Turán theorem
(`SimpleGraph.CliqueFree.card_edgeFinset_le` + `mul_turanNumber_le`)
bounds `|E(Gᶜ)|`, and `|E(G)| + |E(Gᶜ)| = n.choose 2`. -/
theorem turan_avg_deg_bound {r : ℕ}
    (hr : ∀ s : Finset V, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) → s.card ≤ r) :
    (Fintype.card V : ℝ) ^ 2 ≤
      (r : ℝ) * (2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
    positivity
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · exfalso
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hn
    have h := hr {v} (by intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab)
    simp at h
    omega
  · -- complement is (r+1)-clique-free
    have hcf : Gᶜ.CliqueFree (r + 1) := by
      intro t ht
      obtain ⟨hclique, hcard⟩ := ht
      have hindep : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ G.Adj a b := by
        intro a ha b hb hab
        exact (SimpleGraph.compl_adj G a b).mp (hclique ha hb hab) |>.2
      have := hr t hindep
      omega
    have hedge : (Gᶜ).edgeSet = (⊤ : SimpleGraph V).edgeSet \ G.edgeSet := by
      ext e
      refine Sym2.inductionOn e (fun u v => ?_)
      simp [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
    have hfin : (Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff]
      rw [hedge]
      simp
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have hsum : #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
      have h1 := Finset.card_sdiff_of_subset hsub
      have h2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
      have hle : #G.edgeFinset ≤ #((⊤ : SimpleGraph V).edgeFinset) :=
        Finset.card_le_card hsub
      rw [hfin]
      omega
    have hturan_nat : 2 * r * SimpleGraph.turanNumber (Fintype.card V) r ≤
        (r - 1) * (Fintype.card V) ^ 2 := SimpleGraph.mul_turanNumber_le
    have hebar : #Gᶜ.edgeFinset ≤ SimpleGraph.turanNumber (Fintype.card V) r :=
      hcf.card_edgeFinset_le
    -- cast to ℝ
    have hturanR : 2 * (r : ℝ) * (#Gᶜ.edgeFinset : ℝ) ≤
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
      have h1 : (2 * r * #Gᶜ.edgeFinset : ℕ) ≤ (r - 1) * (Fintype.card V) ^ 2 := by
        exact le_trans (Nat.mul_le_mul_left _ hebar) hturan_nat
      have hcast : (((r - 1) * (Fintype.card V) ^ 2 : ℕ) : ℝ) =
          ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_sub hrpos, Nat.cast_one, Nat.cast_pow]
      have h2 : ((2 * r * #Gᶜ.edgeFinset : ℕ) : ℝ) =
          2 * (r : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by push_cast; ring
      have hleR : ((2 * r * #Gᶜ.edgeFinset : ℕ) : ℝ) ≤
          (((r - 1) * (Fintype.card V) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [hcast, h2] at hleR
    have hsumR : (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
      have hchoose : (((Fintype.card V).choose 2 : ℕ) : ℝ) =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right,
          Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num),
          Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
      have := congrArg (Nat.cast (R := ℝ)) hsum
      push_cast at this
      rwa [hchoose] at this
    have h2e : 2 * (#G.edgeFinset : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (#Gᶜ.edgeFinset : ℝ) := by
      linarith [hsumR]
    calc (Fintype.card V : ℝ) ^ 2
        ≤ (r : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) -
            2 * (r : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by linarith [hturanR]
      _ = (r : ℝ) * (2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
          rw [h2e]; ring

/-- Existence of a largest independent finset. -/
theorem exists_max_indep :
    ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) ∧
      ∀ s : Finset V, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) → s.card ≤ I.card := by
  classical
  set ℐ := Finset.univ.filter (fun s : Finset V => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) with hℐ
  have hne : ℐ.Nonempty := ⟨∅, by simp [hℐ]⟩
  obtain ⟨I, hI, hmax⟩ := ℐ.exists_max_image Finset.card hne
  refine ⟨I, (Finset.mem_filter.mp hI).2, fun s hs =>
    hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)⟩

/-- Turán's theorem in independence form: every finite graph has an
independent finset of cardinality at least `n / (d̄ + 1)`, where
`d̄ = 2|E| / n` is the average degree.  This is the Turán step needed to
complete the Lemma E alignment argument (with `lema_E_identity`,
Module6). -/
theorem turan_indep_card_ge_avg_deg :
    ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) ∧
      (Fintype.card V : ℝ) / (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) + 1) ≤
        (I.card : ℝ) := by
  obtain ⟨I, hIindep, hImax⟩ := exists_max_indep (G := G)
  refine ⟨I, hIindep, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
  · have hbound := turan_avg_deg_bound (G := G) hImax
    have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hden : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) := by
      have he : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
      linarith
    have e1 : (Fintype.card V : ℝ) /
        (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) + 1) =
        (Fintype.card V : ℝ) ^ 2 / (2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
      field_simp
    rw [e1, div_le_iff₀ hden]
    exact hbound


end Erdos159
