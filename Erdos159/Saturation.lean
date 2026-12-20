import Mathlib
import Erdos159.Basic

open Finset SimpleGraph

namespace Erdos159

section Saturation

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Saturation for an isolated vertex `z ∈ B i`: degree exactly `6` with
exactly one neighbour in every other block (hydrogen pt4, saturation lemma). -/
theorem saturation_isolated (hC4 : NoC4 G) (hδ : ∀ x : V, 6 ≤ G.degree x)
    {v0 : V} {u : Fin 6 → V} {B : Fin 6 → Finset V}
    (hu_inj : Function.Injective u)
    (hv0adj : ∀ i, G.Adj v0 (u i))
    (hBsub : ∀ i, B i ⊆ G.neighborFinset (u i))
    (hBdisj : ∀ i, Disjoint (B i) (insert v0 (G.neighborFinset v0)))
    (hcover : ∀ y : V, y = v0 ∨ y ∈ G.neighborFinset v0 ∨
      y ∈ Finset.univ.image u ∨ y ∈ Finset.univ.biUnion B)
    {i : Fin 6} {z : V} (hz : z ∈ B i)
    (hzne : ∀ y ∈ B i, ¬ G.Adj z y) :
    G.degree z = 6 ∧ ∀ j : Fin 6, j ≠ i → (G.neighborFinset z ∩ B j).card = 1 := by
  classical
  set S := Finset.univ.erase i with hS
  have hz_ui : G.Adj (u i) z := (G.mem_neighborFinset _ _).mp (hBsub i hz)
  have hz_ne_v0 : z ≠ v0 := by
    intro h
    subst h
    exact (Finset.disjoint_left.mp (hBdisj i) hz) (Finset.mem_insert_self _ _)
  have hz_notNv0 : z ∉ G.neighborFinset v0 := by
    intro h
    exact (Finset.disjoint_left.mp (hBdisj i) hz) (Finset.mem_insert.mpr (Or.inr h))
  have hle1 : ∀ j : Fin 6, j ≠ i → (G.neighborFinset z ∩ B j).card ≤ 1 := by
    intro j hji
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    obtain ⟨haz, haB⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbz, hbB⟩ := Finset.mem_inter.mp hb
    have haz' : G.Adj z a := (G.mem_neighborFinset _ _).mp haz
    have hbz' : G.Adj z b := (G.mem_neighborFinset _ _).mp hbz
    have haj : G.Adj (u j) a := (G.mem_neighborFinset _ _).mp (hBsub j haB)
    have hbj : G.Adj (u j) b := (G.mem_neighborFinset _ _).mp (hBsub j hbB)
    have hzuj : z ≠ u j := by
      intro h
      subst h
      exact (Finset.disjoint_left.mp (hBdisj i) hz)
        (Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset _ _).mpr (hv0adj j))))
    by_contra hab
    exact hC4 z a (u j) b hzuj hab ⟨haz', haj.symm, hbj, hbz'.symm⟩
  have hsub : G.neighborFinset z ⊆
      insert (u i) (S.biUnion (fun j => G.neighborFinset z ∩ B j)) := by
    intro y hy
    have hy' : G.Adj z y := (G.mem_neighborFinset _ _).mp hy
    by_cases hyv0 : y = v0
    · subst hyv0
      exact absurd ((G.mem_neighborFinset _ _).mpr hy'.symm) hz_notNv0
    by_cases hyu : y ∈ Finset.univ.image u
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hyu
      by_cases hji : j = i
      · subst hji
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · exfalso
        exact hC4 z (u i) v0 (u j) hz_ne_v0 (fun h => hji (hu_inj h).symm)
          ⟨hz_ui.symm, (hv0adj i).symm, hv0adj j, hy'.symm⟩
    by_cases hyB : y ∈ Finset.univ.biUnion B
    · obtain ⟨j, -, hyBj⟩ := Finset.mem_biUnion.mp hyB
      by_cases hji : j = i
      · subst hji
        exact absurd hy' (hzne y hyBj)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            Finset.mem_inter.mpr ⟨hy, hyBj⟩⟩))
    · exfalso
      rcases hcover y with h | h | h | h
      · exact hyv0 h
      · exact hC4 z y v0 (u i) hz_ne_v0 (fun h => hyu (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, h.symm⟩))
          ⟨hy', ((G.mem_neighborFinset _ _).mp h).symm, hv0adj i, hz_ui⟩
      · exact hyu h
      · exact hyB h
  have hS5 : S.card = 5 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  have hsum_le : (∑ j ∈ S, (G.neighborFinset z ∩ B j).card) ≤ 5 := by
    calc (∑ j ∈ S, (G.neighborFinset z ∩ B j).card)
        ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum (fun j hj =>
          hle1 j (Finset.mem_erase.mp hj).1)
    _ = 5 := by rw [Finset.sum_const, hS5]; simp
  have hcard_le : (G.neighborFinset z).card ≤
      (∑ j ∈ S, (G.neighborFinset z ∩ B j).card) + 1 := by
    calc (G.neighborFinset z).card
        ≤ (insert (u i) (S.biUnion (fun j => G.neighborFinset z ∩ B j))).card :=
          Finset.card_le_card hsub
    _ ≤ (S.biUnion (fun j => G.neighborFinset z ∩ B j)).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ (∑ j ∈ S, (G.neighborFinset z ∩ B j).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
  have hdeg : G.degree z = 6 := by
    have h1 := hδ z
    have h2 : G.degree z ≤ 6 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      omega
    omega
  have hsum_eq : (∑ j ∈ S, (G.neighborFinset z ∩ B j).card) = 5 := by
    have hcard6 : (G.neighborFinset z).card = 6 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg
    omega
  refine ⟨hdeg, ?_⟩
  intro j hji
  have hj1 : (G.neighborFinset z ∩ B j).card ≤ 1 := hle1 j hji
  by_contra hne
  have hj0 : (G.neighborFinset z ∩ B j).card = 0 := by omega
  have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hsplit := Finset.add_sum_erase S (fun j' => (G.neighborFinset z ∩ B j').card) hjS
  have hle4 : (∑ j' ∈ S.erase j, (G.neighborFinset z ∩ B j').card) ≤ 4 := by
    calc (∑ j' ∈ S.erase j, (G.neighborFinset z ∩ B j').card)
        ≤ ∑ _j' ∈ S.erase j, 1 := Finset.sum_le_sum (fun j' hj' =>
          hle1 j' (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1)
    _ = 4 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hjS, hS5]
          simp
  omega

/-- Saturation for a mate vertex `x ∈ B i` with internal mate `m`:
the cross-block neighbour total lies in `{4, 5}`, and a miss in one block
forces degree `6` with exactly one neighbour in every other block. -/
theorem saturation_mates (hC4 : NoC4 G) (hδ : ∀ x : V, 6 ≤ G.degree x)
    {v0 : V} {u : Fin 6 → V} {B : Fin 6 → Finset V}
    (hu_inj : Function.Injective u)
    (hv0adj : ∀ i, G.Adj v0 (u i))
    (hBsub : ∀ i, B i ⊆ G.neighborFinset (u i))
    (hBdisj : ∀ i, Disjoint (B i) (insert v0 (G.neighborFinset v0)))
    (hcover : ∀ y : V, y = v0 ∨ y ∈ G.neighborFinset v0 ∨
      y ∈ Finset.univ.image u ∨ y ∈ Finset.univ.biUnion B)
    {i : Fin 6} {x m : V} (hx : x ∈ B i) (hm : m ∈ B i) (hmate : G.Adj x m)
    (hint : ∀ y ∈ B i, G.Adj x y → y = m) :
    4 ≤ ∑ j ∈ Finset.univ.erase i, (G.neighborFinset x ∩ B j).card ∧
      (∀ k : Fin 6, k ≠ i → (G.neighborFinset x ∩ B k).card = 0 →
        G.degree x = 6 ∧ ∀ j : Fin 6, j ≠ i → j ≠ k →
          (G.neighborFinset x ∩ B j).card = 1) := by
  classical
  set S := Finset.univ.erase i with hS
  have hx_ui : G.Adj (u i) x := (G.mem_neighborFinset _ _).mp (hBsub i hx)
  have hx_ne_v0 : x ≠ v0 := by
    intro h
    subst h
    exact (Finset.disjoint_left.mp (hBdisj i) hx) (Finset.mem_insert_self _ _)
  have hx_notNv0 : x ∉ G.neighborFinset v0 := by
    intro h
    exact (Finset.disjoint_left.mp (hBdisj i) hx) (Finset.mem_insert.mpr (Or.inr h))
  have hle1 : ∀ j : Fin 6, j ≠ i → (G.neighborFinset x ∩ B j).card ≤ 1 := by
    intro j hji
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    obtain ⟨hax, haB⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbx, hbB⟩ := Finset.mem_inter.mp hb
    have hax' : G.Adj x a := (G.mem_neighborFinset _ _).mp hax
    have hbx' : G.Adj x b := (G.mem_neighborFinset _ _).mp hbx
    have haj : G.Adj (u j) a := (G.mem_neighborFinset _ _).mp (hBsub j haB)
    have hbj : G.Adj (u j) b := (G.mem_neighborFinset _ _).mp (hBsub j hbB)
    have hxuj : x ≠ u j := by
      intro h
      subst h
      exact (Finset.disjoint_left.mp (hBdisj i) hx)
        (Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset _ _).mpr (hv0adj j))))
    by_contra hab
    exact hC4 x a (u j) b hxuj hab ⟨hax', haj.symm, hbj, hbx'.symm⟩
  have hsub : G.neighborFinset x ⊆
      insert (u i) (insert m (S.biUnion (fun j => G.neighborFinset x ∩ B j))) := by
    intro y hy
    have hy' : G.Adj x y := (G.mem_neighborFinset _ _).mp hy
    by_cases hyv0 : y = v0
    · subst hyv0
      exact absurd ((G.mem_neighborFinset _ _).mpr hy'.symm) hx_notNv0
    by_cases hyu : y ∈ Finset.univ.image u
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hyu
      by_cases hji : j = i
      · subst hji
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · exfalso
        exact hC4 x (u i) v0 (u j) hx_ne_v0 (fun h => hji (hu_inj h).symm)
          ⟨hx_ui.symm, (hv0adj i).symm, hv0adj j, hy'.symm⟩
    by_cases hyB : y ∈ Finset.univ.biUnion B
    · obtain ⟨j, -, hyBj⟩ := Finset.mem_biUnion.mp hyB
      by_cases hji : j = i
      · subst hji
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inl (hint y hyBj hy'))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            Finset.mem_inter.mpr ⟨hy, hyBj⟩⟩))))
    · exfalso
      rcases hcover y with h | h | h | h
      · exact hyv0 h
      · exact hC4 x y v0 (u i) hx_ne_v0 (fun h => hyu (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, h.symm⟩))
          ⟨hy', ((G.mem_neighborFinset _ _).mp h).symm, hv0adj i, hx_ui⟩
      · exact hyu h
      · exact hyB h
  have hS5 : S.card = 5 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  have hsum_le : (∑ j ∈ S, (G.neighborFinset x ∩ B j).card) ≤ 5 := by
    calc (∑ j ∈ S, (G.neighborFinset x ∩ B j).card)
        ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum (fun j hj =>
          hle1 j (Finset.mem_erase.mp hj).1)
    _ = 5 := by rw [Finset.sum_const, hS5]; simp
  have hcard_le : (G.neighborFinset x).card ≤
      (∑ j ∈ S, (G.neighborFinset x ∩ B j).card) + 2 := by
    calc (G.neighborFinset x).card
        ≤ (insert (u i) (insert m
            (S.biUnion (fun j => G.neighborFinset x ∩ B j)))).card :=
          Finset.card_le_card hsub
    _ ≤ (insert m (S.biUnion (fun j => G.neighborFinset x ∩ B j))).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ ((S.biUnion (fun j => G.neighborFinset x ∩ B j)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ ((∑ j ∈ S, (G.neighborFinset x ∩ B j).card) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right Finset.card_biUnion_le 1) 1
  have hdeg_ge : 6 ≤ G.degree x := hδ x
  have hcard_eq : (G.neighborFinset x).card = G.degree x :=
    SimpleGraph.card_neighborFinset_eq_degree G x
  refine ⟨by omega, ?_⟩
  intro k hki hk0
  have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  have hsplit := Finset.add_sum_erase S (fun j => (G.neighborFinset x ∩ B j).card) hkS
  have hsum_le4 : (∑ j ∈ S, (G.neighborFinset x ∩ B j).card) ≤ 4 := by
    have hle4 : (∑ j ∈ S.erase k, (G.neighborFinset x ∩ B j).card) ≤ 4 := by
      calc (∑ j ∈ S.erase k, (G.neighborFinset x ∩ B j).card)
          ≤ ∑ _j ∈ S.erase k, 1 := Finset.sum_le_sum (fun j hj =>
            hle1 j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1)
      _ = 4 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hkS, hS5]
            simp
    omega
  have hdeg : G.degree x = 6 := by omega
  refine ⟨hdeg, ?_⟩
  intro j hji hjk
  have hj1 : (G.neighborFinset x ∩ B j).card ≤ 1 := hle1 j hji
  by_contra hne
  have hj0 : (G.neighborFinset x ∩ B j).card = 0 := by omega
  have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hsplit2 := Finset.add_sum_erase S (fun j' => (G.neighborFinset x ∩ B j').card) hjS
  have hle3 : (∑ j' ∈ S.erase j, (G.neighborFinset x ∩ B j').card) ≤ 3 := by
    have hkSj : k ∈ S.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    have hsplit3 := Finset.add_sum_erase (S.erase j)
      (fun j' => (G.neighborFinset x ∩ B j').card) hkSj
    rw [hk0] at hsplit3
    have hle3' : (∑ j' ∈ (S.erase j).erase k, (G.neighborFinset x ∩ B j').card) ≤ 3 := by
      calc (∑ j' ∈ (S.erase j).erase k, (G.neighborFinset x ∩ B j').card)
          ≤ ∑ _j' ∈ (S.erase j).erase k, 1 := Finset.sum_le_sum (fun j' hj' =>
            hle1 j' (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).2).1)
      _ = 3 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hkSj,
              Finset.card_erase_of_mem hjS, hS5]
            simp
    omega
  have hsum4 : (∑ j' ∈ S, (G.neighborFinset x ∩ B j').card) = 4 := by omega
  rw [hj0] at hsplit2
  omega

/-- Kernel-D parallel exclusion between two mate pairs: `|E({x1,x2},{y1,y2})| ≤ 1`
given Passo-3 caps and the two parallel-C4 prohibitions. -/
lemma kernel_D_pair_cap (a11 a12 a21 a22 : ℕ)
    (h_p3_x1 : a11 + a12 ≤ 1)
    (h_p3_x2 : a21 + a22 ≤ 1)
    (h_p3_y1 : a11 + a21 ≤ 1)
    (h_p3_y2 : a12 + a22 ≤ 1)
    (h_kd_1 : a11 + a22 ≤ 1)
    (h_kd_2 : a12 + a21 ≤ 1) :
    a11 + a12 + a21 + a22 ≤ 1 := by omega

/-- Corolário global de capacidade entre conjuntos de mates (`|E(M_i, M_j)| ≤ e_i * e_j`):
sendo `P_i` (`P_i.card = e_i`) o `Finset` de pares de mates do bloco `B_i` e
`P_j` (`P_j.card = e_j`) o de `B_j` (`i ≠ j`), a soma total das arestas
cruzadas entre os pares é limitada por `e_i * e_j` (kernel_D_pair_cap somado). -/
theorem mate_cross_edges_le_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P_i : Finset α) (P_j : Finset β) (e_i e_j : ℕ)
    (h_card_i : P_i.card = e_i) (h_card_j : P_j.card = e_j)
    (a11 a12 a21 a22 : α → β → ℕ)
    (h_p3_r1 : ∀ p ∈ P_i, ∀ q ∈ P_j, a11 p q + a12 p q ≤ 1)
    (h_p3_r2 : ∀ p ∈ P_i, ∀ q ∈ P_j, a21 p q + a22 p q ≤ 1)
    (h_p3_c1 : ∀ p ∈ P_i, ∀ q ∈ P_j, a11 p q + a21 p q ≤ 1)
    (h_p3_c2 : ∀ p ∈ P_i, ∀ q ∈ P_j, a12 p q + a22 p q ≤ 1)
    (h_kd_1 : ∀ p ∈ P_i, ∀ q ∈ P_j, a11 p q + a22 p q ≤ 1)
    (h_kd_2 : ∀ p ∈ P_i, ∀ q ∈ P_j, a12 p q + a21 p q ≤ 1) :
    ∑ p ∈ P_i, ∑ q ∈ P_j, (a11 p q + a12 p q + a21 p q + a22 p q) ≤ e_i * e_j := by
  calc ∑ p ∈ P_i, ∑ q ∈ P_j, (a11 p q + a12 p q + a21 p q + a22 p q)
    _ ≤ ∑ _p ∈ P_i, ∑ _q ∈ P_j, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        have hr1 := h_p3_r1 p hp q hq
        have hr2 := h_p3_r2 p hp q hq
        have hc1 := h_p3_c1 p hp q hq
        have hc2 := h_p3_c2 p hp q hq
        have hkd1 := h_kd_1 p hp q hq
        have hkd2 := h_kd_2 p hp q hq
        omega
    _ = P_i.card * P_j.card := by simp
    _ = e_i * e_j := by rw [h_card_i, h_card_j]

/-- Cota quadrática multi-bloco em escala arbitrária `d` (`U : Finset ι`, ex. `U = N1(v)`):
se entre quaisquer dois blocos `u, u' ∈ U` o total de arestas entre mates satisfaz
`edges u u' ≤ e u * e u'` (por `mate_cross_edges_le_mul`), então o total de arestas
entre mates em `U × U` é limitado por `(∑ u ∈ U, e u)^2`. -/
theorem multi_block_mate_capacity_le_sq {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (e : ι → ℕ) (edges : ι → ι → ℕ)
    (h_pair : ∀ u ∈ U, ∀ u' ∈ U, edges u u' ≤ e u * e u') :
    ∑ u ∈ U, ∑ u' ∈ U, edges u u' ≤ (∑ u ∈ U, e u) ^ 2 := by
  calc ∑ u ∈ U, ∑ u' ∈ U, edges u u'
    _ ≤ ∑ u ∈ U, ∑ u' ∈ U, (e u * e u') := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro u' hu'
        exact h_pair u hu u' hu'
    _ = ∑ u ∈ U, (e u * ∑ u' ∈ U, e u') := by
        apply Finset.sum_congr rfl
        intro u _hu
        rw [← Finset.mul_sum]
    _ = (∑ u ∈ U, e u) * (∑ u' ∈ U, e u') := by
        rw [← Finset.sum_mul]
    _ = (∑ u ∈ U, e u) ^ 2 := by
        rw [sq]

/-- Teorema composto ponta-a-ponta (Kernel D local → Cota Quadrática Multi-Bloco):
descarrega automaticamente a hipótese `edges u u' ≤ e u * e u'` de
`multi_block_mate_capacity_le_sq` aplicando `mate_cross_edges_le_mul` em cada par `(u, u') ∈ U × U`. -/
theorem multi_block_mate_capacity_from_kd {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (U : Finset ι) (P : ι → Finset α) (e : ι → ℕ)
    (h_card : ∀ u ∈ U, (P u).card = e u)
    (a11 a12 a21 a22 : ι → ι → α → α → ℕ)
    (h_p3_r1 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a11 u u' p q + a12 u u' p q ≤ 1)
    (h_p3_r2 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a21 u u' p q + a22 u u' p q ≤ 1)
    (h_p3_c1 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a11 u u' p q + a21 u u' p q ≤ 1)
    (h_p3_c2 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a12 u u' p q + a22 u u' p q ≤ 1)
    (h_kd_1 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a11 u u' p q + a22 u u' p q ≤ 1)
    (h_kd_2 : ∀ u ∈ U, ∀ u' ∈ U, ∀ p ∈ P u, ∀ q ∈ P u', a12 u u' p q + a21 u u' p q ≤ 1) :
    ∑ u ∈ U, ∑ u' ∈ U,
      (∑ p ∈ P u, ∑ q ∈ P u', (a11 u u' p q + a12 u u' p q + a21 u u' p q + a22 u u' p q))
      ≤ (∑ u ∈ U, e u) ^ 2 := by
  apply multi_block_mate_capacity_le_sq U e
    (fun u u' => ∑ p ∈ P u, ∑ q ∈ P u', (a11 u u' p q + a12 u u' p q + a21 u u' p q + a22 u u' p q))
  intro u hu u' hu'
  exact mate_cross_edges_le_mul (P u) (P u') (e u) (e u')
    (h_card u hu) (h_card u' hu')
    (a11 u u') (a12 u u') (a21 u u') (a22 u u')
    (h_p3_r1 u hu u' hu') (h_p3_r2 u hu u' hu')
    (h_p3_c1 u hu u' hu') (h_p3_c2 u hu u' hu')
    (h_kd_1 u hu u' hu') (h_kd_2 u hu u' hu')

/-- Autonomous `sig0` block context: blocks `B i` split into isolated `Z i`
and mate finsets `M i`, cross-neighborhood counts `bipEdgesTo`, saturation data. -/
structure Sig0Context (V : Type*) [DecidableEq V] (e : Fin 6 → ℕ) where
  B : Fin 6 → Finset V
  bipEdgesTo : V → Fin 6 → Finset V
  Z : Fin 6 → Finset V
  M : Fin 6 → Finset V
  hB_decomp : ∀ i : Fin 6, B i = Z i ∪ M i
  hdisjZM : ∀ i : Fin 6, Disjoint (Z i) (M i)
  card_B : ∀ i : Fin 6, (B i).card = if i = 5 then 5 else 6
  card_M : ∀ i : Fin 6, (M i).card = 2 * e i
  card_Z : ∀ i : Fin 6, (Z i).card = (if i = 5 then 5 else 6) - 2 * e i
  passo3_le_one : ∀ (i j : Fin 6) (v : V), v ∈ B i → j ≠ i → (bipEdgesTo v j).card ≤ 1
  sat_isolated : ∀ (i j : Fin 6) (v : V),
    v ∈ Z i → j ≠ i → (bipEdgesTo v j).card = 1
  sat_mates : ∀ (i : Fin 6) (v : V), v ∈ M i →
    4 ≤ ∑ j ∈ Finset.univ.erase i, (bipEdgesTo v j).card ∧
    (∀ k : Fin 6, k ≠ i → (bipEdgesTo v k).card = 0 →
      ∀ j : Fin 6, j ≠ i → j ≠ k → (bipEdgesTo v j).card = 1)
  bip_sum_symm : ∀ (i j : Fin 6),
    (∑ x ∈ B i, (bipEdgesTo x j).card) = ∑ y ∈ B j, (bipEdgesTo y i).card
  he6 : e 5 = 0
  he_pos : ∀ i : Fin 6, i ≠ 5 → 1 ≤ e i

/-- Passo A autônomo (ordem isolados → mates → B6): for each block `i ≠ 5`,
the mate-to-`B6` edge count is exactly `2*e i - 1`, some mate misses `B6`
entirely, and that mate saturates every other block. -/
theorem sig0_passo_A_completo {V : Type*} [DecidableEq V] {e : Fin 6 → ℕ}
    (ctx : Sig0Context V e) (i : Fin 6) (hi : i ≠ 5) :
    (∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card) = 2 * e i - 1 ∧
    ∃ b ∈ ctx.M i,
      (ctx.bipEdgesTo b 5).card = 0 ∧
      ∀ j : Fin 6, j ≠ i → j ≠ 5 → (ctx.bipEdgesTo b j).card = 1 := by
  classical
  have hM5 : ctx.M 5 = ∅ := by
    have h := ctx.card_M 5
    rw [ctx.he6] at h
    simp only [Nat.mul_zero] at h
    exact Finset.card_eq_zero.mp h
  -- |E(B i, B 6)| = 5 by double counting against B6 = Z 5
  have hE_B6 : (∑ x ∈ ctx.B i, (ctx.bipEdgesTo x 5).card) = 5 := by
    rw [ctx.bip_sum_symm]
    have h5eq : ∀ w ∈ ctx.B 5, (ctx.bipEdgesTo w i).card = 1 := by
      intro w hw
      have hwZ : w ∈ ctx.Z 5 := by
        have h2 : w ∈ ctx.Z 5 ∪ ctx.M 5 := by rwa [ctx.hB_decomp 5] at hw
        rcases Finset.mem_union.mp h2 with h | h
        · exact h
        · rw [hM5] at h
          exact absurd h (Finset.notMem_empty w)
      exact ctx.sat_isolated 5 i w hwZ hi
    have hB5card : (ctx.B 5).card = 5 := by
      have h1 := ctx.card_Z 5
      simp only [if_pos rfl, ctx.he6, Nat.mul_zero, Nat.sub_zero, if_true] at h1
      rw [ctx.hB_decomp 5, hM5, Finset.union_empty, h1]
    calc (∑ y ∈ ctx.B 5, (ctx.bipEdgesTo y i).card)
        = ∑ _y ∈ ctx.B 5, 1 :=
          Finset.sum_congr rfl (fun w hw => h5eq w hw)
      _ = 5 := by
          simp only [Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one, hB5card]
  -- split the sum over B i into isolated and mate parts
  have hsplit : (∑ x ∈ ctx.B i, (ctx.bipEdgesTo x 5).card) =
      (∑ x ∈ ctx.Z i, (ctx.bipEdgesTo x 5).card) +
      (∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card) := by
    conv_lhs => rw [ctx.hB_decomp i]
    rw [Finset.sum_union (ctx.hdisjZM i)]
  have hZi : (∑ x ∈ ctx.Z i, (ctx.bipEdgesTo x 5).card) = (ctx.Z i).card := by
    calc (∑ x ∈ ctx.Z i, (ctx.bipEdgesTo x 5).card)
        = ∑ _x ∈ ctx.Z i, 1 :=
          Finset.sum_congr rfl (fun x hx => ctx.sat_isolated i 5 x hx (Ne.symm hi))
      _ = (ctx.Z i).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_mates : (∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card) = 2 * e i - 1 := by
    have h1 := ctx.card_Z i
    have hpos := ctx.he_pos i hi
    rw [if_neg hi] at h1
    have h2 : (ctx.Z i).card + (∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card) = 5 := by
      have h3 := hE_B6
      rw [hsplit, hZi] at h3
      exact h3
    rw [h1] at h2
    have hBcard := ctx.card_B i
    rw [if_neg hi] at hBcard
    have hdecomp_card : (ctx.B i).card = (ctx.Z i).card + (ctx.M i).card := by
      rw [ctx.hB_decomp i, Finset.card_union_of_disjoint (ctx.hdisjZM i)]
    have hmc := ctx.card_M i
    omega
  refine ⟨hsum_mates, ?_⟩
  -- pigeonhole: some mate misses B6
  by_contra hcon
  push_neg at hcon
  have hge : ∀ x ∈ ctx.M i, 1 ≤ (ctx.bipEdgesTo x 5).card := by
    intro x hx
    by_contra hlt
    push_neg at hlt
    have hz : (ctx.bipEdgesTo x 5).card = 0 := Nat.lt_one_iff.mp hlt
    obtain ⟨j, hji, hj5, hjne⟩ := hcon x hx hz
    exact hjne ((ctx.sat_mates i x hx).2 5 (Ne.symm hi) hz j hji hj5)
  have hle : (ctx.M i).card ≤ ∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card := by
    calc (ctx.M i).card
        = ∑ _x ∈ ctx.M i, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ ctx.M i, (ctx.bipEdgesTo x 5).card :=
          Finset.sum_le_sum hge
  have hmc := ctx.card_M i
  have hpos := ctx.he_pos i hi
  omega

/-- Derivação das 6 desigualdades locais (Passo 3 em linhas/colunas + Kernel D nas diagonais)
e da cota `≤ 1` diretamente a partir da condição concreta de ausência de `C4` (`adj w1 w2 + ... ≤ 3`)
usando os centros `u_i, u_j ∈ N1(v0)` dos blocos `B_i, B_j` e as arestas de mate `x1~x2`, `y1~y2`. -/
theorem c4_free_implies_kd_six
    (a_x1_y1 a_x1_y2 a_x2_y1 a_x2_y2 : ℕ)
    (a_ui_x1 a_ui_x2 a_uj_y1 a_uj_y2 a_x1_x2 a_y1_y2 : ℕ)
    (h_centers : a_ui_x1 = 1 ∧ a_ui_x2 = 1 ∧ a_uj_y1 = 1 ∧ a_uj_y2 = 1)
    (h_mates : a_x1_x2 = 1 ∧ a_y1_y2 = 1)
    (h_c4_r1 : a_x1_y1 + a_uj_y1 + a_uj_y2 + a_x1_y2 ≤ 3)
    (h_c4_r2 : a_x2_y1 + a_uj_y1 + a_uj_y2 + a_x2_y2 ≤ 3)
    (h_c4_c1 : a_x1_y1 + a_ui_x1 + a_ui_x2 + a_x2_y1 ≤ 3)
    (h_c4_c2 : a_x1_y2 + a_ui_x1 + a_ui_x2 + a_x2_y2 ≤ 3)
    (h_c4_d1 : a_x1_y1 + a_y1_y2 + a_x2_y2 + a_x1_x2 ≤ 3)
    (h_c4_d2 : a_x1_y2 + a_y1_y2 + a_x2_y1 + a_x1_x2 ≤ 3) :
    (a_x1_y1 + a_x1_y2 ≤ 1) ∧
      (a_x2_y1 + a_x2_y2 ≤ 1) ∧
      (a_x1_y1 + a_x2_y1 ≤ 1) ∧
      (a_x1_y2 + a_x2_y2 ≤ 1) ∧
      (a_x1_y1 + a_x2_y2 ≤ 1) ∧
      (a_x1_y2 + a_x2_y1 ≤ 1) ∧
      (a_x1_y1 + a_x1_y2 + a_x2_y1 + a_x2_y2 ≤ 1) := by
  omega

/-- Versão multi-déficit / multi-centro da saturação de mates:
se `M_i` tem déficit `d` de arestas para um bloco `B_k` (`∑ x ∈ M_i, b_to_k x + d ≤ M_i.card`),
então o subconjunto de vértices de `M_i` sem aresta para `B_k` tem tamanho `≥ d`. -/
theorem multi_deficit_mates_card {V : Type*} [DecidableEq V]
    (M_i : Finset V) (b_to_k : V → ℕ) (d : ℕ)
    (h_def : ∑ x ∈ M_i, b_to_k x + d ≤ M_i.card) :
    d ≤ (M_i.filter (fun x => b_to_k x = 0)).card := by
  have h_part := Finset.card_filter_add_card_filter_not (s := M_i) (p := fun x => b_to_k x = 0)
  have h_le_sum : (M_i.filter (fun x => ¬b_to_k x = 0)).card ≤ ∑ x ∈ M_i, b_to_k x := by
    calc (M_i.filter (fun x => ¬b_to_k x = 0)).card
      _ = ∑ _x ∈ M_i.filter (fun x => ¬b_to_k x = 0), 1 := by simp
      _ ≤ ∑ x ∈ M_i.filter (fun x => ¬b_to_k x = 0), b_to_k x := by
          apply Finset.sum_le_sum
          intro x hx
          have hne : b_to_k x ≠ 0 := (Finset.mem_filter.mp hx).2
          exact Nat.one_le_iff_ne_zero.mpr hne
      _ ≤ ∑ x ∈ M_i, b_to_k x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- (c & Secundária) Saturação condicional em lote e transferência de fluxo em escala arbitrária `U : Finset ι`:
Se `M_i` tem déficit `d` de arestas para um bloco `k` (`∑ x ∈ M_i, b x k + d ≤ M_i.card`) e
vale a saturação condicional por vértice (`b x k = 0 → ∀ j ∈ U, j ≠ i → j ≠ k → b x j = 1`),
então o subconjunto `S0` de mates sem aresta para `k` satisfaz:
(1) `d ≤ S0.card` (via `multi_deficit_mates_card`);
(2) saturação condicional individual: `∀ x ∈ S0, ∀ j ∈ U \ {i, k}, b x j = 1`; e
(3) transferência de fluxo para os demais blocos: `∀ j ∈ U \ {i, k}, d ≤ ∑ x ∈ M_i, b x j`. -/
theorem multi_deficit_conditional_saturation {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (U : Finset ι) (i k : ι) (M_i : Finset V) (b : V → ι → ℕ) (d : ℕ)
    (h_def : ∑ x ∈ M_i, b x k + d ≤ M_i.card)
    (h_cond : ∀ x ∈ M_i, b x k = 0 → ∀ j ∈ U, j ≠ i → j ≠ k → b x j = 1) :
    d ≤ (M_i.filter (fun x => b x k = 0)).card ∧
    (∀ x ∈ M_i.filter (fun x => b x k = 0), ∀ j ∈ U, j ≠ i → j ≠ k → b x j = 1) ∧
    (∀ j ∈ U, j ≠ i → j ≠ k → d ≤ ∑ x ∈ M_i, b x j) := by
  have h_card : d ≤ (M_i.filter (fun x => b x k = 0)).card :=
    multi_deficit_mates_card M_i (fun x => b x k) d h_def
  have h_sat : ∀ x ∈ M_i.filter (fun x => b x k = 0), ∀ j ∈ U, j ≠ i → j ≠ k → b x j = 1 := by
    intro x hx j hj hji hjk
    have hxM := (Finset.mem_filter.mp hx).1
    have hx0 := (Finset.mem_filter.mp hx).2
    exact h_cond x hxM hx0 j hj hji hjk
  refine ⟨h_card, h_sat, ?_⟩
  intro j hj hji hjk
  calc d
    _ ≤ (M_i.filter (fun x => b x k = 0)).card := h_card
    _ = ∑ _x ∈ M_i.filter (fun x => b x k = 0), 1 := by simp
    _ = ∑ x ∈ M_i.filter (fun x => b x k = 0), b x j := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (h_sat x hx j hj hji hjk).symm
    _ ≤ ∑ x ∈ M_i, b x j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- (Opcional — Fecho simétrico do Regime I em escala `U : Finset ι`):
Somando a 3ª cláusula de `multi_deficit_conditional_saturation` sobre todos os blocos
externos `j ∈ (U.erase i).erase k`, um déficit `d` de `M_i` para o bloco `k` força um
fluxo total de pelo menos `((U.erase i).erase k).card * d` arestas de `M_i` para `U \ {i, k}`. -/
theorem multi_deficit_total_flow_ge {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (U : Finset ι) (i k : ι) (M_i : Finset V) (b : V → ι → ℕ) (d : ℕ)
    (h_def : ∑ x ∈ M_i, b x k + d ≤ M_i.card)
    (h_cond : ∀ x ∈ M_i, b x k = 0 → ∀ j ∈ U, j ≠ i → j ≠ k → b x j = 1) :
    ((U.erase i).erase k).card * d ≤
      ∑ j ∈ (U.erase i).erase k, ∑ x ∈ M_i, b x j := by
  have h_step := (multi_deficit_conditional_saturation U i k M_i b d h_def h_cond).2.2
  calc ((U.erase i).erase k).card * d
    _ = ∑ _j ∈ (U.erase i).erase k, d := by simp
    _ ≤ ∑ j ∈ (U.erase i).erase k, ∑ x ∈ M_i, b x j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hj_er : j ∈ U.erase i := (Finset.mem_erase.mp hj).2
        have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
        have hjU : j ∈ U := (Finset.mem_erase.mp hj_er).2
        exact h_step j hjU hji hjk

end Saturation

end Erdos159
