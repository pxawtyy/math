import Mathlib

open Finset SimpleGraph

namespace Erdos159

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No (not necessarily induced) 4-cycle as a subgraph: there do not exist
distinct opposite vertices `a ≠ c`, `b ≠ d` with `a ∼ b ∼ c ∼ d ∼ a`. -/
def NoC4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Claim 1 (hydrogen pt1): in a C₄-free graph, every vertex of `N(v)` has
at most one neighbour inside `N(v)`; i.e. the induced neighbourhood
`G[N(v)]` has maximum degree ≤ 1. -/
theorem neighbor_unique (h : NoC4 G) {v x y z : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  by_contra hyz
  exact h x y v z (Ne.symm (G.ne_of_adj hx)) hyz
    ⟨hxy, hy.symm, hz, hxz.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a C₄-free graph, two distinct vertices have at most one common
neighbour. -/
theorem common_neighbor_unique (h : NoC4 G) {a b x y : V} (hab : a ≠ b)
    (hx1 : G.Adj a x) (hx2 : G.Adj b x) (hy1 : G.Adj a y) (hy2 : G.Adj b y) :
    x = y := by
  by_contra hxy
  exact h x a y b hxy hab ⟨hx1.symm, hy1, hy2.symm, hx2⟩

/-- Reiman's bound: in a C₄-free graph on `N` vertices,
`∑ w, deg w * (deg w - 1) ≤ N * (N - 1)`. -/
theorem reiman_sum_le (h : NoC4 G) :
    ∑ w : V, G.degree w * (G.degree w - 1) ≤
      Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hcardS :
      (Finset.univ.sigma (fun w => (G.neighborFinset w).offDiag)).card =
        ∑ w : V, G.degree w * (G.degree w - 1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.mul_sub_left_distrib, mul_one]
  have hle : (Finset.univ.sigma (fun w => (G.neighborFinset w).offDiag)).card ≤
      ((Finset.univ : Finset V).offDiag).card := by
    apply Finset.card_le_card_of_injOn (f := fun p : Σ _w : V, V × V => p.2)
    · intro p hp
      have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      rw [Finset.mem_offDiag] at hp2
      rw [Finset.mem_coe, Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hp2.2.2⟩
    · intro p hp q hq hpq
      have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
      rw [Finset.mem_offDiag] at hp2 hq2
      have hpq2 : p.2 = q.2 := hpq
      obtain ⟨w₁, x, y⟩ := p
      obtain ⟨w₂, x', y'⟩ := q
      simp only [Prod.mk.injEq] at hpq2
      obtain ⟨rfl, rfl⟩ := hpq2
      have hne : x ≠ y := hp2.2.2
      have hw : w₁ = w₂ := by
        apply common_neighbor_unique h hne
        · exact ((G.mem_neighborFinset _ _).mp hp2.1).symm
        · exact ((G.mem_neighborFinset _ _).mp hp2.2.1).symm
        · exact ((G.mem_neighborFinset _ _).mp hq2.1).symm
        · exact ((G.mem_neighborFinset _ _).mp hq2.2.1).symm
      subst hw
      rfl
  rw [hcardS] at hle
  have hcard : (Finset.univ.offDiag : Finset (V × V)).card =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
  rwa [hcard] at hle

/-- Corollary: if every vertex has degree at least `δ`, then `δ * (δ - 1) ≤ N - 1`. -/
theorem minDegree_mul_sub_le (h : NoC4 G) {δ : ℕ} (hδ : ∀ w : V, δ ≤ G.degree w)
    (hN : 0 < Fintype.card V) : δ * (δ - 1) ≤ Fintype.card V - 1 := by
  have hsum : Fintype.card V * (δ * (δ - 1)) ≤
      ∑ w : V, G.degree w * (G.degree w - 1) := by
    have h1 : (∑ _w : V, δ * (δ - 1)) ≤
        ∑ w : V, G.degree w * (G.degree w - 1) := by
      apply Finset.sum_le_sum
      intro w _
      exact Nat.mul_le_mul (hδ w) (Nat.sub_le_sub_right (hδ w) 1)
    simpa [Finset.sum_const, Finset.card_univ] using h1
  have hle := le_trans hsum (reiman_sum_le h)
  exact Nat.le_of_mul_le_mul_left hle hN


end Erdos159
