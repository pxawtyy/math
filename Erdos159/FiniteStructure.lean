import Mathlib

open Finset SimpleGraph

namespace Erdos159

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Lemma 10 (max‑degree bound, hydrogen pt2 turn 3)**: in a `C₄`‑free
graph (encoded by common‑neighbour uniqueness `hC4`) on `41` vertices
with minimum degree at least `6`, every vertex has degree at most `8`.
Proof: for `u` of degree `d`, the sets `N(w) ∖ N[u]` (`w ∈ N(u)`) are
pairwise disjoint inside `V ∖ N[u]` (two common neighbours would close a
`C₄`), each has size `deg(w) - 1 - deg_{N(u)}(w) ≥ 5 - deg_{N(u)}(w)`, and
`deg_{N(u)}(w) ≤ 1` (a matching inside `N(u)`).  Summing:
`5d - Σ deg_{N(u)} ≤ 40 - d` with `Σ deg_{N(u)} ≤ d`, hence `5d ≤ 40`. -/
theorem c4free_max_degree_le_eight
    (hC4 : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (hcard : Fintype.card V = 41) (hδ : ∀ v : V, 6 ≤ G.degree v) (u : V) :
    G.degree u ≤ 8 := by
  classical
  set N := G.neighborFinset u with hN
  have huN : u ∉ N := by
    rw [hN, SimpleGraph.mem_neighborFinset]
    exact fun h => (G.ne_of_adj h) rfl
  have hcardN : N.card = G.degree u := by
    rw [hN, SimpleGraph.card_neighborFinset_eq_degree]
  -- the sets `T w = N(w) \ N[u]`
  set T : V → Finset V := fun w => G.neighborFinset w \ insert u N with hT
  -- internal degree of `w` inside `N(u)` is at most `1`
  have hint1 : ∀ w ∈ N, ((G.neighborFinset w ∩ N).card : ℤ) ≤ 1 := by
    intro w hw
    have hle : (G.neighborFinset w ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro x y hx hy
      rw [Finset.mem_inter] at hx hy
      obtain ⟨hxw, hxN⟩ := hx
      obtain ⟨hyw, hyN⟩ := hy
      have hadjwx : G.Adj w x := (G.mem_neighborFinset w x).mp hxw
      have hadjwy : G.Adj w y := (G.mem_neighborFinset w y).mp hyw
      have hxN' : G.Adj u x := (G.mem_neighborFinset u x).mp hxN
      have hyN' : G.Adj u y := (G.mem_neighborFinset u y).mp hyN
      by_contra hne
      have hwu : w = u := hC4 hne hadjwx.symm hadjwy.symm hxN'.symm hyN'.symm
      exact (G.ne_of_adj (G.mem_neighborFinset u w |>.mp hw)) hwu.symm
    exact_mod_cast hle
  -- cardinality of `T w` in ℤ
  have hTcard : ∀ w ∈ N, ((T w).card : ℤ) =
      (G.degree w : ℤ) - (1 + ((G.neighborFinset w ∩ N).card : ℤ)) := by
    intro w hw
    have hadjwu : G.Adj w u := ((G.mem_neighborFinset u w).mp hw).symm
    have hinter : G.neighborFinset w ∩ insert u N = insert u (G.neighborFinset w ∩ N) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, rfl | hxN⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hadj, hxN⟩
      · rintro (rfl | ⟨hadj, hxN⟩)
        · exact ⟨hadjwu, Or.inl rfl⟩
        · exact ⟨hadj, Or.inr hxN⟩
    have hcard_inter : (G.neighborFinset w ∩ insert u N).card =
        (G.neighborFinset w ∩ N).card + 1 := by
      rw [hinter, Finset.card_insert_of_notMem]
      simp [Finset.mem_inter, huN]
    have hle : (G.neighborFinset w ∩ N).card + 1 ≤ G.degree w := by
      rw [← hcard_inter, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    have hnat : (T w).card = G.degree w - ((G.neighborFinset w ∩ N).card + 1) := by
      rw [hT, Finset.card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      rw [Finset.inter_comm, hcard_inter]
    have hcast : ((T w).card : ℤ) =
        ((G.degree w - ((G.neighborFinset w ∩ N).card + 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hcast, Nat.cast_sub hle]
    push_cast
    ring
  -- sum over the sigma finset is at most `40 - d`
  have hdle : G.degree u ≤ 40 := by
    have h1 := Finset.card_le_card (Finset.subset_univ (insert u N))
    rw [Finset.card_univ, hcard, Finset.card_insert_of_notMem huN, hcardN] at h1
    omega
  have hsum_nat : ∑ w ∈ N, (T w).card ≤ 40 - G.degree u := by
    have h1 : (N.sigma T).card ≤ #(Finset.univ \ insert u N) := by
      apply Finset.card_le_card_of_injOn (f := fun p : Σ _w : V, V => p.2)
      · intro p hp
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        rw [hT, Finset.mem_sdiff] at hp2
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp2.2⟩)
      · intro p hp q hq hpq
        have hp1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).1
        have hq1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).1
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
        rw [hT, Finset.mem_sdiff] at hp2 hq2
        have hadj1 : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp hp2.1
        have hadj2 : G.Adj q.1 q.2 := (G.mem_neighborFinset q.1 q.2).mp hq2.1
        have hpu : G.Adj p.1 u := ((G.mem_neighborFinset u p.1).mp hp1).symm
        have hqu : G.Adj q.1 u := ((G.mem_neighborFinset u q.1).mp hq1).symm
        have hpq2 : p.2 = q.2 := hpq
        obtain ⟨w1, x1⟩ := p
        obtain ⟨w2, x2⟩ := q
        simp only at hpq2
        subst hpq2
        by_contra hne
        have hne' : w1 ≠ w2 := by
          intro h
          apply hne
          rw [h]
        have hxu : x1 = u := hC4 hne' hadj1 hadj2 hpu hqu
        exact hp2.2 (hxu ▸ Finset.mem_insert_self u N)
    rw [Finset.card_sigma] at h1
    have h2 : #(Finset.univ \ insert u N) = 40 - G.degree u := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem huN, hcardN]
      omega
    omega
  -- combine in ℤ
  have hsumT : (∑ w ∈ N, ((T w).card : ℤ)) ≤ 40 - (G.degree u : ℤ) := by
    have hcast : ((∑ w ∈ N, (T w).card : ℕ) : ℤ) ≤ ((40 - G.degree u : ℕ) : ℤ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_sum] at hcast
    rwa [Nat.cast_sub hdle, Nat.cast_ofNat] at hcast
  have hsum_eq : (∑ w ∈ N, ((T w).card : ℤ)) =
      (∑ w ∈ N, (G.degree w : ℤ)) - (G.degree u : ℤ) -
        (∑ w ∈ N, ((G.neighborFinset w ∩ N).card : ℤ)) := by
    rw [Finset.sum_congr rfl (fun w hw => hTcard w hw)]
    simp only [sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hconst : (∑ _w ∈ N, (1 : ℤ)) = (G.degree u : ℤ) := by
      simp [Finset.sum_const, hcardN]
    rw [hconst]
  have hdeg_sum : (6 : ℤ) * (G.degree u : ℤ) ≤ ∑ w ∈ N, (G.degree w : ℤ) := by
    have h := Finset.sum_le_sum (s := N) (f := fun _ => (6 : ℤ)) (g := fun w => (G.degree w : ℤ))
      (fun w _ => by exact_mod_cast hδ w)
    simp only [Finset.sum_const, hcardN, nsmul_eq_mul] at h
    linarith [h]
  have hint_sum : (∑ w ∈ N, ((G.neighborFinset w ∩ N).card : ℤ)) ≤ (G.degree u : ℤ) := by
    have h := Finset.sum_le_sum (s := N)
      (f := fun w => ((G.neighborFinset w ∩ N).card : ℤ)) (g := fun _ => (1 : ℤ))
      (fun w hw => hint1 w hw)
    simp only [Finset.sum_const, hcardN, nsmul_eq_mul, mul_one] at h
    exact h
  have hfin : (G.degree u : ℤ) ≤ 8 := by linarith [hsumT, hsum_eq, hdeg_sum, hint_sum]
  exact_mod_cast hfin

/-- Equality case of Lemma 10 (hydrogen pt2 turn 5, Corollary 14 core):
in a `C₄`‑free graph on `41` vertices with minimum degree at least `6`,
every neighbour `w` of a degree‑`8` vertex `u` has degree exactly `6` and
exactly one neighbour inside `N(u)` (so `N(u)` induces a perfect matching
`4K₂`).  Proof: all inequalities in `c4free_max_degree_le_eight` must be
equalities. -/
theorem c4free_deg8_equality_rules
    (hC4 : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (hcard : Fintype.card V = 41) (hδ : ∀ v : V, 6 ≤ G.degree v) {u : V}
    (hdeg8 : G.degree u = 8) :
    ∀ w ∈ G.neighborFinset u, G.degree w = 6 ∧
      (G.neighborFinset w ∩ G.neighborFinset u).card = 1 := by
  classical
  set N := G.neighborFinset u with hN
  have huN : u ∉ N := by
    rw [hN, SimpleGraph.mem_neighborFinset]
    exact fun h => (G.ne_of_adj h) rfl
  have hcardN : N.card = G.degree u := by
    rw [hN, SimpleGraph.card_neighborFinset_eq_degree]
  have hcardN8 : N.card = 8 := by rw [hcardN, hdeg8]
  set T : V → Finset V := fun w => G.neighborFinset w \ insert u N with hT
  have hint1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card ≤ 1 := by
    intro w hw
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_inter] at hx hy
    obtain ⟨hxw, hxN⟩ := hx
    obtain ⟨hyw, hyN⟩ := hy
    have hadjwx : G.Adj w x := (G.mem_neighborFinset w x).mp hxw
    have hadjwy : G.Adj w y := (G.mem_neighborFinset w y).mp hyw
    have hxN' : G.Adj u x := (G.mem_neighborFinset u x).mp hxN
    have hyN' : G.Adj u y := (G.mem_neighborFinset u y).mp hyN
    by_contra hne
    have hwu : w = u := hC4 hne hadjwx.symm hadjwy.symm hxN'.symm hyN'.symm
    exact (G.ne_of_adj (G.mem_neighborFinset u w |>.mp hw)) hwu.symm
  have hTnat : ∀ w ∈ N, (T w).card =
      G.degree w - ((G.neighborFinset w ∩ N).card + 1) := by
    intro w hw
    have hadjwu : G.Adj w u := ((G.mem_neighborFinset u w).mp hw).symm
    have hinter : G.neighborFinset w ∩ insert u N = insert u (G.neighborFinset w ∩ N) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, rfl | hxN⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hadj, hxN⟩
      · rintro (rfl | ⟨hadj, hxN⟩)
        · exact ⟨hadjwu, Or.inl rfl⟩
        · exact ⟨hadj, Or.inr hxN⟩
    have hcard_inter : (G.neighborFinset w ∩ insert u N).card =
        (G.neighborFinset w ∩ N).card + 1 := by
      rw [hinter, Finset.card_insert_of_notMem]
      simp [Finset.mem_inter, huN]
    rw [hT, Finset.card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    rw [Finset.inter_comm, hcard_inter]
  have hdle : G.degree u ≤ 40 := by
    have h1 := Finset.card_le_card (Finset.subset_univ (insert u N))
    rw [Finset.card_univ, hcard, Finset.card_insert_of_notMem huN, hcardN] at h1
    omega
  have hsum_nat : ∑ w ∈ N, (T w).card ≤ 40 - G.degree u := by
    have h1 : (N.sigma T).card ≤ #(Finset.univ \ insert u N) := by
      apply Finset.card_le_card_of_injOn (f := fun p : Σ _w : V, V => p.2)
      · intro p hp
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        rw [hT, Finset.mem_sdiff] at hp2
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp2.2⟩)
      · intro p hp q hq hpq
        have hp1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).1
        have hq1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).1
        have hp2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
        have hq2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
        rw [hT, Finset.mem_sdiff] at hp2 hq2
        have hadj1 : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp hp2.1
        have hadj2 : G.Adj q.1 q.2 := (G.mem_neighborFinset q.1 q.2).mp hq2.1
        have hpu : G.Adj p.1 u := ((G.mem_neighborFinset u p.1).mp hp1).symm
        have hqu : G.Adj q.1 u := ((G.mem_neighborFinset u q.1).mp hq1).symm
        have hpq2 : p.2 = q.2 := hpq
        obtain ⟨w1, x1⟩ := p
        obtain ⟨w2, x2⟩ := q
        simp only at hpq2
        subst hpq2
        by_contra hne
        have hne' : w1 ≠ w2 := by
          intro h
          apply hne
          rw [h]
        have hxu : x1 = u := hC4 hne' hadj1 hadj2 hpu hqu
        exact hp2.2 (hxu ▸ Finset.mem_insert_self u N)
    rw [Finset.card_sigma] at h1
    have h2 : #(Finset.univ \ insert u N) = 40 - G.degree u := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem huN, hcardN]
      omega
    omega
  have hge4 : ∀ w ∈ N, 4 ≤ (T w).card := by
    intro w hw
    have h1 := hint1 w hw
    have h2 := hTnat w hw
    have h3 := hδ w
    omega
  have hsum32 : ∑ w ∈ N, (T w).card = 32 := by
    apply le_antisymm
    · omega
    · calc (32 : ℕ) = ∑ _w ∈ N, 4 := by simp [Finset.sum_const, hcardN8]
        _ ≤ ∑ w ∈ N, (T w).card := Finset.sum_le_sum hge4
  have hterm : ∀ w ∈ N, (T w).card = 4 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := N) (f := fun _ => 4)
      (g := fun w => (T w).card) hge4).mp (by simp [Finset.sum_const, hcardN8, hsum32])
    exact fun w hw => (h w hw).symm
  intro w hw
  have hTw := hterm w hw
  have h1 := hint1 w hw
  have h2 := hTnat w hw
  have h3 := hδ w
  constructor <;> omega

/-- Degree in the induced neighbourhood subgraph (hydrogen pt2 turn 8
target): for `x ∈ N(u)`, `deg_{G[N(u)]}(x) = #(N(x) ∩ N(u))`. -/
theorem neighbor_induce_degree_eq (u : V) (x : ↥(G.neighborFinset u : Set V)) :
    (G.induce (G.neighborFinset u : Set V)).degree x =
      (G.neighborFinset x.val ∩ G.neighborFinset u).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun b _ => b.val)
  · intro b hb
    have hb2 : (G.induce (G.neighborFinset u : Set V)).Adj x b :=
      ((G.induce (G.neighborFinset u : Set V)).mem_neighborFinset x b).mp hb
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.val b.val).mpr hb2,
      Finset.mem_coe.mp b.property⟩
  · exact Subtype.val_injective.injOn
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    exact ⟨⟨y, Finset.mem_coe.mpr hy2⟩,
      ((G.induce (G.neighborFinset u : Set V)).mem_neighborFinset x
        ⟨y, Finset.mem_coe.mpr hy2⟩).mpr
        ((G.mem_neighborFinset x.val y).mp hy1), rfl⟩

/-- Handshaking in the neighbourhood of `u` (hydrogen pt2 turn 8 target):
`Σ_{w∈N(u)} #(N(w) ∩ N(u)) = 2·|E(G[N(u)])|`. -/
theorem neighbor_induce_handshaking (u : V) :
    ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.neighborFinset u).card =
      2 * (G.induce (G.neighborFinset u : Set V)).edgeFinset.card := by
  classical
  calc ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.neighborFinset u).card
      = ∑ x ∈ (G.neighborFinset u).attach,
          (G.neighborFinset x.val ∩ G.neighborFinset u).card :=
        (Finset.sum_attach _ _).symm
    _ = ∑ x : ↥(G.neighborFinset u : Set V),
          (G.induce (G.neighborFinset u : Set V)).degree x := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_congr rfl (fun x _ => (neighbor_induce_degree_eq u x).symm)
    _ = 2 * (G.induce (G.neighborFinset u : Set V)).edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges _

/-- In a degree‑`8` vertex of a `C₄`‑free graph on `41` vertices with
`δ ≥ 6`, the induced neighbourhood has exactly `4` edges (a perfect
matching `4K₂`). -/
theorem c4free_deg8_neighbor_induce_card_edges
    (hN : Fintype.card V = 41)
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hδ : ∀ w : V, 6 ≤ G.degree w)
    {u : V} (hu : G.degree u = 8) :
    (G.induce (G.neighborFinset u : Set V)).edgeFinset.card = 4 := by
  classical
  have hC4u : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y := by
    intro a b x y hab hx1 hx2 hy1 hy2
    have hcard := hc4 a b hab
    rw [Finset.card_le_one_iff] at hcard
    exact hcard (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hx1,
        (G.mem_neighborFinset b x).mpr hx2⟩)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hy1,
        (G.mem_neighborFinset b y).mpr hy2⟩)
  have hsum := neighbor_induce_handshaking (G := G) u
  have hterm : ∀ w ∈ G.neighborFinset u,
      (G.neighborFinset w ∩ G.neighborFinset u).card = 1 :=
    fun w hw => (c4free_deg8_equality_rules hC4u hN hδ hu w hw).2
  have hsum8 : ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.neighborFinset u).card = 8 := by
    rw [Finset.sum_congr rfl (fun w hw => hterm w hw)]
    simp [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hu]
  omega

/-- Global degree count (hydrogen pt2 turn 10, §4.2): in a `C₄`‑free graph
on `41` vertices with `δ ≥ 6` and at most `133` edges, the number of
degree‑`7` vertices plus twice the number of degree‑`8` vertices is at
most `20`. Proof: `Σ deg = 2|E| ≤ 266` while `Σ deg = 6·41 + Σ(deg − 6)`
and each degree‑`7` (resp. `8`) vertex contributes at least `1` (resp. `2`)
to the excess sum. -/
theorem c4free_deg7_deg8_excess_le_twenty
    (hN : Fintype.card V = 41)
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hδ : ∀ w : V, 6 ≤ G.degree w)
    (hE : G.edgeFinset.card ≤ 133) :
    (Finset.univ.filter fun v : V => G.degree v = 7).card +
      2 * (Finset.univ.filter fun v : V => G.degree v = 8).card ≤ 20 := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  set A := Finset.univ.filter (fun v : V => G.degree v = 7) with hA
  set B := Finset.univ.filter (fun v : V => G.degree v = 8) with hB
  have hpt : ∀ v : V, (if G.degree v = 7 then 1 else 0) +
      (if G.degree v = 8 then 2 else 0) ≤ G.degree v - 6 := by
    intro v
    by_cases h7 : G.degree v = 7
    · have h8 : ¬ G.degree v = 8 := by omega
      rw [if_pos h7, if_neg h8]; omega
    · by_cases h8 : G.degree v = 8
      · rw [if_neg h7, if_pos h8]; omega
      · rw [if_neg h7, if_neg h8]; exact Nat.zero_le _
  have hle1 : ∑ v ∈ Finset.univ, ((if G.degree v = 7 then (1 : ℕ) else 0) +
        (if G.degree v = 8 then (2 : ℕ) else 0)) ≤
      ∑ v ∈ Finset.univ, (G.degree v - 6) :=
    Finset.sum_le_sum fun v _ => hpt v
  have hdeg : ∀ v : V, G.degree v = 6 + (G.degree v - 6) :=
    fun v => (Nat.add_sub_cancel' (hδ v)).symm
  have hsum2 : ∑ v ∈ Finset.univ, G.degree v =
      246 + ∑ v ∈ Finset.univ, (G.degree v - 6) := by
    rw [Finset.sum_congr rfl (fun v _ => hdeg v), Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_univ, hN]
  have hAcard : ∑ v ∈ Finset.univ, (if G.degree v = 7 then (1 : ℕ) else 0) = A.card := by
    rw [Finset.sum_boole]
    simp only [hA, Nat.cast_id]
  have hBcard : ∑ v ∈ Finset.univ, (if G.degree v = 8 then (2 : ℕ) else 0) = 2 * B.card := by
    have h2 : ∀ v : V, (if G.degree v = 8 then (2 : ℕ) else 0) =
        2 * (if G.degree v = 8 then (1 : ℕ) else 0) := by
      intro v
      by_cases h : G.degree v = 8 <;> simp [h]
    rw [Finset.sum_congr rfl (fun v _ => h2 v), ← Finset.mul_sum, Finset.sum_boole]
    simp only [hB, Nat.cast_id]
  rw [Finset.sum_add_distrib, hAcard, hBcard] at hle1
  omega

/-- The blocks `Y_i = N(i) ∩ (V ∖ N[v₀])` for `i ∈ N(v₀)` are pairwise
disjoint (hydrogen pt2 turn 10, §4.2): `v₀` is already the unique common
neighbour of any two distinct `i, j ∈ N(v₀)`. -/
theorem c4free_Y_blocks_pairwise_disjoint
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (v0 : V) :
    ((G.neighborFinset v0 : Set V)).PairwiseDisjoint
      (fun i => ((G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)) : Finset V) : Set V)) := by
  classical
  intro i hi j hj hij
  rw [Finset.mem_coe] at hi hj
  have hAi : G.Adj v0 i := (G.mem_neighborFinset v0 i).mp hi
  have hAj : G.Adj v0 j := (G.mem_neighborFinset v0 j).mp hj
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  intro w hw hwj
  rw [Finset.mem_coe, Finset.mem_inter] at hw hwj
  obtain ⟨hwi, hwout⟩ := hw
  obtain ⟨hwj', -⟩ := hwj
  rw [Finset.mem_sdiff] at hwout
  have hwne : w ≠ v0 := fun h => hwout.2 (Finset.mem_insert.mpr (Or.inl h))
  have hmem1 : v0 ∈ G.neighborFinset i ∩ G.neighborFinset j :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i v0).mpr hAi.symm,
      (G.mem_neighborFinset j v0).mpr hAj.symm⟩
  have hmem2 : w ∈ G.neighborFinset i ∩ G.neighborFinset j :=
    Finset.mem_inter.mpr ⟨hwi, hwj'⟩
  have hcard := hc4 i j hij
  rw [Finset.card_le_one_iff] at hcard
  exact hwne (hcard hmem2 hmem1)

/-- No edges between paired blocks (hydrogen pt2 turn 10, §4.2): if
`i ~ j` with `i, j ∈ N(v₀)`, there is no edge between `Y_i` and `Y_j`,
for such an edge would give `i` and `w ∈ Y_j` the two distinct common
neighbours `j` and `u ∈ Y_i`. -/
theorem c4free_paired_X_blocks_no_edges
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    {v0 i j u w : V} (hi : i ∈ G.neighborFinset v0) (hj : j ∈ G.neighborFinset v0)
    (hij : G.Adj i j)
    (hu : u ∈ G.neighborFinset i ∩ (Finset.univ \ insert v0 (G.neighborFinset v0)))
    (hw : w ∈ G.neighborFinset j ∩ (Finset.univ \ insert v0 (G.neighborFinset v0))) :
    ¬ G.Adj u w := by
  classical
  obtain ⟨hui, huout⟩ := Finset.mem_inter.mp hu
  obtain ⟨hwj, hwout⟩ := Finset.mem_inter.mp hw
  rw [Finset.mem_sdiff] at huout hwout
  have huN0 : u ∉ G.neighborFinset v0 :=
    fun h => huout.2 (Finset.mem_insert.mpr (Or.inr h))
  have hwN0 : w ∉ G.neighborFinset v0 :=
    fun h => hwout.2 (Finset.mem_insert.mpr (Or.inr h))
  intro hadj
  have hiw : i ≠ w := fun h => hwN0 (h ▸ hi)
  have hcard := hc4 i w hiw
  rw [Finset.card_le_one_iff] at hcard
  have hmem_j : j ∈ G.neighborFinset i ∩ G.neighborFinset w :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr hij,
      (G.mem_neighborFinset w j).mpr ((G.mem_neighborFinset j w).mp hwj).symm⟩
  have hmem_u : u ∈ G.neighborFinset i ∩ G.neighborFinset w :=
    Finset.mem_inter.mpr ⟨hui, (G.mem_neighborFinset w u).mpr hadj.symm⟩
  have hju : j = u := hcard hmem_j hmem_u
  exact huN0 (hju ▸ hj)

/-- Degree forcing when `Y₀` is empty (hydrogen pt2 turn 12, §3.2): if
`deg(v₀) = 6` and every vertex outside `N[v₀]` lies in some block
`Y_j = N(j) ∩ (V ∖ N[v₀])` (`j ∈ N(v₀)`), then every such vertex `y` has
degree at most `7`: its neighbourhood is contained in `{i}` (the unique
neighbour inside `N(v₀)`, by `C₄`‑freeness against `v₀`) union the six
blocks `N(y) ∩ Y_j`, each contributing at most one vertex. -/
theorem c4free_Y0_empty_max_degree_le_seven
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (v0 : V) (hv0 : G.degree v0 = 6)
    (hY0 : (Finset.univ \ insert v0 (G.neighborFinset v0)) \
      (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) = ∅)
    {y : V} (hy : y ∈ Finset.univ \ insert v0 (G.neighborFinset v0)) :
    G.degree y ≤ 7 := by
  classical
  have hyout := (Finset.mem_sdiff.mp hy).2
  have hy_ne : y ≠ v0 := fun h => hyout (Finset.mem_insert.mpr (Or.inl h))
  have hy_notN : y ∉ G.neighborFinset v0 :=
    fun h => hyout (Finset.mem_insert.mpr (Or.inr h))
  have hcover : ∀ z ∈ Finset.univ \ insert v0 (G.neighborFinset v0),
      z ∈ (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) := by
    intro z hz
    by_contra hzB
    have hzmem : z ∈ (Finset.univ \ insert v0 (G.neighborFinset v0)) \
        (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0))) :=
      Finset.mem_sdiff.mpr ⟨hz, hzB⟩
    rw [hY0] at hzmem
    exact Finset.notMem_empty z hzmem
  obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp (hcover y hy)
  obtain ⟨hyNi, -⟩ := Finset.mem_inter.mp hyi
  have hAdj_yi : G.Adj y i := ((G.mem_neighborFinset i y).mp hyNi).symm
  have hsub : G.neighborFinset y ⊆ insert i ((G.neighborFinset v0).biUnion
      (fun j => G.neighborFinset y ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))))) := by
    intro z hz
    have hAdjyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hzne : z ≠ v0 := fun h => hy_notN ((G.mem_neighborFinset v0 y).mpr
      (h ▸ hAdjyz).symm)
    by_cases hzN : z ∈ G.neighborFinset v0
    · have hzi : z = i := by
        have hcard := hc4 v0 y (Ne.symm hy_ne)
        rw [Finset.card_le_one_iff] at hcard
        exact hcard (Finset.mem_inter.mpr ⟨hzN, hz⟩)
          (Finset.mem_inter.mpr ⟨hi, (G.mem_neighborFinset y i).mpr hAdj_yi⟩)
      exact Finset.mem_insert.mpr (Or.inl hzi)
    · have hzS : z ∈ Finset.univ \ insert v0 (G.neighborFinset v0) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact hzne h1
          · exact hzN h1⟩
      obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp (hcover z hzS)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_inter.mpr ⟨hz, hzj⟩⟩))
  have hterm : ∀ j ∈ G.neighborFinset v0,
      (G.neighborFinset y ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card ≤ 1 := by
    intro j hj
    have hyj : y ≠ j := fun h => hy_notN (h.symm ▸ hj)
    refine le_trans (Finset.card_le_card ?_) (hc4 y j hyj)
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha3, -⟩ := Finset.mem_inter.mp ha2
    exact Finset.mem_inter.mpr ⟨ha1, ha3⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (G.neighborFinset y).card
      ≤ (insert i ((G.neighborFinset v0).biUnion (fun j => G.neighborFinset y ∩
          (G.neighborFinset j ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0)))))).card :=
        Finset.card_le_card hsub
    _ ≤ ((G.neighborFinset v0).biUnion (fun j => G.neighborFinset y ∩
          (G.neighborFinset j ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0))))).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (∑ j ∈ G.neighborFinset v0, (G.neighborFinset y ∩ (G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ j ∈ G.neighborFinset v0, 1) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun j hj => hterm j hj) 1
    _ = 7 := by
        simp [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hv0]

/-- Cardinality identity for the all‑square set (hydrogen pt2 turn 12, §3.2):
for odd `q`, `4·|Sq(q)| = q² + 4q + 7` where `|Sq(q)| = ((q+1)/2)² + (q+1)/2 + 1`. -/
theorem sq_projective_card_identity (q : ℕ) (hq : Odd q) :
    4 * (((q + 1) / 2) ^ 2 + (q + 1) / 2 + 1) = q ^ 2 + 4 * q + 7 := by
  obtain ⟨k, rfl⟩ := hq
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]; ring

/-- Kleitman–Winston step (hydrogen pt2 turn 14, §3.2): if `I` is an
independent set inside `C` and `v ∈ I`, then `I` survives the deletion of
`{v} ∪ (N(v) ∩ C)` (keeping `v` itself), and the deletion removes exactly
`1 + #(N(v) ∩ C)` vertices from `C`. -/
theorem kleitman_winston_step_card
    (C I : Finset V) (hI : I ⊆ C) (hind : G.IsIndepSet (I : Set V))
    (v : V) (hvC : v ∈ C) (hvI : v ∈ I) :
    I ⊆ (C \ insert v (G.neighborFinset v ∩ C)) ∪ {v} ∧
      (C \ insert v (G.neighborFinset v ∩ C)).card + 1 +
        (G.neighborFinset v ∩ C).card = C.card := by
  classical
  constructor
  · intro u hu
    have huC : u ∈ C := hI hu
    by_cases huv : u = v
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr huv))
    · refine Finset.mem_union.mpr (Or.inl ?_)
      rw [Finset.mem_sdiff]
      refine ⟨huC, ?_⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨huv, ?_⟩
      intro huN
      obtain ⟨huNv, -⟩ := Finset.mem_inter.mp huN
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp huNv
      exact hind hvI hu (fun h => huv h.symm) hadj
  · have hvS : v ∉ G.neighborFinset v ∩ C :=
      fun h => (G.ne_of_adj ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).1)) rfl
    have hsub : insert v (G.neighborFinset v ∩ C) ⊆ C :=
      Finset.insert_subset hvC Finset.inter_subset_right
    have h1 : (insert v (G.neighborFinset v ∩ C)).card =
        (G.neighborFinset v ∩ C).card + 1 :=
      Finset.card_insert_of_notMem hvS
    have h2 : (C \ insert v (G.neighborFinset v ∩ C)).card =
        C.card - (insert v (G.neighborFinset v ∩ C)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h3 : (insert v (G.neighborFinset v ∩ C)).card ≤ C.card :=
      Finset.card_le_card hsub
    omega

/-- Forced degree `6` in the empty‑`Y₀` case (hydrogen pt2 turn 14, §3.2):
if `y ∈ Y_i` has no neighbour inside its own block `Y_i`, then
`deg(y) ≤ 6` (one neighbour `i` forced by `C₄`‑freeness, at most one in
each of the other five blocks), hence `deg(y) = 6` given `δ ≥ 6`. -/
theorem c4free_Y0_empty_isolated_in_Yi_deg_eq_five_or_six
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hδ : ∀ w : V, 6 ≤ G.degree w)
    (v0 : V) (hv0 : G.degree v0 = 6)
    (hY0 : (Finset.univ \ insert v0 (G.neighborFinset v0)) \
      (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) = ∅)
    {i y : V} (hi : i ∈ G.neighborFinset v0)
    (hy : y ∈ G.neighborFinset i ∩ (Finset.univ \ insert v0 (G.neighborFinset v0)))
    (hno : (G.neighborFinset y ∩ (G.neighborFinset i ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 0) :
    G.degree y = 6 := by
  classical
  obtain ⟨hyNi, hyS⟩ := Finset.mem_inter.mp hy
  have hyout := (Finset.mem_sdiff.mp hyS).2
  have hy_ne : y ≠ v0 := fun h => hyout (Finset.mem_insert.mpr (Or.inl h))
  have hy_notN : y ∉ G.neighborFinset v0 :=
    fun h => hyout (Finset.mem_insert.mpr (Or.inr h))
  have hcover : ∀ z ∈ Finset.univ \ insert v0 (G.neighborFinset v0),
      z ∈ (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) := by
    intro z hz
    by_contra hzB
    have hzmem : z ∈ (Finset.univ \ insert v0 (G.neighborFinset v0)) \
        (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0))) :=
      Finset.mem_sdiff.mpr ⟨hz, hzB⟩
    rw [hY0] at hzmem
    exact Finset.notMem_empty z hzmem
  have hAdj_yi : G.Adj y i := ((G.mem_neighborFinset i y).mp hyNi).symm
  have hsub : G.neighborFinset y ⊆ insert i
      (((G.neighborFinset v0) \ {i}).biUnion
        (fun j => G.neighborFinset y ∩ (G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0))))) := by
    intro z hz
    have hAdjyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hzne : z ≠ v0 := fun h => hy_notN ((G.mem_neighborFinset v0 y).mpr
      (h ▸ hAdjyz).symm)
    by_cases hzN : z ∈ G.neighborFinset v0
    · have hzi : z = i := by
        have hcard := hc4 v0 y (Ne.symm hy_ne)
        rw [Finset.card_le_one_iff] at hcard
        exact hcard (Finset.mem_inter.mpr ⟨hzN, hz⟩)
          (Finset.mem_inter.mpr ⟨hi, (G.mem_neighborFinset y i).mpr hAdj_yi⟩)
      exact Finset.mem_insert.mpr (Or.inl hzi)
    · have hzS : z ∈ Finset.univ \ insert v0 (G.neighborFinset v0) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact hzne h1
          · exact hzN h1⟩
      obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp (hcover z hzS)
      have hji : j ≠ i := by
        intro h
        have hzmem : z ∈ G.neighborFinset y ∩ (G.neighborFinset i ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0))) :=
          Finset.mem_inter.mpr ⟨hz, h ▸ hzj⟩
        have : 0 < (G.neighborFinset y ∩ (G.neighborFinset i ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0)))).card :=
          Finset.card_pos.mpr ⟨z, hzmem⟩
        omega
      have hj' : j ∈ (G.neighborFinset v0) \ {i} :=
        Finset.mem_sdiff.mpr ⟨hj, by
          rw [Finset.mem_singleton]; exact hji⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj',
        Finset.mem_inter.mpr ⟨hz, hzj⟩⟩))
  have hterm : ∀ j ∈ (G.neighborFinset v0) \ {i},
      (G.neighborFinset y ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card ≤ 1 := by
    intro j hj
    have hjN : j ∈ G.neighborFinset v0 := (Finset.mem_sdiff.mp hj).1
    have hyj : y ≠ j := fun h => hy_notN (h.symm ▸ hjN)
    refine le_trans (Finset.card_le_card ?_) (hc4 y j hyj)
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha3, -⟩ := Finset.mem_inter.mp ha2
    exact Finset.mem_inter.mpr ⟨ha1, ha3⟩
  have hcard5 : ((G.neighborFinset v0) \ {i}).card = 5 := by
    rw [Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),
      Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hv0]
  have hle : G.degree y ≤ 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset y).card
        ≤ (insert i (((G.neighborFinset v0) \ {i}).biUnion
            (fun j => G.neighborFinset y ∩ (G.neighborFinset j ∩
              (Finset.univ \ insert v0 (G.neighborFinset v0)))))).card :=
          Finset.card_le_card hsub
      _ ≤ (((G.neighborFinset v0) \ {i}).biUnion
            (fun j => G.neighborFinset y ∩ (G.neighborFinset j ∩
              (Finset.univ \ insert v0 (G.neighborFinset v0))))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ j ∈ (G.neighborFinset v0) \ {i}, (G.neighborFinset y ∩
            (G.neighborFinset j ∩
              (Finset.univ \ insert v0 (G.neighborFinset v0)))).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ j ∈ (G.neighborFinset v0) \ {i}, 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun j hj => hterm j hj) 1
      _ = 6 := by simp [Finset.sum_const, hcard5]
  have hδy := hδ y
  omega

/-- Internal matching in size‑`6` blocks when `Y₀` is empty (hydrogen pt3
turn 2 / pt2 turn 16 Thm 23, `b₀ = 0` case): such a block `B_i` always
contains an internal edge — indeed a vertex `u ∈ B_i` with exactly one
neighbour inside `B_i`. Proof: if some `u ∈ B_i` had none, Module23 forces
`deg u = 6`, hence exactly one neighbour in every other block; counting
edges between `B_i` (size `6`) and a size‑`5` block `B_j` then gives
`6 ≤ 5`, contradiction. -/
theorem c4free_Y0_empty_block_six_has_internal_edge
    (hc4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hδ : ∀ w : V, 6 ≤ G.degree w)
    (v0 : V) (hv0 : G.degree v0 = 6)
    (hY0 : (Finset.univ \ insert v0 (G.neighborFinset v0)) \
      (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) = ∅)
    {i j : V} (hi : i ∈ G.neighborFinset v0) (hj : j ∈ G.neighborFinset v0)
    (hb_i : (G.neighborFinset i ∩ (Finset.univ \ insert v0 (G.neighborFinset v0))).card = 6)
    (hb_j : (G.neighborFinset j ∩ (Finset.univ \ insert v0 (G.neighborFinset v0))).card = 5) :
    ∃ u ∈ G.neighborFinset i ∩ (Finset.univ \ insert v0 (G.neighborFinset v0)),
      (G.neighborFinset u ∩ (G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 1 := by
  classical
  have hSnot : ∀ z ∈ Finset.univ \ insert v0 (G.neighborFinset v0),
      z ∉ G.neighborFinset v0 ∧ z ≠ v0 := by
    intro z hz
    have hzout := (Finset.mem_sdiff.mp hz).2
    exact ⟨fun h => hzout (Finset.mem_insert.mpr (Or.inr h)),
      fun h => hzout (Finset.mem_insert.mpr (Or.inl h))⟩
  have hcover : ∀ z ∈ Finset.univ \ insert v0 (G.neighborFinset v0),
      z ∈ (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))) := by
    intro z hz
    by_contra hzB
    have hzmem : z ∈ (Finset.univ \ insert v0 (G.neighborFinset v0)) \
        (G.neighborFinset v0).biUnion (fun j => G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0))) :=
      Finset.mem_sdiff.mpr ⟨hz, hzB⟩
    rw [hY0] at hzmem
    exact Finset.notMem_empty z hzmem
  have hle1gen : ∀ k ∈ G.neighborFinset v0,
      ∀ u ∈ Finset.univ \ insert v0 (G.neighborFinset v0),
      (G.neighborFinset u ∩ (G.neighborFinset k ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card ≤ 1 := by
    intro k hk u huS
    have hku : k ≠ u := fun h => (hSnot u huS).1 (h ▸ hk)
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    obtain ⟨haNu, ha2⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbNu, hb2⟩ := Finset.mem_inter.mp hb
    obtain ⟨haNk, -⟩ := Finset.mem_inter.mp ha2
    obtain ⟨hbNk, -⟩ := Finset.mem_inter.mp hb2
    have hcard := hc4 k u hku
    rw [Finset.card_le_one_iff] at hcard
    exact hcard (Finset.mem_inter.mpr ⟨haNk, haNu⟩) (Finset.mem_inter.mpr ⟨hbNk, hbNu⟩)
  by_contra hcon
  push_neg at hcon
  have hzero : ∀ u ∈ G.neighborFinset i ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0)),
      (G.neighborFinset u ∩ (G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 0 := by
    intro u hu
    have h1 := hle1gen i hi u (Finset.mem_inter.mp hu).2
    have hne := hcon u hu
    omega
  have hdeg6 : ∀ u ∈ G.neighborFinset i ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0)), G.degree u = 6 :=
    fun u hu => c4free_Y0_empty_isolated_in_Yi_deg_eq_five_or_six hc4 hδ v0 hv0 hY0 hi hu (hzero u hu)
  have hij : i ≠ j := by
    intro h
    subst h
    omega
  have hexact : ∀ u ∈ G.neighborFinset i ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0)),
      (G.neighborFinset u ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 1 := by
    intro u hu
    obtain ⟨huNi, huS⟩ := Finset.mem_inter.mp hu
    have hu_notN := (hSnot u huS).1
    have hAdj_ui : G.Adj u i := ((G.mem_neighborFinset i u).mp huNi).symm
    have hdecomp : G.neighborFinset u = insert i
        (((G.neighborFinset v0) \ {i}).biUnion
          (fun k => G.neighborFinset u ∩ (G.neighborFinset k ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0))))) := by
      ext z
      constructor
      · intro hz
        have hAdj : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        have hzne : z ≠ v0 := fun h => hu_notN ((G.mem_neighborFinset v0 u).mpr
          (h ▸ hAdj).symm)
        by_cases hzN : z ∈ G.neighborFinset v0
        · have hzi : z = i := by
            have hcard := hc4 v0 u (Ne.symm (hSnot u huS).2)
            rw [Finset.card_le_one_iff] at hcard
            exact hcard (Finset.mem_inter.mpr ⟨hzN, hz⟩)
              (Finset.mem_inter.mpr ⟨hi, (G.mem_neighborFinset u i).mpr hAdj_ui⟩)
          exact Finset.mem_insert.mpr (Or.inl hzi)
        · have hzS : z ∈ Finset.univ \ insert v0 (G.neighborFinset v0) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact hzne h1
              · exact hzN h1⟩
          obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp (hcover z hzS)
          have hki : k ≠ i := by
            intro h
            have hzmem : z ∈ G.neighborFinset u ∩ (G.neighborFinset i ∩
                (Finset.univ \ insert v0 (G.neighborFinset v0))) :=
              Finset.mem_inter.mpr ⟨hz, h ▸ hzk⟩
            have hpos : 0 < (G.neighborFinset u ∩ (G.neighborFinset i ∩
                (Finset.univ \ insert v0 (G.neighborFinset v0)))).card :=
              Finset.card_pos.mpr ⟨z, hzmem⟩
            have hz0 := hzero u hu
            omega
          have hk' : k ∈ (G.neighborFinset v0) \ {i} :=
            Finset.mem_sdiff.mpr ⟨hk, by
              rw [Finset.mem_singleton]; exact hki⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, hk',
            Finset.mem_inter.mpr ⟨hz, hzk⟩⟩))
      · intro hz
        rcases Finset.mem_insert.mp hz with hzi | hz2
        · rw [hzi]; exact (G.mem_neighborFinset u i).mpr hAdj_ui
        · obtain ⟨k, -, hzk⟩ := Finset.mem_biUnion.mp hz2
          exact (Finset.mem_inter.mp hzk).1
    have hdisj : (↑((G.neighborFinset v0) \ {i}) : Set V).PairwiseDisjoint
        (fun k => G.neighborFinset u ∩ (G.neighborFinset k ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))) := by
      intro k hk l hl hkl
      rw [Finset.mem_coe] at hk hl
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hkN, hkS⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hx1).2
      obtain ⟨hlN, -⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hx2).2
      have hkN0 : k ∈ G.neighborFinset v0 := (Finset.mem_sdiff.mp hk).1
      have hlN0 : l ∈ G.neighborFinset v0 := (Finset.mem_sdiff.mp hl).1
      have hxne : x ≠ v0 := (hSnot x hkS).2
      have hAv0k : G.Adj v0 k := (G.mem_neighborFinset v0 k).mp hkN0
      have hAv0l : G.Adj v0 l := (G.mem_neighborFinset v0 l).mp hlN0
      have hcard := hc4 k l hkl
      rw [Finset.card_le_one_iff] at hcard
      exact hxne (hcard (Finset.mem_inter.mpr ⟨hkN, hlN⟩)
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset k v0).mpr hAv0k.symm,
          (G.mem_neighborFinset l v0).mpr hAv0l.symm⟩))
    have hcard5 : ((G.neighborFinset v0) \ {i}).card = 5 := by
      rw [Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),
        Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hv0]
    have hnotin : i ∉ ((G.neighborFinset v0) \ {i}).biUnion
        (fun k => G.neighborFinset u ∩ (G.neighborFinset k ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))) := by
      intro hmem
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hmem
      exact (hSnot i (Finset.mem_inter.mp (Finset.mem_inter.mp hk).2).2).1 hi
    have hcardN : (G.neighborFinset u).card = 6 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg6 u hu
    have hcard_eq : ∑ k ∈ (G.neighborFinset v0) \ {i},
        (G.neighborFinset u ∩ (G.neighborFinset k ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 5 := by
      have e1 : (G.neighborFinset u).card =
          1 + ∑ k ∈ (G.neighborFinset v0) \ {i},
            (G.neighborFinset u ∩ (G.neighborFinset k ∩
              (Finset.univ \ insert v0 (G.neighborFinset v0)))).card := by
        conv_lhs => rw [hdecomp]
        rw [Finset.card_insert_of_notMem hnotin,
          Finset.card_biUnion hdisj, Nat.add_comm]
      omega
    have hpiece_le : ∀ k ∈ (G.neighborFinset v0) \ {i},
        (G.neighborFinset u ∩ (G.neighborFinset k ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))).card ≤ 1 :=
      fun k hk => hle1gen k (Finset.mem_sdiff.mp hk).1 u huS
    have hall1 := (Finset.sum_eq_sum_iff_of_le hpiece_le).mp (by
      rw [hcard_eq]; simp [Finset.sum_const, hcard5])
    exact hall1 j (Finset.mem_sdiff.mpr ⟨hj, by
      rw [Finset.mem_singleton]; exact Ne.symm hij⟩)
  have hsum_left : ∑ u ∈ (G.neighborFinset i ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0))),
      (G.neighborFinset u ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card = 6 := by
    rw [Finset.sum_congr rfl (fun u hu => hexact u hu)]
    simp [Finset.sum_const, hb_i]
  have hsum_eq : ∑ u ∈ (G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))),
        (G.neighborFinset u ∩ (G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))).card =
      ∑ w ∈ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0))),
        (G.neighborFinset w ∩ (G.neighborFinset i ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0)))).card := by
    have e1 : ∀ u, (G.neighborFinset u ∩ (G.neighborFinset j ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card =
        ∑ w ∈ (G.neighborFinset j ∩ (Finset.univ \ insert v0 (G.neighborFinset v0))),
          (if G.Adj u w then 1 else 0) := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext w
      rw [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (G.mem_neighborFinset u w).mp h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(G.mem_neighborFinset u w).mpr h1, h2⟩
    have e2 : ∀ w, (G.neighborFinset w ∩ (G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card =
        ∑ u ∈ (G.neighborFinset i ∩ (Finset.univ \ insert v0 (G.neighborFinset v0))),
          (if G.Adj w u then 1 else 0) := by
      intro w
      rw [← Finset.card_filter]
      congr 1
      ext w'
      rw [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (G.mem_neighborFinset w w').mp h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(G.mem_neighborFinset w w').mpr h1, h2⟩
    rw [Finset.sum_congr rfl (fun u _ => e1 u), Finset.sum_congr rfl (fun w _ => e2 w),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : G.Adj u w
    · rw [if_pos h, if_pos ((G.adj_comm u w).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((G.adj_comm u w).mpr h'))]
  have hsum_right_le : ∑ w ∈ (G.neighborFinset j ∩
      (Finset.univ \ insert v0 (G.neighborFinset v0))),
      (G.neighborFinset w ∩ (G.neighborFinset i ∩
        (Finset.univ \ insert v0 (G.neighborFinset v0)))).card ≤ 5 := by
    calc ∑ w ∈ (G.neighborFinset j ∩
          (Finset.univ \ insert v0 (G.neighborFinset v0))),
          (G.neighborFinset w ∩ (G.neighborFinset i ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0)))).card
        ≤ ∑ w ∈ (G.neighborFinset j ∩
            (Finset.univ \ insert v0 (G.neighborFinset v0))), 1 :=
          Finset.sum_le_sum (fun w hw => hle1gen i hi w (Finset.mem_inter.mp hw).2)
      _ = 5 := by simp [Finset.sum_const, hb_j]
  omega


end Erdos159
