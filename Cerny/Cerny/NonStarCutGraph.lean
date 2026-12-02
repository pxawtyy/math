import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Non-Star Cut-Graph Bound (`card_closed_nonempty_nonstar_le`)

Proves the exact combinatorial bound `|C(H)| ≤ 3 * 2 ^ (v - 3)` for the number of proper
nonempty out-closed subsets of any weakly connected digraph `H = (V, E)` on `v ≥ 4` vertices
that is neither a pure sink-star nor a pure source-star.
-/

namespace Cerny.NonStarCutGraph

/-- All out-closed subsets of a digraph `(V, E)` (including `∅` and `univ`). -/
def closedAll {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E] :
    Finset (Finset V) :=
  Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y, E x y → y ∈ S)

/-- Proper nonempty out-closed subsets of a digraph `(V, E)`. -/
def closedProperNonempty {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] : Finset (Finset V) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ x ∈ S, ∀ y, E x y → y ∈ S)

private lemma card_closedProperNonempty_add_two {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (hne : Nonempty V) :
    (closedProperNonempty E).card + 2 = (closedAll E).card := by
  have h1 : (∅ : Finset V) ∈ closedAll E := by simp [closedAll]
  have h2 : (Finset.univ : Finset V) ∈ closedAll E := by simp [closedAll]
  have hne_eu : (∅ : Finset V) ≠ Finset.univ := by
    obtain ⟨v⟩ := hne
    intro h
    have : v ∈ (∅ : Finset V) := h ▸ Finset.mem_univ v
    exact Finset.notMem_empty v this
  have hsub : closedProperNonempty E = ((closedAll E).erase ∅).erase Finset.univ := by
    ext S
    simp only [closedProperNonempty, closedAll, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.nonempty_iff_ne_empty]
    tauto
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_eu.symm, h2⟩),
    Finset.card_erase_of_mem h1]
  have hge2 : 2 ≤ (closedAll E).card := by
    have hpair : ({∅, Finset.univ} : Finset (Finset V)) ⊆ closedAll E := by
      intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> assumption
    calc 2 = ({∅, Finset.univ} : Finset (Finset V)).card := by
          rw [Finset.card_pair hne_eu]
      _ ≤ (closedAll E).card := Finset.card_le_card hpair
  omega

/-- Reversing all edges preserves the number of out-closed subsets (via complementation). -/
private lemma card_closedAll_reverse {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] :
    (closedAll (fun u w => E w u)).card = (closedAll E).card := by
  apply Finset.card_bij (fun S _ => Sᶜ)
  · intro S hS
    simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro x hx y hxy
    simp only [Finset.mem_compl] at hx ⊢
    intro hy
    exact hx (hS y hy x hxy)
  · intro S₁ _ S₂ _ h
    exact compl_injective h
  · intro T hT
    refine ⟨Tᶜ, ?_, compl_compl T⟩
    simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    intro x hx y hxy
    simp only [Finset.mem_compl] at hx ⊢
    intro hy
    exact hx (hT y hy x hxy)

/-- Number of subsets of `V` containing `c` and `w` (`c ≠ w`) is `2 ^ (card V - 2)`. -/
private lemma card_filter_mem_two {V : Type*} [Fintype V] [DecidableEq V] {c w : V} (hcw : c ≠ w) :
    (Finset.univ.filter (fun S : Finset V => c ∈ S ∧ w ∈ S)).card = 2 ^ (Fintype.card V - 2) := by
  have hbij : (Finset.univ.filter (fun S : Finset V => c ∈ S ∧ w ∈ S)).card =
      (((Finset.univ.erase c).erase w).powerset).card := by
    apply Finset.card_bij (fun S _ => (S.erase c).erase w)
    · intro S _
      simp only [Finset.mem_powerset]
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      ext x
      by_cases hxw : x = w
      · rw [hxw]; simp [hS₁.2, hS₂.2]
      · by_cases hxc : x = c
        · rw [hxc]; simp [hS₁.1, hS₂.1]
        · have hx1 : x ∈ (S₁.erase c).erase w ↔ x ∈ S₁ := by simp [hxw, hxc]
          have hx2 : x ∈ (S₂.erase c).erase w ↔ x ∈ S₂ := by simp [hxw, hxc]
          rw [← hx1, ← hx2, h]
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      refine ⟨insert w (insert c T), ?_, ?_⟩
      · simp
      · ext x
        by_cases hxw : x = w
        · rw [hxw]
          have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
          simp [hwT]
        · by_cases hxc : x = c
          · rw [hxc]
            have hcT : c ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT h)).2).1 rfl
            simp [hcT]
          · simp [hxw, hxc]
  rw [hbij, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcw.symm, Finset.mem_univ w⟩),
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  congr 1

/-- Number of subsets of `V` containing `c` and respecting `u → w` (`c, u, w` pairwise distinct)
is `3 * 2 ^ (card V - 3)`. -/
private lemma card_filter_mem_avoid_edge {V : Type*} [Fintype V] [DecidableEq V]
    {c u w : V} (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w) :
    (Finset.univ.filter (fun S : Finset V => c ∈ S ∧ (u ∈ S → w ∈ S))).card =
      3 * 2 ^ (Fintype.card V - 3) := by
  let R : Finset V := ((Finset.univ.erase c).erase u).erase w
  have hRcard : R.card = Fintype.card V - 3 := by
    simp only [R]
    rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_erase.mpr ⟨hcw.symm, Finset.mem_univ w⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcu.symm, Finset.mem_univ u⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    omega
  let A := Finset.univ.filter (fun S : Finset V => c ∈ S ∧ u ∉ S ∧ w ∉ S)
  let B := Finset.univ.filter (fun S : Finset V => c ∈ S ∧ u ∉ S ∧ w ∈ S)
  let C := Finset.univ.filter (fun S : Finset V => c ∈ S ∧ u ∈ S ∧ w ∈ S)
  have hpart : Finset.univ.filter (fun S : Finset V => c ∈ S ∧ (u ∈ S → w ∈ S)) = A ∪ B ∪ C := by
    ext S; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro S hA hB
    simp only [A, B, Finset.mem_filter] at hA hB; exact hA.2.2.2 hB.2.2.2
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro S hAB' hC
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at hAB' hC
    rcases hAB' with hA | hB
    · exact hA.2.2.1 hC.2.2.1
    · exact hB.2.2.1 hC.2.2.1
  have hcard_pat : ∀ (bu bw : Bool),
      (Finset.univ.filter (fun S : Finset V =>
        c ∈ S ∧ (u ∈ S ↔ bu = true) ∧ (w ∈ S ↔ bw = true))).card =
        2 ^ (Fintype.card V - 3) := by
    intro bu bw
    rw [← hRcard, ← Finset.card_powerset]
    apply Finset.card_bij (fun S _ => ((S.erase c).erase u).erase w)
    · intro S _
      simp only [Finset.mem_powerset, R]
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      ext x
      by_cases hxw : x = w
      · rw [hxw, hS₁.2.2, hS₂.2.2]
      · by_cases hxu : x = u
        · rw [hxu, hS₁.2.1, hS₂.2.1]
        · by_cases hxc : x = c
          · rw [hxc]; simp [hS₁.1, hS₂.1]
          · have hx1 : x ∈ ((S₁.erase c).erase u).erase w ↔ x ∈ S₁ := by simp [hxw, hxu, hxc]
            have hx2 : x ∈ ((S₂.erase c).erase u).erase w ↔ x ∈ S₂ := by simp [hxw, hxu, hxc]
            rw [← hx1, ← hx2, h]
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      have hcT : c ∉ T := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hT h)).2).2).1 rfl
      have huT : u ∉ T := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hT h)).2).1 rfl
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      let S₀ := insert c T
      let S₁ := if bu then insert u S₀ else S₀
      let S₂ := if bw then insert w S₁ else S₁
      refine ⟨S₂, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · dsimp [S₂, S₁, S₀]; split_ifs <;> simp
        · dsimp [S₂, S₁, S₀]; cases bu <;> cases bw <;> simp [hcu.symm, huw, huT]
        · dsimp [S₂, S₁, S₀]; cases bu <;> cases bw <;> simp [hcw.symm, huw.symm, hwT]
      · ext x
        by_cases hxw : x = w
        · rw [hxw]; simp [hwT]
        · by_cases hxu : x = u
          · rw [hxu]; simp [huT]
          · by_cases hxc : x = c
            · rw [hxc]; simp [hcT]
            · dsimp [S₂, S₁, S₀]; cases bu <;> cases bw <;> simp [hxw, hxu, hxc]
  have hA : A.card = 2 ^ (Fintype.card V - 3) := by
    convert hcard_pat false false using 2; ext S; simp [A]
  have hB : B.card = 2 ^ (Fintype.card V - 3) := by
    convert hcard_pat false true using 2; ext S; simp [B]
  have hC : C.card = 2 ^ (Fintype.card V - 3) := by
    convert hcard_pat true true using 2; ext S; simp [C]
  rw [hpart, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC]
  ring

/-- Simple walk predicate along a relation `R`. -/
private def IsWalk {V : Type*} (R : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | a, b :: t => R a b ∧ IsWalk R b t

private lemma isWalk_append {V : Type*} {R : V → V → Prop} :
    ∀ (a : V) (l₁ l₂ : List V),
      IsWalk R a (l₁ ++ l₂) ↔ IsWalk R a l₁ ∧ IsWalk R (l₁.getLastD a) l₂
  | a, [], l₂ => by simp [IsWalk]
  | a, b :: t, l₂ => by
    simp only [List.cons_append, IsWalk, List.getLastD_cons, isWalk_append b t l₂, and_assoc]

/-- In any finite weakly connected graph on `≥ 2` vertices, there exists a non-cut vertex `x`
(i.e. removing `x` leaves a weakly connected graph) which has at least one neighbor. -/
private lemma exists_noncut_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (hv : 2 ≤ Fintype.card V)
    (hconn : ∀ u w : V, Relation.ReflTransGen (fun x y => E x y ∨ E y x) u w) :
    ∃ x : V, (∃ y : V, y ≠ x ∧ (E x y ∨ E y x)) ∧
      (∀ u w : {v : V // v ≠ x},
        Relation.ReflTransGen (fun a b : {v : V // v ≠ x} => E a.1 b.1 ∨ E b.1 a.1) u w) := by
  classical
  let sym (a b : V) : Prop := E a b ∨ E b a
  have hsym_symm : ∀ a b, sym a b → sym b a := fun _ _ h => h.symm
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : Fintype.card V = 0 := by rw [← Finset.card_univ, h, Finset.card_empty]
    omega
  obtain ⟨r, _⟩ := hne
  have hex_walk : ∀ v : V, ∃ l : List V, IsWalk sym r l ∧ l.getLastD r = v := by
    intro v
    have h := hconn r v
    induction h with
    | refl => exact ⟨[], trivial, rfl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨l, hl, hlast⟩ := ih
      refine ⟨l ++ [c], ?_, ?_⟩
      · rw [isWalk_append, hlast]
        exact ⟨hl, hstep, trivial⟩
      · simp
  have hex_len : ∀ v : V, ∃ n, ∃ l : List V, IsWalk sym r l ∧ l.getLastD r = v ∧ l.length = n := by
    intro v; obtain ⟨l, hl, hlast⟩ := hex_walk v; exact ⟨l.length, l, hl, hlast, rfl⟩
  let dist : V → ℕ := fun v => Nat.find (hex_len v)
  have hdist_spec : ∀ v, ∃ l : List V, IsWalk sym r l ∧ l.getLastD r = v ∧ l.length = dist v :=
    fun v => Nat.find_spec (hex_len v)
  have hdist_min : ∀ v l, IsWalk sym r l → l.getLastD r = v → dist v ≤ l.length :=
    fun v l hl hlast => Nat.find_min' (hex_len v) ⟨l, hl, hlast, rfl⟩
  have hdist_r : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_min r [] trivial rfl)
  obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image Finset.univ dist (Finset.univ_nonempty_iff.mpr ⟨r⟩)
  have hne_r : ∃ v : V, v ≠ r := by
    by_contra h; push_neg at h
    have hle1 : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ]
      calc (Finset.univ : Finset V).card ≤ ({r} : Finset V).card :=
            Finset.card_le_card (fun v _ => Finset.mem_singleton.mpr (h v))
        _ = 1 := Finset.card_singleton r
    omega
  obtain ⟨v₀, hv₀⟩ := hne_r
  have hdist_v₀ : 1 ≤ dist v₀ := by
    by_contra h
    have h0 : dist v₀ = 0 := by omega
    obtain ⟨l, _, hlast, hlen⟩ := hdist_spec v₀
    rw [h0] at hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hl] at hlast
    exact hv₀ hlast.symm
  have hdist_x : 1 ≤ dist x := le_trans hdist_v₀ (hx_max v₀ (Finset.mem_univ v₀))
  have hxr : x ≠ r := by intro h; subst h; omega
  obtain ⟨lx, hlx_walk, hlx_last, hlx_len⟩ := hdist_spec x
  have hlx_ne : lx ≠ [] := by intro h; rw [h] at hlx_len; simp at hlx_len; omega
  have hreach_r : ∀ u : {v : V // v ≠ x},
      Relation.ReflTransGen (fun a b : {v : V // v ≠ x} => E a.1 b.1 ∨ E b.1 a.1) ⟨r, hxr.symm⟩ u := by
    intro ⟨u, hux⟩
    obtain ⟨l, hl_walk, hl_last, hl_len⟩ := hdist_spec u
    have hno_x : ∀ z ∈ l, z ≠ x := by
      intro z hz hzx
      subst z
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
      have hwalk1 : IsWalk sym r (l₁ ++ [x]) := by
        have h1 := (isWalk_append r l₁ (x :: l₂)).mp hl_walk
        rw [isWalk_append]
        exact ⟨h1.1, h1.2.1, trivial⟩
      have hlast1 : (l₁ ++ [x]).getLastD r = x := by simp
      have hdx_le : dist x ≤ (l₁ ++ [x]).length := hdist_min x (l₁ ++ [x]) hwalk1 hlast1
      have hdu_le : dist u ≤ dist x := hx_max u (Finset.mem_univ u)
      have hl2_ne : l₂ ≠ [] := by
        intro h2; subst h2
        simp at hl_last
        exact hux hl_last.symm
      have hlen_lt : (l₁ ++ [x]).length < (l₁ ++ x :: l₂).length := by
        simp [List.length_pos_iff.mpr hl2_ne]
      omega
    have hgetLastD_mem : ∀ (b : V) (t : List V), t.getLastD b ∈ b :: t := by
      intro b t
      induction t generalizing b with
      | nil => simp
      | cons c s ih =>
        simp only [List.getLastD_cons]
        exact List.mem_cons_of_mem b (ih c)
    have hwalk_to_rtg : ∀ (a : {v : V // v ≠ x}) (m : List V)
        (_ : IsWalk sym a.1 m) (hnx : ∀ z ∈ m, z ≠ x),
        Relation.ReflTransGen (fun p q : {v : V // v ≠ x} => E p.1 q.1 ∨ E q.1 p.1)
          a ⟨m.getLastD a.1, by
            cases m with
            | nil => exact a.2
            | cons b t =>
              simp only [List.getLastD_cons]
              exact hnx _ (hgetLastD_mem b t)⟩ := by
      intro a m
      induction m generalizing a with
      | nil => intro _ _; exact Relation.ReflTransGen.refl
      | cons b t ih =>
        intro hch hnx
        have hb : b ≠ x := hnx b (List.mem_cons_self)
        have hstep : Relation.ReflTransGen (fun p q : {v : V // v ≠ x} => E p.1 q.1 ∨ E q.1 p.1)
            a ⟨b, hb⟩ := Relation.ReflTransGen.single hch.1
        have hrest := ih ⟨b, hb⟩ hch.2 (fun z hz => hnx z (List.mem_cons_of_mem b hz))
        exact hstep.trans (by convert hrest using 1; exact Subtype.ext (@List.getLastD_cons V a.1 b t))
    have hres := hwalk_to_rtg ⟨r, hxr.symm⟩ l hl_walk hno_x
    convert hres using 1
    exact Subtype.ext hl_last.symm
  have hneigh : ∃ y : V, y ≠ x ∧ (E x y ∨ E y x) := by
    have hgetLastD_eq : ∀ (l : List V) (d : V) (hl : l ≠ []), l.getLastD d = l.getLast hl := by
      intro l; induction l with
      | nil => intro _ h; exact absurd rfl h
      | cons a t ih =>
        intro d _
        cases t with
        | nil => simp
        | cons b s =>
          rw [List.getLastD_cons, ih a (List.cons_ne_nil b s)]
          rfl
    have hlast' : lx.getLast hlx_ne = x := by
      rw [← hgetLastD_eq lx r hlx_ne]; exact hlx_last
    have hlx_eq : lx = lx.dropLast ++ [x] := by
      conv_lhs => rw [← List.dropLast_append_getLast hlx_ne, hlast']
    have hwalk_split := (isWalk_append r lx.dropLast [x]).mp (hlx_eq ▸ hlx_walk)
    let y := lx.dropLast.getLastD r
    have hyx : sym y x := hwalk_split.2.1
    refine ⟨y, ?_, hsym_symm y x hyx⟩
    intro hyx_eq
    have hdx_le : dist x ≤ lx.dropLast.length := hdist_min x lx.dropLast hwalk_split.1 hyx_eq
    have hlen : lx.length = lx.dropLast.length + 1 := by rw [hlx_eq]; simp
    omega
  refine ⟨x, hneigh, fun u w => ?_⟩
  have hu := hreach_r u
  have hw := hreach_r w
  have hu_sym : Relation.ReflTransGen (fun a b : {v : V // v ≠ x} => E a.1 b.1 ∨ E b.1 a.1)
      u ⟨r, hxr.symm⟩ := by
    induction hu with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single
        (r := fun a b : {v : V // v ≠ x} => E a.1 b.1 ∨ E b.1 a.1) hstep.symm).trans ih
  exact hu_sym.trans hw

/-- Base case `n = 4` for `card_closedAll_nonstar_le`. -/
private lemma card_closedAll_nonstar_four {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 4)
    (E : V → V → Prop) [DecidableRel E]
    (hirr : ∀ x, ¬ E x x)
    (hconn : ∀ u w : V, Relation.ReflTransGen (fun x y => E x y ∨ E y x) u w)
    (hnot_sink : ¬ ∃ c : V, ∀ x y, E x y → y = c)
    (hnot_src : ¬ ∃ c : V, ∀ x y, E x y → x = c) :
    (closedAll E).card ≤ 8 := by
  classical
  obtain ⟨x, ⟨y, hyx, hxy_edge⟩, hconn'⟩ := exists_noncut_vertex E (by omega) hconn
  let V' := {v : V // v ≠ x}
  have hcard' : Fintype.card V' = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
  let E' : V' → V' → Prop := fun u w => E u.1 w.1
  have hirr' : ∀ u : V', ¬ E' u u := fun u => hirr u.1
  have hcase_sink : (∃ c : V', ∀ u w : V', E' u w → w = c) → (closedAll E).card ≤ 8 := by
    rintro ⟨c, hc⟩
    have hall_to_c : ∀ z : V', z ≠ c → E z.1 c.1 := by
      intro z hzc
      cases hconn' z c using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hzc
      | head hstep _ =>
        rename_i b _ _
        rcases hstep with hzu | huz
        · exact (hc z b hzu) ▸ hzu
        · exact absurd (hc b z huz) hzc
    have hex : ∃ u w : V, E u w ∧ w ≠ c.1 := by
      by_contra h; push_neg at h; exact hnot_sink ⟨c.1, h⟩
    obtain ⟨u, w, huw, hwc⟩ := hex
    have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
    have hsplit : (closedAll E).card =
        ((closedAll E).filter (fun S => c.1 ∈ S)).card +
        ((closedAll E).filter (fun S => c.1 ∉ S)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit]
    have hnot_c : ((closedAll E).filter (fun S => c.1 ∉ S)).card ≤ 2 := by
      have hsub : (closedAll E).filter (fun S => c.1 ∉ S) ⊆ ({∅, {x}} : Finset (Finset V)) := by
        intro S hS
        simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS
        have hSsub : S ⊆ {x} := by
          intro v hv
          by_contra hvx
          simp only [Finset.mem_singleton] at hvx
          by_cases hvc : v = c.1
          · exact hS.2 (hvc ▸ hv)
          · exact hS.2 (hS.1 v hv c.1 (hall_to_c ⟨v, hvx⟩ (fun h => hvc (congrArg Subtype.val h))))
        rcases Finset.subset_singleton_iff.mp hSsub with rfl | rfl <;> simp
      calc ((closedAll E).filter (fun S => c.1 ∉ S)).card
          ≤ ({∅, {x}} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hin_c : ((closedAll E).filter (fun S => c.1 ∈ S)).card ≤ 6 := by
      by_cases huc : u = c.1
      · have hcw_e : E c.1 w := huc ▸ huw
        have hsub : (closedAll E).filter (fun S => c.1 ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ w ∈ S) := by
          intro S hS
          simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS ⊢
          exact ⟨hS.2, hS.1 c.1 hS.2 w hcw_e⟩
        calc ((closedAll E).filter (fun S => c.1 ∈ S)).card
            ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ w ∈ S)).card :=
              Finset.card_le_card hsub
          _ = 2 ^ (Fintype.card V - 2) := card_filter_mem_two (Ne.symm hwc)
          _ = 4 := by rw [hcard]; norm_num
          _ ≤ 6 := by omega
      · have hsub : (closedAll E).filter (fun S => c.1 ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (u ∈ S → w ∈ S)) := by
          intro S hS
          simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS ⊢
          exact ⟨hS.2, fun hu => hS.1 u hu w huw⟩
        calc ((closedAll E).filter (fun S => c.1 ∈ S)).card
            ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (u ∈ S → w ∈ S))).card :=
              Finset.card_le_card hsub
          _ = 3 * 2 ^ (Fintype.card V - 3) :=
              card_filter_mem_avoid_edge (Ne.symm huc) (Ne.symm hwc) huw_ne
          _ = 6 := by rw [hcard]; norm_num
    omega
  by_cases hsink' : ∃ c : V', ∀ u w : V', E' u w → w = c
  · exact hcase_sink hsink'
  by_cases hsrc' : ∃ c : V', ∀ u w : V', E' u w → u = c
  · rw [← card_closedAll_reverse E]
    obtain ⟨c, hc⟩ := hsrc'
    have hall_from_c : ∀ z : V', z ≠ c → E c.1 z.1 := by
      intro z hzc
      cases hconn' z c using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hzc
      | head hstep _ =>
        rename_i b _ _
        rcases hstep with hzu | huz
        · exact absurd (hc z b hzu) hzc
        · exact (hc b z huz) ▸ huz
    have hex : ∃ u w : V, E u w ∧ u ≠ c.1 := by
      by_contra h; push_neg at h; exact hnot_src ⟨c.1, h⟩
    obtain ⟨u, w, huw, huc⟩ := hex
    have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
    let Erev : V → V → Prop := fun a b => E b a
    have hsplit : (closedAll Erev).card =
        ((closedAll Erev).filter (fun S => c.1 ∈ S)).card +
        ((closedAll Erev).filter (fun S => c.1 ∉ S)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit]
    have hnot_c : ((closedAll Erev).filter (fun S => c.1 ∉ S)).card ≤ 2 := by
      have hsub : (closedAll Erev).filter (fun S => c.1 ∉ S) ⊆ ({∅, {x}} : Finset (Finset V)) := by
        intro S hS
        simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS
        have hSsub : S ⊆ {x} := by
          intro v hv
          by_contra hvx
          simp only [Finset.mem_singleton] at hvx
          by_cases hvc : v = c.1
          · exact hS.2 (hvc ▸ hv)
          · exact hS.2 (hS.1 v hv c.1 (hall_from_c ⟨v, hvx⟩ (fun h => hvc (congrArg Subtype.val h))))
        rcases Finset.subset_singleton_iff.mp hSsub with rfl | rfl <;> simp
      calc ((closedAll Erev).filter (fun S => c.1 ∉ S)).card
          ≤ ({∅, {x}} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hin_c : ((closedAll Erev).filter (fun S => c.1 ∈ S)).card ≤ 6 := by
      by_cases hwc : w = c.1
      · have hcu_e : E u c.1 := hwc ▸ huw
        have hsub : (closedAll Erev).filter (fun S => c.1 ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ u ∈ S) := by
          intro S hS
          simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS ⊢
          exact ⟨hS.2, hS.1 c.1 hS.2 u hcu_e⟩
        calc ((closedAll Erev).filter (fun S => c.1 ∈ S)).card
            ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ u ∈ S)).card :=
              Finset.card_le_card hsub
          _ = 2 ^ (Fintype.card V - 2) := card_filter_mem_two (Ne.symm huc)
          _ = 4 := by rw [hcard]; norm_num
          _ ≤ 6 := by omega
      · have hsub : (closedAll Erev).filter (fun S => c.1 ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (w ∈ S → u ∈ S)) := by
          intro S hS
          simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS ⊢
          exact ⟨hS.2, fun hw => hS.1 w hw u huw⟩
        calc ((closedAll Erev).filter (fun S => c.1 ∈ S)).card
            ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (w ∈ S → u ∈ S))).card :=
              Finset.card_le_card hsub
          _ = 3 * 2 ^ (Fintype.card V - 3) :=
              card_filter_mem_avoid_edge (Ne.symm hwc) (Ne.symm huc) huw_ne.symm
          _ = 6 := by rw [hcard]; norm_num
    omega
  have hcard_E' : (closedAll E').card ≤ 4 := by
    have hex1 : ∃ a b : V', E' a b := by
      have hne1 : ∃ u w : V', u ≠ w := by
        by_contra h; push_neg at h
        have : Fintype.card V' ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => h a b)
        omega
      obtain ⟨u, w, huw⟩ := hne1
      cases hconn' u w using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl huw
      | head hstep _ =>
        rename_i b _ _
        rcases hstep with huz | hzu
        · exact ⟨u, b, huz⟩
        · exact ⟨b, u, hzu⟩
    obtain ⟨a, b, hab⟩ := hex1
    have hab_ne : a ≠ b := fun h => hirr' a (h ▸ hab)
    have hex2 : ∃ u w : V', E' u w ∧ w ≠ b := by
      by_contra h; push_neg at h; exact hsink' ⟨b, h⟩
    obtain ⟨u, w, huw, hwb⟩ := hex2
    have huw_ne : u ≠ w := fun h => hirr' u (h ▸ huw)
    have hpow : Fintype.card (Finset V') = 8 := by
      rw [Fintype.card_finset, hcard']; norm_num
    by_cases hua : u = a
    · subst u
      have hwa : w ≠ a := huw_ne.symm
      have hsrc_a : ∃ p q : V', E' p q ∧ p ≠ a := by
        by_contra h; push_neg at h; exact hsrc' ⟨a, h⟩
      obtain ⟨p, q, hpq, hpa⟩ := hsrc_a
      have hpq_ne : p ≠ q := fun h => hirr' p (h ▸ hpq)
      have hf1 : ({a} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨a, Finset.mem_singleton_self a, b, hab, by simp [hab_ne.symm]⟩
      have hf2 : ({a, b} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨a, by simp, w, huw, by simp [hwa, hwb]⟩
      have hf3 : ({a, w} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨a, by simp, b, hab, by simp [hab_ne.symm, hwb.symm]⟩
      have hf4 : ({p} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨p, Finset.mem_singleton_self p, q, hpq, by simp [hpq_ne.symm]⟩
      let F : Finset (Finset V') := {{a}, {a, b}, {a, w}, {p}}
      have hFcard : F.card = 4 := by
        have h12 : ({a} : Finset V') ≠ {a, b} := by
          intro h; have : b ∈ ({a} : Finset V') := h ▸ by simp
          exact hab_ne (Finset.mem_singleton.mp this).symm
        have h13 : ({a} : Finset V') ≠ {a, w} := by
          intro h; have : w ∈ ({a} : Finset V') := h ▸ by simp
          exact hwa (Finset.mem_singleton.mp this)
        have h14 : ({a} : Finset V') ≠ {p} := by
          intro h; have : p ∈ ({a} : Finset V') := h ▸ by simp
          exact hpa (Finset.mem_singleton.mp this)
        have h23 : ({a, b} : Finset V') ≠ {a, w} := by
          intro h; have : b ∈ ({a, w} : Finset V') := h ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hba | hbw
          · exact hab_ne hba.symm
          · exact hwb hbw.symm
        have h24 : ({a, b} : Finset V') ≠ {p} := by
          intro h; have : a ∈ ({p} : Finset V') := h ▸ by simp
          exact hpa (Finset.mem_singleton.mp this).symm
        have h34 : ({a, w} : Finset V') ≠ {p} := by
          intro h; have : a ∈ ({p} : Finset V') := h ▸ by simp
          exact hpa (Finset.mem_singleton.mp this).symm
        simp only [F, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.card_singleton]
      have hdisj : Disjoint (closedAll E') F := by
        rw [Finset.disjoint_right]; intro S hS
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_univ (closedAll E' ∪ F)
      rw [Finset.card_union_of_disjoint hdisj, hFcard, hpow] at hle
      omega
    · have hf1 : ({a} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨a, Finset.mem_singleton_self a, b, hab, by simp [hab_ne.symm]⟩
      have hf2 : ({u} : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨u, Finset.mem_singleton_self u, w, huw, by simp [huw_ne.symm]⟩
      have hf3 : ({b}ᶜ : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨a, by simp [hab_ne], b, hab, by simp⟩
      have hf4 : ({w}ᶜ : Finset V') ∉ closedAll E' := by
        simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and]; push_neg
        exact ⟨u, by simp [huw_ne], w, huw, by simp⟩
      let F : Finset (Finset V') := {{a}, {u}, {b}ᶜ, {w}ᶜ}
      have hcard_c : ∀ v : V', ({v}ᶜ : Finset V').card = 2 := by
        intro v; rw [Finset.card_compl, Finset.card_singleton, hcard']
      have hFcard : F.card = 4 := by
        have h12 : ({a} : Finset V') ≠ {u} := fun h => hua (Finset.singleton_injective h).symm
        have h13 : ({a} : Finset V') ≠ {b}ᶜ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_singleton, hcard_c] at this; omega
        have h14 : ({a} : Finset V') ≠ {w}ᶜ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_singleton, hcard_c] at this; omega
        have h23 : ({u} : Finset V') ≠ {b}ᶜ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_singleton, hcard_c] at this; omega
        have h24 : ({u} : Finset V') ≠ {w}ᶜ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_singleton, hcard_c] at this; omega
        have h34 : ({b}ᶜ : Finset V') ≠ {w}ᶜ := fun h =>
          hwb (Finset.singleton_injective (compl_injective h)).symm
        simp only [F, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.card_singleton]
      have hdisj : Disjoint (closedAll E') F := by
        rw [Finset.disjoint_right]; intro S hS
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_univ (closedAll E' ∪ F)
      rw [Finset.card_union_of_disjoint hdisj, hFcard, hpow] at hle
      omega
  let proj : Finset V → Finset V' := fun S => Finset.univ.filter (fun v : V' => v.1 ∈ S)
  have hproj_mem : ∀ S ∈ closedAll E, proj S ∈ closedAll E' := by
    intro S hS
    simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and, proj, E'] at hS ⊢
    intro u hu w huw
    exact hS u.1 hu w.1 huw
  have hsplit : (closedAll E).card =
      ((closedAll E).filter (fun S => x ∈ S)).card +
      ((closedAll E).filter (fun S => x ∉ S)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit]
  have hinj_in : ((closedAll E).filter (fun S => x ∈ S)).card ≤ (closedAll E').card := by
    apply Finset.card_le_card_of_injOn proj
    · intro S hS; exact hproj_mem S (Finset.mem_filter.mp hS).1
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      ext v
      by_cases hvx : v = x
      · rw [hvx]; simp [hS₁.2, hS₂.2]
      · simpa [proj] using Finset.ext_iff.mp h ⟨v, hvx⟩
  have hinj_out : ((closedAll E).filter (fun S => x ∉ S)).card ≤ (closedAll E').card := by
    apply Finset.card_le_card_of_injOn proj
    · intro S hS; exact hproj_mem S (Finset.mem_filter.mp hS).1
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      ext v
      by_cases hvx : v = x
      · rw [hvx]; simp [hS₁.2, hS₂.2]
      · simpa [proj] using Finset.ext_iff.mp h ⟨v, hvx⟩
  omega

/-- Main inductive bound on all out-closed subsets of a non-star weakly connected digraph. -/
private lemma card_closedAll_nonstar_le (n : ℕ) (hn : 4 ≤ n) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (_hcard : Fintype.card V = n)
      (E : V → V → Prop) [DecidableRel E]
      (_hirr : ∀ x, ¬ E x x)
      (_hconn : ∀ u w : V, Relation.ReflTransGen (fun x y => E x y ∨ E y x) u w)
      (_hnot_sink : ¬ ∃ c : V, ∀ x y, E x y → y = c)
      (_hnot_src : ¬ ∃ c : V, ∀ x y, E x y → x = c),
      (closedAll E).card ≤ 3 * 2 ^ (n - 3) + 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    intro V _ _ hcard E _ hirr hconn hnot_sink hnot_src
    by_cases hm4 : m + 1 = 4
    · rw [hm4] at hcard ⊢
      have h8 := card_closedAll_nonstar_four hcard E hirr hconn hnot_sink hnot_src
      omega
    · have hm_ge4 : 4 ≤ m := by omega
      obtain ⟨x, ⟨y, hyx, hxy_edge⟩, hconn'⟩ := exists_noncut_vertex E (by omega) hconn
      let V' := {v : V // v ≠ x}
      have hcard' : Fintype.card V' = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      let E' : V' → V' → Prop := fun u w => E u.1 w.1
      -- Case 1: `H'` is a sink-star
      by_cases hsink' : ∃ c : V', ∀ u w : V', E' u w → w = c
      · obtain ⟨c, hc⟩ := hsink'
        have hall_to_c : ∀ z : V', z ≠ c → E z.1 c.1 := by
          intro z hzc
          cases hconn' z c using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hzc
          | head hstep _ =>
            rename_i b _ _
            rcases hstep with hzu | huz
            · exact (hc z b hzu) ▸ hzu
            · exact absurd (hc b z huz) hzc
        have hex : ∃ u w : V, E u w ∧ w ≠ c.1 := by
          by_contra h; push_neg at h; exact hnot_sink ⟨c.1, h⟩
        obtain ⟨u, w, huw, hwc⟩ := hex
        have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
        have hsplit : (closedAll E).card =
            ((closedAll E).filter (fun S => c.1 ∈ S)).card +
            ((closedAll E).filter (fun S => c.1 ∉ S)).card :=
          (Finset.card_filter_add_card_filter_not _).symm
        rw [hsplit]
        have hnot_c : ((closedAll E).filter (fun S => c.1 ∉ S)).card ≤ 2 := by
          have hsub : (closedAll E).filter (fun S => c.1 ∉ S) ⊆ ({∅, {x}} : Finset (Finset V)) := by
            intro S hS
            simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS
            have hSsub : S ⊆ {x} := by
              intro v hv
              by_contra hvx
              simp only [Finset.mem_singleton] at hvx
              by_cases hvc : v = c.1
              · exact hS.2 (hvc ▸ hv)
              · exact hS.2 (hS.1 v hv c.1 (hall_to_c ⟨v, hvx⟩ (fun h => hvc (congrArg Subtype.val h))))
            rcases Finset.subset_singleton_iff.mp hSsub with rfl | rfl <;> simp
          calc ((closedAll E).filter (fun S => c.1 ∉ S)).card
              ≤ ({∅, {x}} : Finset (Finset V)).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        have hin_c : ((closedAll E).filter (fun S => c.1 ∈ S)).card ≤ 3 * 2 ^ (m + 1 - 3) := by
          by_cases huc : u = c.1
          · have hcw_e : E c.1 w := huc ▸ huw
            have hsub : (closedAll E).filter (fun S => c.1 ∈ S) ⊆
                Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ w ∈ S) := by
              intro S hS
              simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS ⊢
              exact ⟨hS.2, hS.1 c.1 hS.2 w hcw_e⟩
            have hpow2 : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m + 1 - 3) := by
              have : m + 1 - 2 = (m + 1 - 3) + 1 := by omega
              rw [this, pow_succ]; ring
            calc ((closedAll E).filter (fun S => c.1 ∈ S)).card
                ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ w ∈ S)).card :=
                  Finset.card_le_card hsub
              _ = 2 ^ (Fintype.card V - 2) := card_filter_mem_two (Ne.symm hwc)
              _ = 2 * 2 ^ (m + 1 - 3) := by rw [hcard, hpow2]
              _ ≤ 3 * 2 ^ (m + 1 - 3) := by nlinarith [Nat.one_le_two_pow (n := m + 1 - 3)]
          · have hsub : (closedAll E).filter (fun S => c.1 ∈ S) ⊆
                Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (u ∈ S → w ∈ S)) := by
              intro S hS
              simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS ⊢
              exact ⟨hS.2, fun hu => hS.1 u hu w huw⟩
            calc ((closedAll E).filter (fun S => c.1 ∈ S)).card
                ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (u ∈ S → w ∈ S))).card :=
                  Finset.card_le_card hsub
              _ = 3 * 2 ^ (Fintype.card V - 3) :=
                  card_filter_mem_avoid_edge (Ne.symm huc) (Ne.symm hwc) huw_ne
              _ = 3 * 2 ^ (m + 1 - 3) := by rw [hcard]
        omega
      -- Case 2: `H'` is a source-star (dual to Case 1)
      by_cases hsrc' : ∃ c : V', ∀ u w : V', E' u w → u = c
      · rw [← card_closedAll_reverse E]
        obtain ⟨c, hc⟩ := hsrc'
        have hall_from_c : ∀ z : V', z ≠ c → E c.1 z.1 := by
          intro z hzc
          cases hconn' z c using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hzc
          | head hstep _ =>
            rename_i b _ _
            rcases hstep with hzu | huz
            · exact absurd (hc z b hzu) hzc
            · exact (hc b z huz) ▸ huz
        have hex : ∃ u w : V, E u w ∧ u ≠ c.1 := by
          by_contra h; push_neg at h; exact hnot_src ⟨c.1, h⟩
        obtain ⟨u, w, huw, huc⟩ := hex
        have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
        let Erev : V → V → Prop := fun a b => E b a
        have hsplit : (closedAll Erev).card =
            ((closedAll Erev).filter (fun S => c.1 ∈ S)).card +
            ((closedAll Erev).filter (fun S => c.1 ∉ S)).card :=
          (Finset.card_filter_add_card_filter_not _).symm
        rw [hsplit]
        have hnot_c : ((closedAll Erev).filter (fun S => c.1 ∉ S)).card ≤ 2 := by
          have hsub : (closedAll Erev).filter (fun S => c.1 ∉ S) ⊆ ({∅, {x}} : Finset (Finset V)) := by
            intro S hS
            simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS
            have hSsub : S ⊆ {x} := by
              intro v hv
              by_contra hvx
              simp only [Finset.mem_singleton] at hvx
              by_cases hvc : v = c.1
              · exact hS.2 (hvc ▸ hv)
              · exact hS.2 (hS.1 v hv c.1 (hall_from_c ⟨v, hvx⟩ (fun h => hvc (congrArg Subtype.val h))))
            rcases Finset.subset_singleton_iff.mp hSsub with rfl | rfl <;> simp
          calc ((closedAll Erev).filter (fun S => c.1 ∉ S)).card
              ≤ ({∅, {x}} : Finset (Finset V)).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        have hin_c : ((closedAll Erev).filter (fun S => c.1 ∈ S)).card ≤ 3 * 2 ^ (m + 1 - 3) := by
          by_cases hwc : w = c.1
          · have hcu_e : E u c.1 := hwc ▸ huw
            have hsub : (closedAll Erev).filter (fun S => c.1 ∈ S) ⊆
                Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ u ∈ S) := by
              intro S hS
              simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS ⊢
              exact ⟨hS.2, hS.1 c.1 hS.2 u hcu_e⟩
            have hpow2 : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m + 1 - 3) := by
              have : m + 1 - 2 = (m + 1 - 3) + 1 := by omega
              rw [this, pow_succ]; ring
            calc ((closedAll Erev).filter (fun S => c.1 ∈ S)).card
                ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ u ∈ S)).card :=
                  Finset.card_le_card hsub
              _ = 2 ^ (Fintype.card V - 2) := card_filter_mem_two (Ne.symm huc)
              _ = 2 * 2 ^ (m + 1 - 3) := by rw [hcard, hpow2]
              _ ≤ 3 * 2 ^ (m + 1 - 3) := by nlinarith [Nat.one_le_two_pow (n := m + 1 - 3)]
          · have hsub : (closedAll Erev).filter (fun S => c.1 ∈ S) ⊆
                Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (w ∈ S → u ∈ S)) := by
              intro S hS
              simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and, Erev] at hS ⊢
              exact ⟨hS.2, fun hw => hS.1 w hw u huw⟩
            calc ((closedAll Erev).filter (fun S => c.1 ∈ S)).card
                ≤ (Finset.univ.filter (fun S : Finset V => c.1 ∈ S ∧ (w ∈ S → u ∈ S))).card :=
                  Finset.card_le_card hsub
              _ = 3 * 2 ^ (Fintype.card V - 3) :=
                  card_filter_mem_avoid_edge (Ne.symm hwc) (Ne.symm huc) huw_ne.symm
              _ = 3 * 2 ^ (m + 1 - 3) := by rw [hcard]
        omega
      -- Case 3: `H'` is neither a sink-star nor a source-star!
      have hdir : ∀ (F : V → V → Prop) [DecidableRel F],
          (∀ v, ¬ F v v) →
          (∀ u w : V', Relation.ReflTransGen (fun a b : V' => F a.1 b.1 ∨ F b.1 a.1) u w) →
          (¬ ∃ c : V', ∀ u w : V', F u.1 w.1 → w = c) →
          (¬ ∃ c : V', ∀ u w : V', F u.1 w.1 → u = c) →
          F x y →
          (closedAll F).card ≤ 3 * 2 ^ (m + 1 - 3) + 2 := by
        intro F _ hFirr hFconn' hFnsink' hFnsrc' hFxy
        let F' : V' → V' → Prop := fun u w => F u.1 w.1
        have hIH : (closedAll F').card ≤ 3 * 2 ^ (m - 3) + 2 :=
          ih hm_ge4 hcard' F' (fun v => hFirr v.1) hFconn' hFnsink' hFnsrc'
        let proj : Finset V → Finset V' := fun S => Finset.univ.filter (fun v : V' => v.1 ∈ S)
        have hproj_mem : ∀ S ∈ closedAll F, proj S ∈ closedAll F' := by
          intro S hS
          simp only [closedAll, Finset.mem_filter, Finset.mem_univ, true_and, proj, F'] at hS ⊢
          intro u hu w huw; exact hS u.1 hu w.1 huw
        let y' : V' := ⟨y, hyx⟩
        have hsplit : (closedAll F).card =
            ((closedAll F).filter (fun S => x ∈ S)).card +
            ((closedAll F).filter (fun S => x ∉ S)).card :=
          (Finset.card_filter_add_card_filter_not _).symm
        rw [hsplit]
        have hinj_out : ((closedAll F).filter (fun S => x ∉ S)).card ≤ (closedAll F').card := by
          apply Finset.card_le_card_of_injOn proj
          · intro S hS; exact hproj_mem S (Finset.mem_filter.mp hS).1
          · intro S₁ hS₁ S₂ hS₂ h
            simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
            ext v
            by_cases hvx : v = x
            · rw [hvx]; simp [hS₁.2, hS₂.2]
            · simpa [proj] using Finset.ext_iff.mp h ⟨v, hvx⟩
        have hinj_in : ((closedAll F).filter (fun S => x ∈ S)).card ≤
            ((closedAll F').filter (fun S' => y' ∈ S')).card := by
          apply Finset.card_le_card_of_injOn proj
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter] at hS ⊢
            refine ⟨hproj_mem S hS.1, ?_⟩
            simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, y']
            exact (Finset.mem_filter.mp hS.1).2 x hS.2 y hFxy
          · intro S₁ hS₁ S₂ hS₂ h
            simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
            ext v
            by_cases hvx : v = x
            · rw [hvx]; simp [hS₁.2, hS₂.2]
            · simpa [proj] using Finset.ext_iff.mp h ⟨v, hvx⟩
        have hpow_step : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
          have : m + 1 - 3 = (m - 3) + 1 := by omega
          rw [this, pow_succ]; ring
        by_cases hex_ny : ∃ S₀' ∈ closedAll F', S₀' ≠ ∅ ∧ y' ∉ S₀'
        · obtain ⟨S₀', hS₀'_mem, hS₀'_ne, hS₀'_ny⟩ := hex_ny
          have hpair : ({∅, S₀'} : Finset (Finset V')) ⊆ (closedAll F').filter (fun S' => y' ∉ S') := by
            intro S' hS'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
            rcases hS' with rfl | rfl
            · simp [closedAll]
            · exact Finset.mem_filter.mpr ⟨hS₀'_mem, hS₀'_ny⟩
          have hge2 : 2 ≤ ((closedAll F').filter (fun S' => y' ∉ S')).card := by
            calc 2 = ({∅, S₀'} : Finset (Finset V')).card := by rw [Finset.card_pair hS₀'_ne.symm]
              _ ≤ ((closedAll F').filter (fun S' => y' ∉ S')).card := Finset.card_le_card hpair
          have hsum' := Finset.card_filter_add_card_filter_not (s := closedAll F') (p := fun S' => y' ∈ S')
          omega
        · push_neg at hex_ny
          have hex_e : ∃ u w : V', F' u w ∧ w ≠ y' := by
            by_contra h; push_neg at h; exact hFnsink' ⟨y', h⟩
          obtain ⟨u, w, huw, hwy'⟩ := hex_e
          have huw_ne : u ≠ w := fun h => hFirr u.1 (h ▸ huw)
          have hin_y' : ((closedAll F').filter (fun S' => y' ∈ S')).card ≤ 3 * 2 ^ (m - 3) := by
            by_cases huy' : u = y'
            · have hyw_e : F' y' w := huy' ▸ huw
              have hsub : (closedAll F').filter (fun S' => y' ∈ S') ⊆
                  Finset.univ.filter (fun S' : Finset V' => y' ∈ S' ∧ w ∈ S') := by
                intro S' hS'
                simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS' ⊢
                exact ⟨hS'.2, hS'.1 y' hS'.2 w hyw_e⟩
              have hpow2 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
                have : m - 2 = (m - 3) + 1 := by omega
                rw [this, pow_succ]; ring
              calc ((closedAll F').filter (fun S' => y' ∈ S')).card
                  ≤ (Finset.univ.filter (fun S' : Finset V' => y' ∈ S' ∧ w ∈ S')).card :=
                    Finset.card_le_card hsub
                _ = 2 ^ (Fintype.card V' - 2) := card_filter_mem_two (Ne.symm hwy')
                _ = 2 * 2 ^ (m - 3) := by rw [hcard', hpow2]
                _ ≤ 3 * 2 ^ (m - 3) := by nlinarith [Nat.one_le_two_pow (n := m - 3)]
            · have hsub : (closedAll F').filter (fun S' => y' ∈ S') ⊆
                  Finset.univ.filter (fun S' : Finset V' => y' ∈ S' ∧ (u ∈ S' → w ∈ S')) := by
                intro S' hS'
                simp only [Finset.mem_filter, closedAll, Finset.mem_univ, true_and] at hS' ⊢
                exact ⟨hS'.2, fun hu => hS'.1 u hu w huw⟩
              calc ((closedAll F').filter (fun S' => y' ∈ S')).card
                  ≤ (Finset.univ.filter (fun S' : Finset V' => y' ∈ S' ∧ (u ∈ S' → w ∈ S'))).card :=
                    Finset.card_le_card hsub
                _ = 3 * 2 ^ (Fintype.card V' - 3) :=
                    card_filter_mem_avoid_edge (Ne.symm huy') (Ne.symm hwy') huw_ne
                _ = 3 * 2 ^ (m - 3) := by rw [hcard']
          have hny_le1 : ((closedAll F').filter (fun S' => y' ∉ S')).card ≤ 1 := by
            have hsub : (closedAll F').filter (fun S' => y' ∉ S') ⊆ {∅} := by
              intro S' hS'
              simp only [Finset.mem_filter, Finset.mem_singleton] at hS' ⊢
              by_contra hne
              exact hS'.2 (hex_ny S' hS'.1 (Finset.nonempty_iff_ne_empty.mpr hne))
            calc ((closedAll F').filter (fun S' => y' ∉ S')).card
                ≤ ({∅} : Finset (Finset V')).card := Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton ∅
          have hsum' := Finset.card_filter_add_card_filter_not (s := closedAll F') (p := fun S' => y' ∈ S')
          omega
      rcases hxy_edge with hxy | hyx_e
      · exact hdir E hirr hconn' hsink' hsrc' hxy
      · rw [← card_closedAll_reverse E]
        refine hdir (fun a b => E b a) hirr ?_ ?_ ?_ hyx_e
        · intro u w
          induction hconn' u w with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih' => exact ih'.tail hstep.symm
        · rintro ⟨c, hc⟩; exact hsrc' ⟨c, fun u w h => hc w u h⟩
        · rintro ⟨c, hc⟩; exact hsink' ⟨c, fun u w h => hc w u h⟩

/-- **Non-Star Cut-Graph Theorem:** any weakly connected digraph `H = (V, E)` on `v ≥ 4` vertices
that is neither a pure sink-star nor a pure source-star has at most `3 * 2 ^ (v - 3)` proper
nonempty out-closed subsets. -/
theorem card_closed_nonempty_nonstar_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (hv : 4 ≤ Fintype.card V)
    (hirr : ∀ x, ¬ E x x)
    (hconn : ∀ u w : V, Relation.ReflTransGen (fun x y => E x y ∨ E y x) u w)
    (hnot_sink : ¬ ∃ c : V, ∀ x y, E x y → y = c)
    (hnot_src : ¬ ∃ c : V, ∀ x y, E x y → x = c) :
    (closedProperNonempty E).card ≤ 3 * 2 ^ (Fintype.card V - 3) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h2 := card_closedProperNonempty_add_two E hne
  have hle := card_closedAll_nonstar_le (Fintype.card V) hv rfl E hirr hconn hnot_sink hnot_src
  omega

end Cerny.NonStarCutGraph
