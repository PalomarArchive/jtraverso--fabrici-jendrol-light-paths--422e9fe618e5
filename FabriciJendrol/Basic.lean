/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Borodin.Discharging
public import Kotzig.Main
public import LeanPool.K5MinorFreeChoosability.Wagner.EdgeAdd
public import LeanPool.K5MinorFreeChoosability.Planar.MinorClosed
public import LeanPool.K5MinorFreeChoosability.Planar.Examples

/-!
# Faces of plane maps of `3`-connected graphs

* `3`-connectivity (`Kotzig.ThreeConnected`) gives connectivity and the separation property
  `NoSmallSep` used by the facial lemmas of the Kuratowski library.
* In a `3`-connected plane map, the vertex two steps along a face of length at least four from
  `u` is not adjacent to `u` (`not_adj_of_four_le_fLen`): otherwise the face and the face of the
  edge would share two vertices without sharing that edge.
* A planar graph has, in every nonempty set `S` of vertices, a vertex with at most five
  neighbours in `S` (`exists_few_nbrs`), by Kotzig's light edges applied to the induced subgraph.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

set_option linter.unusedSectionVars false

/-! ### Orbits -/

theorem pow_ne_pow {α : Type*} [Fintype α] (π : Perm α) (y : α) {i j : ℕ} (hij : i < j)
    (hj : j - i < (cls (SameCycle.setoid π) y).card) : (π ^ i) y ≠ (π ^ j) y := by
  intro h
  have h' : (π ^ (j - i)) y = y := by
    apply (π ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h]
  have := card_cls_le_of_pow π y (by omega) h'
  omega

theorem pow_inj {α : Type*} [Fintype α] (π : Perm α) (y : α) {i j : ℕ}
    (hi : i < (cls (SameCycle.setoid π) y).card) (hj : j < (cls (SameCycle.setoid π) y).card)
    (h : (π ^ i) y = (π ^ j) y) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (pow_ne_pow π y hij (by omega))
  · exact hij
  · exact absurd h.symm (pow_ne_pow π y hij (by omega))

/-! ### `3`-connectivity -/

theorem connected_of_threeConnected (h : ThreeConnected G) : G.Connected := by
  have hc := h.2 ∅ (by simp)
  have : Nonempty V := Fintype.card_pos_iff.1 (by have := h.1; omega)
  refine ⟨fun u v => ?_⟩
  exact (hc.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩).map (SimpleGraph.Embedding.induce _).toHom

theorem noSmallSep_of_threeConnected (h : ThreeConnected G) : NoSmallSep G Finset.univ := by
  intro A B hAB hcard hno
  by_contra hcon
  rw [not_or, Finset.not_subset, Finset.not_subset] at hcon
  obtain ⟨⟨a, haA, haB⟩, ⟨b, hbB, hbA⟩⟩ := hcon
  have hc := h.2 (A ∩ B) hcard
  have key : ∀ x y : ({v | v ∉ A ∩ B} : Set V),
      (G.induce ({v | v ∉ A ∩ B} : Set V)).Reachable x y → x.1 ∈ A → x.1 ∉ B → y.1 ∈ A := by
    intro x y ⟨p⟩
    induction p with
    | nil => intro hx _; exact hx
    | @cons x z y hxz p ih =>
      intro hxA hxB
      have hxz' : G.Adj x.1 z.1 := hxz
      have hz : z.1 ∉ A ∩ B := z.2
      have hzA : z.1 ∈ A := by
        by_contra hzA
        have hzB : z.1 ∈ B := by
          have : z.1 ∈ A ∪ B := by rw [hAB]; exact Finset.mem_univ _
          rcases Finset.mem_union.1 this with h' | h'
          · exact absurd h' hzA
          · exact h'
        exact hno x.1 hxA hxB z.1 hzB hzA hxz'
      exact ih hzA (fun hzB => hz (Finset.mem_inter.2 ⟨hzA, hzB⟩))
  have ha : a ∉ A ∩ B := fun h' => haB (Finset.mem_inter.1 h').2
  have hb : b ∉ A ∩ B := fun h' => hbA (Finset.mem_inter.1 h').1
  exact hbA (key ⟨a, ha⟩ ⟨b, hb⟩ (hc.preconnected _ _) haA haB)

theorem numComponents_le_one (M : PlaneMap G) (h : ThreeConnected G) :
    numComponents M.rot (dartSymm G) ≤ 1 :=
  numComponents_le_one_of_connected M.isRotationSystem (connected_of_threeConnected h)

/-! ### Faces -/

variable (M : PlaneMap G)

/-- Tails along a face are distinct within one turn. -/
theorem fst_pow_inj (h : ThreeConnected G) (a : G.Dart) {i j : ℕ} (hi : i < fLen M a)
    (hj : j < fLen M a) (hfst : ((M.facePerm ^ i) a).fst = ((M.facePerm ^ j) a).fst) : i = j := by
  apply pow_inj M.facePerm a hi hj
  refine M.eq_of_sameCycle_face_of_fst (fun _ _ _ => Finset.mem_univ _)
    (noSmallSep_of_threeConnected h) (numComponents_le_one M h) ?_ hfst
  exact ⟨(j : ℤ) - i, by
    rw [zpow_sub, zpow_natCast, zpow_natCast, Perm.mul_apply]; simp⟩

theorem fst_facePerm_pow_succ (a : G.Dart) (s : ℕ) :
    ((M.facePerm ^ (s + 1)) a).fst = ((M.facePerm ^ s) a).snd := by
  rw [pow_succ', Perm.mul_apply, fst_facePerm]

/-- **Long faces.** In a `3`-connected plane map, the vertex two steps along a face of length at
least four is not adjacent to the start. -/
theorem not_adj_of_four_le_fLen (h : ThreeConnected G) (a : G.Dart) (h4 : 4 ≤ fLen M a) :
    ¬ G.Adj a.fst ((M.facePerm ^ 2) a).fst := by
  intro hadj
  set e : G.Dart := ⟨(a.fst, ((M.facePerm ^ 2) a).fst), hadj⟩ with he
  have hsep := noSmallSep_of_threeConnected h
  have hK := numComponents_le_one M h
  have hS : ∀ u v, G.Adj u v → u ∈ (Finset.univ : Finset V) := fun _ _ _ => Finset.mem_univ _
  have hsnd : a.snd = ((M.facePerm ^ 1) a).fst := by rw [pow_one, fst_facePerm]
  have h12 : a.snd ≠ ((M.facePerm ^ 2) a).fst := by
    rw [hsnd]
    intro h'
    have := fst_pow_inj M h a (i := 1) (j := 2) (by omega) (by omega) h'
    omega
  by_cases hsame : SameCycle M.facePerm a e
  · -- the same face: then `e = a`
    have := M.eq_of_sameCycle_face_of_fst hS hsep hK hsame rfl
    exact h12 ((congrArg (fun d : G.Dart => d.snd) this).trans rfl)
  · have h02 : a.fst ≠ ((M.facePerm ^ 2) a).fst := by
      intro h'
      have := fst_pow_inj M h a (i := 0) (j := 2) (by omega) (by omega) (by rw [pow_zero]; exact h')
      omega
    rcases M.two_faces_share hS hsep hK (g₁ := a) (g₂ := e) (g₁' := (M.facePerm ^ 2) a)
      (g₂' := M.facePerm e) rfl (by rw [fst_facePerm]) h02 ⟨2, by simp⟩ ⟨1, by simp⟩ hsame
      with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h12 h1
    · -- `rot e = a`: the dart `e.symm` precedes `a` on its face
      set L := fLen M a with hL
      have hpred : M.facePerm e.symm = a := by rw [M.facePerm_apply]; exact h2
      have hlast : M.facePerm ((M.facePerm ^ (L - 1)) a) = a := by
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact pow_card_cls M.facePerm a
      have heq : e.symm = (M.facePerm ^ (L - 1)) a := M.facePerm.injective (hpred.trans hlast.symm)
      have hfst : ((M.facePerm ^ (L - 1)) a).fst = ((M.facePerm ^ 2) a).fst := by
        rw [← heq]; rfl
      have := fst_pow_inj M h a (by omega) (by omega) hfst
      omega

/-! ### Planar graphs and induced subgraphs -/

theorem isPlanar_induce (hG : IsPlanar G) (S : Set V) : IsPlanar (G.induce S) := by
  refine hG.of_isMinor ⟨{
    branch := fun w => {w.1}
    branch_nonempty := fun w => Finset.singleton_nonempty _
    branch_connected := fun w => ?_
    branch_disjoint := fun w w' hne => by
      rw [Finset.disjoint_singleton]
      exact fun h => hne (Subtype.ext h)
    branch_adjacent := fun w w' hww => ⟨w.1, Finset.mem_singleton_self _, w'.1,
      Finset.mem_singleton_self _, hww⟩ }⟩
  have : Nonempty (({w.1} : Finset V) : Set V) := ⟨⟨w.1, by simp⟩⟩
  refine ⟨fun x y => ?_⟩
  have hx : x = y := Subtype.ext (by
    have h1 := x.2; have h2 := y.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2])
  rw [hx]

/-- A planar graph has, in every nonempty set of vertices, a vertex with at most five neighbours
in that set. -/
theorem exists_few_nbrs (hG : IsPlanar G) (S : Finset V) (hS : S.Nonempty) :
    ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 5 := by
  by_contra hno
  push Not at hno
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hdeg : ∀ w : (S : Set V), 6 ≤ (G.induce (S : Set V)).degree w := by
    intro w
    have hsub : S.filter (G.Adj w.1) ⊆ ((G.induce (S : Set V)).neighborFinset w).map (Function.Embedding.subtype _) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_map]
      exact ⟨⟨y, hy.1⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hy.2, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at this
    have h6 := hno w.1 w.2
    omega
  obtain ⟨u, v, -, huv⟩ := light_edge_minDegree_four (isPlanar_induce hG _)
    (fun w => (hdeg w).trans' (by norm_num))
  have := hdeg u
  have := hdeg v
  omega

end FabriciJendrol
