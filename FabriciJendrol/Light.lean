/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Basic

/-!
# Light paths in `3`-connected plane graphs (Fabrici–Jendrol' 1997, Theorem 1)

Every `3`-connected planar graph containing a path on `k` vertices contains one whose vertices
all have degree at most `5 k` (`light_path`).

The proof follows the one reproduced in the survey of Jendrol' and Voss. Call a vertex *major* if
its degree exceeds `5 k`. By induction on the number of non-edges:

* if a major vertex `u` lies on a face of length at least four, the vertex two steps along the
  face is not adjacent to `u`; adding that edge inside the face keeps the graph planar and
  `3`-connected, and a light path of the larger graph avoids the new edge, since `u` is major;
* otherwise every face at a major vertex is a triangle, so the neighbours of a major vertex `x`
  are cyclically adjacent (`adj_snd_rot_inv`). The major vertices induce a planar graph, so some
  major `x` has at most five major neighbours, and among its more than `5 k` neighbours in
  rotation order some `k` consecutive ones are minor (`wheel_path`).
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path on `k` vertices. -/
def IsKPath (G : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ (i : ℕ) (h : i + 1 < k), G.Adj (f ⟨i, Nat.lt_of_succ_lt h⟩) (f ⟨i + 1, h⟩)

theorem degree_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G ≤ G') (v : V) : G.degree v ≤ G'.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw

/-- `G` with one more edge `uv`. -/
def addE (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨fun a b h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl a h
    · exact huv (h1.symm.trans h2)
    · exact huv (h2.symm.trans h1)⟩

open Classical in
/-- The non-edges, as ordered pairs of distinct vertices. -/
noncomputable def nonEdges (G : SimpleGraph V) : Finset (V × V) :=
  Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2)

/-- **Windows.** If a `D`-periodic set of positions has fewer than `D / k` elements per period,
some window of `k` consecutive positions avoids it. -/
theorem exists_window (D k : ℕ) (hD : 0 < D) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ m, P m ↔ P (m % D)) (hQ : ((Finset.range D).filter P).card * k < D) :
    ∃ i < D, ∀ j < k, ¬ P (i + j) := by
  by_contra hno
  push Not at hno
  -- each window meets the set
  have hlow : ∀ i ∈ Finset.range D, 1 ≤ ((Finset.range k).filter (fun j => P (i + j))).card := by
    intro i hi
    obtain ⟨j, hj, hPj⟩ := hno i (Finset.mem_range.1 hi)
    exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hPj⟩⟩
  -- each shift meets the set at most `|Q|` times
  have hshift : ∀ j, ((Finset.range D).filter (fun i => P (i + j))).card ≤
      ((Finset.range D).filter P).card := by
    intro j
    refine Finset.card_le_card_of_injOn (fun i => (i + j) % D) (fun i hi => ?_)
      (fun a ha b hb hab => ?_)
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
      exact ⟨Nat.mod_lt _ hD, (hper _).1 hi.2⟩
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
      have h1 : (a + j) % D = (b + j) % D := hab
      have h2 : a % D = b % D := Nat.ModEq.add_right_cancel' j h1
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2
  have hsum : ∑ i ∈ Finset.range D, ((Finset.range k).filter (fun j => P (i + j))).card =
      ∑ j ∈ Finset.range k, ((Finset.range D).filter (fun i => P (i + j))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 := Finset.card_nsmul_le_sum _ _ 1 hlow
  have h2 : ∑ j ∈ Finset.range k, ((Finset.range D).filter (fun i => P (i + j))).card ≤
      ∑ _j ∈ Finset.range k, ((Finset.range D).filter P).card := Finset.sum_le_sum (fun j _ => hshift j)
  simp only [Finset.card_range, smul_eq_mul, mul_one, Finset.sum_const] at h1 h2
  rw [hsum] at h1
  have : D ≤ ((Finset.range D).filter P).card * k := by rw [mul_comm]; omega
  omega

section Wheel

variable {G : SimpleGraph V} [DecidableRel G.Adj] (M : PlaneMap G)

set_option linter.unusedSectionVars false

theorem three_le_fLen (hδ : ∀ v, 3 ≤ G.degree v) (c : G.Dart) : 3 ≤ fLen M c := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < fLen M c := card_cls_pos _ _
  have hp : (M.facePerm ^ fLen M c) c = c := pow_card_cls M.facePerm c
  rcases (show fLen M c = 1 ∨ fLen M c = 2 by omega) with h1 | h2
  · rw [h1, pow_one] at hp
    have := fst_facePerm M c
    rw [hp] at this
    exact G.loopless.irrefl _ (this ▸ c.adj)
  · rw [h2, pow_two, Perm.mul_apply] at hp
    -- the dart `facePerm c` is `c.symm`
    have hy : M.facePerm c = c.symm := by
      refine (SimpleGraph.Dart.ext_iff _ _).2 ?_
      have e1 := fst_facePerm M c
      have e2 := fst_facePerm M (M.facePerm c)
      rw [hp] at e2
      exact Prod.ext e1 e2.symm
    have hfix : M.rot c.symm = c.symm := by rw [← M.facePerm_apply]; exact hy
    have hle := card_cls_le_of_pow M.rot c.symm (m := 1) (by norm_num) (by rw [pow_one]; exact hfix)
    rw [card_cls_rot] at hle
    have := hδ c.symm.fst
    omega

/-- At a triangular face, consecutive neighbours in the rotation are adjacent. -/
theorem adj_snd_rot_inv (c : G.Dart) (h3 : fLen M c = 3) :
    G.Adj c.snd (M.rot⁻¹ c).snd := by
  have hp : (M.facePerm ^ 3) c = c := by rw [← h3]; exact pow_card_cls M.facePerm c
  have h1 : M.rot ((M.facePerm ^ 2) c).symm = c := by
    rw [← M.facePerm_apply, ← Perm.mul_apply, ← pow_succ']; exact hp
  have h2 : ((M.facePerm ^ 2) c).symm = M.rot⁻¹ c := Perm.eq_inv_iff_eq.2 h1
  have e1 : (M.facePerm c).fst = c.snd := fst_facePerm M c
  have e2 : (M.facePerm c).snd = (M.rot⁻¹ c).snd := by
    rw [← h2]
    change (M.facePerm c).snd = ((M.facePerm ^ 2) c).fst
    rw [show (2 : ℕ) = 1 + 1 from rfl, fst_facePerm_pow_succ, pow_one]
  have hadj := (M.facePerm c).adj
  rw [e1, e2] at hadj
  exact hadj

/-- **Around a major vertex.** If every face at `x` is a triangle, `x` has more than `5 k`
neighbours and at most five of them are major, some `k` consecutive neighbours of `x` form a
light path. -/
theorem wheel_path (hδ : ∀ v, 3 ≤ G.degree v) (k : ℕ) (hk : 1 ≤ k) (x : V)
    (htri : ∀ a : G.Dart, a.fst = x → fLen M a < 4) (hx : 5 * k < G.degree x)
    (hfew : ((Finset.univ.filter (fun v => 5 * k < G.degree v)).filter (G.Adj x)).card ≤ 5) :
    ∃ f, IsKPath G k f ∧ ∀ i, G.degree (f i) ≤ 5 * k := by
  -- a dart at `x`
  obtain ⟨y, hy⟩ : ∃ y, G.Adj x y := by
    have : 0 < (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 this
    exact ⟨y, (G.mem_neighborFinset x y).1 hy⟩
  set d0 : G.Dart := ⟨(x, y), hy⟩ with hd0
  set D := G.degree x with hD
  have hcard : (cls (SameCycle.setoid M.rot) d0).card = D := card_cls_rot M d0
  have hDpos : 0 < D := by omega
  set nb : ℕ → V := fun m => ((M.rot ^ m) d0).snd with hnb
  have hfst : ∀ m, ((M.rot ^ m) d0).fst = x := fun m => fst_rot_pow M d0 m
  have htri3 : ∀ m, fLen M ((M.rot ^ m) d0) = 3 := fun m =>
    le_antisymm (by have := htri _ (hfst m); omega) (three_le_fLen M hδ _)
  -- consecutive neighbours are adjacent
  have hadj : ∀ m, G.Adj (nb m) (nb (m + 1)) := by
    intro m
    have := adj_snd_rot_inv M ((M.rot ^ (m + 1)) d0) (htri3 _)
    have e : M.rot⁻¹ ((M.rot ^ (m + 1)) d0) = (M.rot ^ m) d0 := by
      rw [pow_succ', Perm.mul_apply]; simp
    rw [e] at this
    exact this.symm
  -- neighbours are distinct within one turn
  have hne : ∀ a b, a < b → b - a < D → nb a ≠ nb b := by
    intro a b hab hba h
    have hdart : (M.rot ^ a) d0 = (M.rot ^ b) d0 :=
      (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (by rw [hfst, hfst]) h)
    exact pow_ne_pow M.rot d0 hab (by rw [hcard]; exact hba) hdart
  -- periodicity
  have hper : ∀ m, nb m = nb (m % D) := by
    intro m
    have hpow : (M.rot ^ D) d0 = d0 := by rw [← hcard]; exact pow_card_cls M.rot d0
    simp only [hnb]
    conv_lhs => rw [← Nat.mod_add_div m D]
    rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self hpow]
  -- at most five major positions in one turn
  have hQ : ((Finset.range D).filter (fun m => 5 * k < G.degree (nb m))).card ≤ 5 := by
    refine le_trans ?_ hfew
    refine Finset.card_le_card_of_injOn nb (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq]
      refine ⟨hi.2, ?_⟩
      have := ((M.rot ^ i) d0).adj
      rw [hfst] at this
      exact this
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hne _ _ h (by omega) hij
      · exact hne _ _ h (by omega) hij.symm
  obtain ⟨i, -, hminor⟩ := exists_window D k hDpos (fun m => 5 * k < G.degree (nb m))
    (fun m => by
      show 5 * k < G.degree (nb m) ↔ 5 * k < G.degree (nb (m % D))
      rw [← hper m]) (by
      have := Nat.mul_le_mul_right k hQ
      omega)
  refine ⟨fun j => nb (i + j.val), ⟨fun j1 j2 h => ?_, fun j hj => ?_⟩, fun j => ?_⟩
  · by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h' | h'
    · exact hne _ _ (by omega) (by have := j2.2; omega) h
    · exact hne _ _ (by omega) (by have := j1.2; omega) h.symm
  · have := hadj (i + j)
    rwa [show i + j + 1 = i + (j + 1) by ring] at this
  · have := hminor j.val j.2
    simp only [not_lt] at this
    exact this

end Wheel

/-- The induction on the number of non-edges. -/
theorem light_path_aux (k : ℕ) (hk : 1 ≤ k) : ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
    (nonEdges G).card = n → IsPlanar G → ThreeConnected G → (∃ f, IsKPath G k f) →
    ∃ f, IsKPath G k f ∧ ∀ i, G.degree (f i) ≤ 5 * k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hG h3 hP
  obtain ⟨M⟩ := hG
  have hδ := three_le_degree_of_threeConnected h3
  by_cases hA : ∃ a : G.Dart, 5 * k < G.degree a.fst ∧ 4 ≤ fLen M a
  · -- a major vertex on a long face: add a chord
    obtain ⟨a, hmaj, h4⟩ := hA
    have hnadj := not_adj_of_four_le_fLen M h3 a h4
    have huw : a.fst ≠ ((M.facePerm ^ 2) a).fst := by
      intro h'
      have := fst_pow_inj M h3 a (i := 0) (j := 2) (by omega) (by omega) (by rw [pow_zero]; exact h')
      omega
    classical
    obtain ⟨P, -⟩ := exists_planeMap_addEdge (G' := addE G a.fst ((M.facePerm ^ 2) a).fst huw) M (fun _ _ => Iff.rfl) hnadj a
      ((M.facePerm ^ 2) a) rfl rfl ⟨2, by simp⟩
    have hle : G ≤ addE G a.fst ((M.facePerm ^ 2) a).fst huw := fun x y h => Or.inl h
    have h3' : ThreeConnected (addE G a.fst ((M.facePerm ^ 2) a).fst huw) :=
      ⟨h3.1, fun S hS => (h3.2 S hS).mono (fun x y h => Or.inl h)⟩
    have hsub : nonEdges (addE G a.fst ((M.facePerm ^ 2) a).fst huw) ⊂ nonEdges G := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(a.fst, ((M.facePerm ^ 2) a).fst), ?_, ?_⟩
        · simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨huw, hnadj⟩
        · simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
          exact fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
      · intro e he
        simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.1, fun h => he.2 (Or.inl h)⟩
    have hlt : (nonEdges (addE G a.fst ((M.facePerm ^ 2) a).fst huw)).card < n := hn ▸ Finset.card_lt_card hsub
    obtain ⟨f, hf, hdeg⟩ := ih _ hlt _ rfl ⟨P⟩ h3'
      (hP.imp fun f hf => ⟨hf.1, fun i h => Or.inl (hf.2 i h)⟩)
    refine ⟨f, ⟨hf.1, fun i h => ?_⟩, fun i => (degree_le_of_le hle _).trans (hdeg i)⟩
    have hmaj' := (degree_le_of_le hle a.fst).trans' hmaj
    rcases hf.2 i h with h' | ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h'
    · have := hdeg ⟨i, by omega⟩
      rw [h1] at this
      omega
    · have := hdeg ⟨i + 1, h⟩
      rw [h2] at this
      omega
  · push Not at hA
    by_cases hmaj : ∃ v, 5 * k < G.degree v
    · -- every face at a major vertex is a triangle
      obtain ⟨v, hv⟩ := hmaj
      set Maj := Finset.univ.filter (fun v => 5 * k < G.degree v) with hMaj
      obtain ⟨x, hxM, hfew⟩ := exists_few_nbrs ⟨M⟩ Maj ⟨v, by simp [hMaj, hv]⟩
      have hx : 5 * k < G.degree x := by simpa [hMaj] using hxM
      exact wheel_path M hδ k hk x (fun a ha => hA a (ha ▸ hx)) hx hfew
    · -- no major vertex: the given path is light
      push Not at hmaj
      obtain ⟨f, hf⟩ := hP
      exact ⟨f, hf, fun i => hmaj _⟩

/-- **Fabrici–Jendrol' (1997).** Every `3`-connected planar graph containing a path on `k`
vertices contains such a path whose vertices all have degree at most `5 k`. -/
theorem light_path {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPlanar G)
    (h3 : ThreeConnected G) (k : ℕ) (hk : 1 ≤ k) (hP : ∃ f, IsKPath G k f) :
    ∃ f, IsKPath G k f ∧ ∀ i, G.degree (f i) ≤ 5 * k :=
  light_path_aux k hk _ G rfl hG h3 hP

end FabriciJendrol
