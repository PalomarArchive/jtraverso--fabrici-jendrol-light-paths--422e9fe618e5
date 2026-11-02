/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.TriConn

/-!
# Maximal planar graphs are triangulated

* A planar graph has no five pairwise adjacent vertices (`false_of_five`).
* A new vertex can be joined to four consecutive corners of a face (`isPlanar_fan4`).
* Plane maps transport along an embedding of the vertex set (`exists_planeMap_map`), which
  provides a spare isolated vertex.
* A connected graph on at least three vertices that is edge-maximal planar has a plane map all of
  whose faces are triangles (`tri_of_maximal`): two distinct vertices on a common face are
  adjacent (otherwise the edge could be added inside the face); a face of length at least four
  then either passes twice through the neighbour of a vertex of degree one, or contains four
  consecutive distinct, pairwise adjacent vertices, and a new vertex joined to them inside the
  face would create `K₅`.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A planar graph has no five pairwise adjacent vertices. -/
theorem false_of_five {G : SimpleGraph V} (hG : IsPlanar G) (f : Fin 5 → V)
    (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : False := by
  refine cliqueMinorFree_five_of_isPlanar hG ⟨{
    branch := fun i => {f i}
    branch_nonempty := fun i => Finset.singleton_nonempty _
    branch_connected := fun i => ?_
    branch_disjoint := fun i j hij => by
      rw [Finset.disjoint_singleton]
      exact (hf i j hij).ne
    branch_adjacent := fun i j hij => ⟨f i, Finset.mem_singleton_self _, f j,
      Finset.mem_singleton_self _, hf i j hij⟩ }⟩
  have : Nonempty (({f i} : Finset V) : Set V) := ⟨⟨f i, by simp⟩⟩
  refine ⟨fun x y => ?_⟩
  have hx : x = y := Subtype.ext (by
    have h1 := x.2; have h2 := y.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2])
  rw [hx]

section Fan

variable {G : SimpleGraph V} (M : PlaneMap G)

set_option maxHeartbeats 1000000 in
/-- **Four corners.** If the first four tails along a face are distinct and `y` is isolated, the
graph with `y` joined to them is planar. -/
theorem isPlanar_fan4 (y : V) (hy : ∀ x, ¬ G.Adj y x) (d0 : G.Dart)
    (h01 : d0.fst ≠ ((M.facePerm ^ 2) d0).fst) (h13 : (M.facePerm d0).fst ≠ ((M.facePerm ^ 3) d0).fst)
    (h03 : d0.fst ≠ ((M.facePerm ^ 3) d0).fst) :
    ∃ G' : SimpleGraph V, IsPlanar G' ∧ G ≤ G' ∧ ∀ i : Fin 4, G'.Adj y ((M.facePerm ^ i.val) d0).fst := by
  classical
  set d1 := M.facePerm d0 with hd1
  set d2 := M.facePerm d1 with hd2
  set d3 := M.facePerm d2 with hd3
  have e2 : (M.facePerm ^ 2) d0 = d2 := by rw [pow_two, Perm.mul_apply]
  have e3 : (M.facePerm ^ 3) d0 = d3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, Perm.mul_apply, e2, pow_one]
  rw [e2] at h01
  rw [e3] at h13 h03
  set x0 := d0.fst
  set x1 := d1.fst
  set x2 := d2.fst
  set x3 := d3.fst
  have hx1 : d0.snd = x1 := (fst_facePerm M d0).symm
  have hx2 : d1.snd = x2 := (fst_facePerm M d1).symm
  have hx3 : d2.snd = x3 := (fst_facePerm M d2).symm
  have h0 : x0 ≠ x1 := by rw [← hx1]; exact d0.adj.ne
  have h1 : x1 ≠ x2 := by rw [← hx2]; exact d1.adj.ne
  have h2 : x2 ≠ x3 := by rw [← hx3]; exact d2.adj.ne
  have hy0 : x0 ≠ y := fun e => hy x1 (by rw [← e, ← hx1]; exact d0.adj)
  have hy1 : x1 ≠ y := fun e => hy x2 (by rw [← e, ← hx2]; exact d1.adj)
  have hy2 : x2 ≠ y := fun e => hy x3 (by rw [← e, ← hx3]; exact d2.adj)
  have hy3 : x3 ≠ y := fun e => hy (d3.snd) (by rw [← e]; exact d3.adj)
  -- the dart before `d0`
  set p0 := M.facePerm⁻¹ d0 with hp0
  set r := p0.symm with hr
  have hrot_r : M.rot r = d0 := by
    rw [hr, ← M.facePerm_apply, hp0]; simp
  have hr_fst : r.fst = x0 := by
    change p0.snd = d0.fst
    rw [← fst_facePerm M p0, hp0]; simp
  have hrot0 : M.rot d0.symm = d1 := by rw [hd1, M.facePerm_apply]
  have hrot1 : M.rot d1.symm = d2 := by rw [hd2, M.facePerm_apply]
  have hrot2 : M.rot d2.symm = d3 := by rw [hd3, M.facePerm_apply]
  have hne : ∀ {X : SimpleGraph V} {d e : X.Dart} {p q : V}, d.fst = p → e.fst = q → p ≠ q → d ≠ e :=
    fun hp hq h h' => h (by rw [← hp, ← hq, h'])
  have hs0 : d0.symm.fst = x1 := hx1
  have hs1 : d1.symm.fst = x2 := hx2
  have hs2 : d2.symm.fst = x3 := hx3
  -- step 1: the pendant `x0 y`
  obtain ⟨P1, hP1z, hP1r, hP1c, hP1d⟩ := exists_planeMap_pendant M hy0 hy r hr_fst
  rw [hrot_r] at hP1c
  have hP1a : ∀ z : G.Dart, z ≠ r → P1.rot (incl hy0 z) = incl hy0 (M.rot z) := hP1z
  have f1 : P1.facePerm (newIn hy0) = incl hy0 d0 := by rw [P1.facePerm_apply]; exact hP1c
  have f2 : P1.facePerm (incl hy0 d0) = incl hy0 d1 := by
    rw [P1.facePerm_apply]
    change P1.rot (incl hy0 d0.symm) = _
    rw [hP1a d0.symm (hne hs0 hr_fst h0.symm), hrot0]
  -- step 2: `y x1`
  have hn2 : ¬ (addE G x0 y hy0).Adj y x1 := by
    rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact hy x1 h
    · exact hy0 h.symm
    · exact h0 h.symm
  obtain ⟨P2, hP2z, hP2p, hP2c, hP2q, hP2d⟩ := exists_planeMap_addEdge' P1 hy1.symm hn2 (newIn hy0)
    (incl hy0 d1) rfl rfl ⟨2, by rw [zpow_two, Perm.mul_apply, f1, f2]⟩
  have i1 : P1.rot⁻¹ (newIn hy0) = newIn hy0 := by rw [Perm.inv_eq_iff_eq, hP1d]
  have i2 : P1.rot⁻¹ (incl hy0 d1) = incl hy0 d0.symm := by
    rw [Perm.inv_eq_iff_eq, hP1a d0.symm (hne hs0 hr_fst h0.symm), hrot0]
  rw [i1] at hP2z hP2p
  rw [i2] at hP2z hP2q
  have g1 : P2.facePerm (newOut hy1.symm) = incl hy1.symm (incl hy0 d1) := by
    rw [P2.facePerm_apply]; exact hP2d
  have g2 : P2.facePerm (incl hy1.symm (incl hy0 d1)) = incl hy1.symm (incl hy0 d2) := by
    rw [P2.facePerm_apply]
    change P2.rot (incl hy1.symm (incl hy0 d1.symm)) = _
    rw [hP2z (incl hy0 d1.symm) (hne hs1 rfl hy2) (hne hs1 hs0 h1.symm),
      hP1a d1.symm (hne hs1 hr_fst h01.symm), hrot1]
  -- step 3: `y x2`
  have hn3 : ¬ (addE (addE G x0 y hy0) y x1 hy1.symm).Adj y x2 := by
    rintro ((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨-, h⟩ | ⟨h, -⟩)
    · exact hy x2 h
    · exact hy0 h.symm
    · exact h01 h.symm
    · exact h1 h.symm
    · exact hy1 h.symm
  obtain ⟨P3, hP3z, hP3p, hP3c, hP3q, hP3d⟩ := exists_planeMap_addEdge' P2 hy2.symm hn3
    (newOut hy1.symm) (incl hy1.symm (incl hy0 d2)) rfl rfl
    ⟨2, by rw [zpow_two, Perm.mul_apply, g1, g2]⟩
  have j1 : P2.rot⁻¹ (newOut hy1.symm) = incl hy1.symm (newIn hy0) := by
    rw [Perm.inv_eq_iff_eq, hP2p]
  have j2 : P2.rot⁻¹ (incl hy1.symm (incl hy0 d2)) = incl hy1.symm (incl hy0 d1.symm) := by
    rw [Perm.inv_eq_iff_eq]
    symm
    rw [hP2z (incl hy0 d1.symm) (hne hs1 rfl hy2) (hne hs1 hs0 h1.symm),
      hP1a d1.symm (hne hs1 hr_fst h01.symm), hrot1]
  rw [j1] at hP3z
  rw [j2] at hP3z
  have k1 : P3.facePerm (newOut hy2.symm) = incl hy2.symm (incl hy1.symm (incl hy0 d2)) := by
    rw [P3.facePerm_apply]; exact hP3d
  have k2 : P3.facePerm (incl hy2.symm (incl hy1.symm (incl hy0 d2))) =
      incl hy2.symm (incl hy1.symm (incl hy0 d3)) := by
    rw [P3.facePerm_apply]
    change P3.rot (incl hy2.symm (incl hy1.symm (incl hy0 d2.symm))) = _
    rw [hP3z (incl hy1.symm (incl hy0 d2.symm)) (hne hs2 rfl hy3) (hne hs2 hs1 h2.symm),
      hP2z (incl hy0 d2.symm) (hne hs2 rfl hy3) (hne hs2 hs0 (fun h => h13 h.symm)),
      hP1a d2.symm (hne hs2 hr_fst h03.symm), hrot2]
  -- step 4: `y x3`
  have hn4 : ¬ (addE (addE (addE G x0 y hy0) y x1 hy1.symm) y x2 hy2.symm).Adj y x3 := by
    rintro (((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩ | ⟨h, -⟩)
    · exact hy x3 h
    · exact hy0 h.symm
    · exact h03 h.symm
    · exact h13 h.symm
    · exact hy1 h.symm
    · exact h2 h.symm
    · exact hy2 h.symm
  obtain ⟨P4, -⟩ := exists_planeMap_addEdge' P3 hy3.symm hn4 (newOut hy2.symm)
    (incl hy2.symm (incl hy1.symm (incl hy0 d3))) rfl rfl
    ⟨2, by rw [zpow_two, Perm.mul_apply, k1, k2]⟩
  refine ⟨_, ⟨P4⟩, fun a b h => Or.inl (Or.inl (Or.inl (Or.inl h))), fun i => ?_⟩
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · show _ ∨ _; exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · show _ ∨ _
    exact Or.inl (Or.inr (Or.inl ⟨rfl, by rw [e2]⟩))
  · show _ ∨ _
    exact Or.inr (Or.inl ⟨rfl, by rw [e3]⟩)

end Fan

/-! ### Transport along an embedding of the vertices -/

section Map

variable {V' : Type*} [Fintype V'] [DecidableEq V'] {G : SimpleGraph V} (f : V ↪ V')

/-- The darts of `G` as darts of `G.map f`. -/
def mapDart (d : G.Dart) : (G.map f).Dart :=
  ⟨(f d.fst, f d.snd), (SimpleGraph.map_adj_apply (f := f)).2 d.adj⟩

theorem mapDart_bijective : Function.Bijective (mapDart (G := G) f) := by
  refine ⟨fun d e h => ?_, fun e => ?_⟩
  · have h1 := congrArg (fun x : (G.map f).Dart => x.toProd) h
    simp only [mapDart, Prod.mk.injEq] at h1
    exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (f.injective h1.1) (f.injective h1.2))
  · obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).1 e.adj
    exact ⟨⟨(a, b), hab⟩, (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext ha hb)⟩

theorem exists_planeMap_map (P : PlaneMap G) :
    ∃ Q : PlaneMap (G.map f), ∀ d, Q.rot (mapDart f d) = mapDart f (P.rot d) := by
  classical
  refine exists_planeMap_of_hypermap P.rot (dartSymm G) P.eulerDefect_eq_zero.le (mapDart f)
    (mapDart_bijective f) (fun d => rfl)
    (fun d => by change f (P.rot d).fst = f d.fst; rw [P.isRotationSystem.fst_apply]) ?_
  rw [cycleCount_eq_card_nonisolated P.isRotationSystem]
  exact Nat.card_le_card_of_injective (fun v => ⟨f v.1, v.2.elim fun t ht =>
      ⟨f t, (SimpleGraph.map_adj_apply (f := f)).2 ht⟩⟩)
    (fun a b h => Subtype.ext (f.injective (by have h' := congrArg Subtype.val h; exact h')))

theorem facePerm_pow_map {P : PlaneMap G} {Q : PlaneMap (G.map f)}
    (hQ : ∀ d, Q.rot (mapDart f d) = mapDart f (P.rot d)) (d : G.Dart) (n : ℕ) :
    (Q.facePerm ^ n) (mapDart f d) = mapDart f ((P.facePerm ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, Q.facePerm_apply, pow_succ', Perm.mul_apply,
      P.facePerm_apply, ← hQ]
    rfl

end Map

/-! ### Maximal planar graphs -/

theorem sameCycle_pow {α : Type*} (π : Perm α) (z : α) (i j : ℕ) :
    SameCycle π ((π ^ i) z) ((π ^ j) z) :=
  ⟨(j : ℤ) - i, by rw [zpow_sub, zpow_natCast, zpow_natCast, Perm.mul_apply]; simp⟩

set_option maxHeartbeats 1000000 in
/-- **Maximal planar graphs are triangulated.** -/
theorem tri_of_maximal {T : SimpleGraph V} [DecidableRel T.Adj] (M : PlaneMap T)
    (hconn : T.Connected) (h3 : 3 ≤ Fintype.card V)
    (hmax : ∀ x z (hxz : x ≠ z), ¬ T.Adj x z → ¬ IsPlanar (addE T x z hxz)) : Tri M := by
  classical
  -- two distinct vertices on a face are adjacent
  have hA : ∀ (d : T.Dart) (i j : ℕ), ((M.facePerm ^ i) d).fst ≠ ((M.facePerm ^ j) d).fst →
      T.Adj ((M.facePerm ^ i) d).fst ((M.facePerm ^ j) d).fst := by
    intro d i j hne
    by_contra hn
    obtain ⟨P, -⟩ := exists_planeMap_addEdge (G' := addE T _ _ hne) M (fun _ _ => Iff.rfl) hn
      ((M.facePerm ^ i) d) ((M.facePerm ^ j) d) rfl rfl (sameCycle_pow _ _ i j)
    exact hmax _ _ hne hn ⟨P⟩
  -- the unique neighbour of a vertex of degree one
  have huniq : ∀ a b z, T.degree a = 1 → T.Adj a b → T.Adj a z → z = b := by
    intro a b z ha hb hz
    exact Finset.card_le_one.1 (by rw [T.card_neighborFinset_eq_degree, ha])
      z ((T.mem_neighborFinset a z).2 hz) b ((T.mem_neighborFinset a b).2 hb)
  intro d0
  set x : ℕ → V := fun i => ((M.facePerm ^ i) d0).fst with hx
  have hsnd : ∀ i, ((M.facePerm ^ i) d0).snd = x (i + 1) := fun i => by
    simp only [hx]; rw [fst_facePerm_pow_succ]
  have hdart : ∀ i, T.Adj (x i) (x (i + 1)) := fun i => by
    have := ((M.facePerm ^ i) d0).adj
    rwa [hsnd] at this
  -- no vertex is met twice at distance two
  have hII : ∀ i, x i ≠ x (i + 2) := by
    intro i hi
    set e := (M.facePerm ^ i) d0 with he
    have hφe : M.facePerm e = e.symm := by
      apply (SimpleGraph.Dart.ext_iff _ _).2
      refine Prod.ext (fst_facePerm M e) ?_
      change (M.facePerm e).snd = e.fst
      rw [he, ← Perm.mul_apply, ← pow_succ', hsnd, show i + 1 + 1 = i + 2 by ring, ← hi]
    have hfix : M.rot e.symm = e.symm := by rw [← M.facePerm_apply]; exact hφe
    have hdegb : T.degree e.snd = 1 := by
      have hle := card_cls_le_of_pow M.rot e.symm (m := 1) (by norm_num)
        (by rw [pow_one]; exact hfix)
      rw [card_cls_rot] at hle
      have := (T.degree_pos_iff_exists_adj e.snd).2 ⟨e.fst, e.adj.symm⟩
      change T.degree e.snd ≤ 1 at hle
      omega
    -- the tail of `e` has a second neighbour
    have hdega : 2 ≤ T.degree e.fst := by
      by_contra hlt
      have hdega1 : T.degree e.fst = 1 := by
        have := (T.degree_pos_iff_exists_adj e.fst).2 ⟨e.snd, e.adj⟩
        omega
      obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ e.fst ∧ c ≠ e.snd := by
        by_contra hno
        push Not at hno
        have hsub : (Finset.univ : Finset V) ⊆ {e.fst, e.snd} := fun c _ => by
          by_cases h : c = e.fst
          · simp [h]
          · simp [hno c h]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_univ] at h1
        have h2 := Finset.card_le_two (a := e.fst) (b := e.snd)
        omega
      obtain ⟨w⟩ := hconn.preconnected e.fst c
      have hstay : ∀ p q (w : T.Walk p q), (p = e.fst ∨ p = e.snd) → (q = e.fst ∨ q = e.snd) := by
        intro p q w
        induction w with
        | nil => exact id
        | @cons a b c' hab w ih =>
          intro ha
          apply ih
          rcases ha with rfl | rfl
          · exact Or.inr (huniq _ _ _ hdega1 e.adj hab)
          · exact Or.inl (huniq _ _ _ hdegb e.adj.symm hab)
      rcases hstay _ _ w (Or.inl rfl) with h | h
      · exact hca h
      · exact hcb h
    have hrot : M.rot e ≠ e := by
      intro h
      have hle := card_cls_le_of_pow M.rot e (m := 1) (by norm_num) (by rw [pow_one]; exact h)
      rw [card_cls_rot] at hle
      change T.degree e.fst ≤ 1 at hle
      omega
    -- the next dart along the face leaves `e.fst` towards a vertex other than `e.snd`
    have hg : (M.facePerm ^ (i + 2)) d0 = M.rot e := by
      rw [show i + 2 = (i + 1) + 1 by ring, pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply,
        ← he, hφe, M.facePerm_apply, SimpleGraph.Dart.symm_symm]
    have hgs : (M.rot e).snd ≠ e.snd := by
      intro h
      exact hrot ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (M.isRotationSystem.fst_apply e) h))
    have hgf : (M.rot e).snd ≠ e.fst := by
      have := (M.rot e).adj
      rw [M.isRotationSystem.fst_apply] at this
      exact this.ne.symm
    have h13 : x (i + 1) = e.snd := (hsnd i).symm
    have h33 : x (i + 3) = (M.rot e).snd := by rw [← hg, hsnd]
    have hadj := hA d0 (i + 1) (i + 3) (by
      change x (i + 1) ≠ x (i + 3)
      rw [h13, h33]
      exact hgs.symm)
    change T.Adj (x (i + 1)) (x (i + 3)) at hadj
    rw [h13, h33] at hadj
    exact hgf (huniq _ _ _ hdegb e.adj.symm hadj)
  -- period three, or four consecutive distinct vertices
  by_cases hper : ∀ i, x i = x (i + 3)
  · apply (SimpleGraph.Dart.ext_iff _ _).2
    refine Prod.ext (hper 0).symm ?_
    change ((M.facePerm ^ 3) d0).snd = d0.snd
    rw [hsnd 3, ← hper 1]
    have h1 := hsnd 0
    rw [pow_zero] at h1
    exact h1.symm
  · exfalso
    push Not at hper
    obtain ⟨i, hi⟩ := hper
    set d := (M.facePerm ^ i) d0 with hd
    have hpow : ∀ k, ((M.facePerm ^ k) d).fst = x (i + k) := fun k => by
      simp only [hx, hd]
      rw [← Perm.mul_apply, ← pow_add, add_comm]
    -- lift to a vertex type with a spare vertex
    obtain ⟨Q, hQ⟩ := exists_planeMap_map (Function.Embedding.some (α := V)) M
    have hnone : ∀ z, ¬ (T.map (Function.Embedding.some (α := V))).Adj none z := by
      intro z h
      obtain ⟨a, b, -, ha, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
      exact Option.some_ne_none a ha
    have hfst : ∀ k, ((Q.facePerm ^ k) (mapDart _ d)).fst = some (x (i + k)) := fun k => by
      rw [facePerm_pow_map _ hQ]
      change some ((M.facePerm ^ k) d).fst = _
      rw [hpow]
    have hII1 : x (i + 1) ≠ x (i + 3) := by
      have := hII (i + 1); rwa [show i + 1 + 2 = i + 3 by ring] at this
    have hd0 : (mapDart (Function.Embedding.some (α := V)) d).fst = some (x i) := rfl
    obtain ⟨G', hG', hle, hy⟩ := isPlanar_fan4 Q none hnone (mapDart _ d)
      (by rw [hd0, hfst 2]; exact fun h => hII i (Option.some_injective _ h))
      (by
        rw [show Q.facePerm (mapDart _ d) = (Q.facePerm ^ 1) (mapDart _ d) by rw [pow_one],
          hfst 1, hfst 3]
        exact fun h => hII1 (Option.some_injective _ h))
      (by rw [hd0, hfst 3]; exact fun h => hi (Option.some_injective _ h))
    -- the five vertices
    have hTG : ∀ a b, T.Adj a b → G'.Adj (some a) (some b) := fun a b h =>
      hle ((SimpleGraph.map_adj_apply (f := Function.Embedding.some)).2 h)
    have hy' : ∀ k : Fin 4, G'.Adj none (some (x (i + k.val))) := fun k => by
      have := hy k; rwa [hfst] at this
    have a01 := hdart i
    have a12 : T.Adj (x (i + 1)) (x (i + 2)) := hdart (i + 1)
    have a23 : T.Adj (x (i + 2)) (x (i + 3)) := hdart (i + 2)
    have a02 : T.Adj (x i) (x (i + 2)) := hA d0 i (i + 2) (hII i)
    have a13 : T.Adj (x (i + 1)) (x (i + 3)) := hA d0 (i + 1) (i + 3) hII1
    have a03 : T.Adj (x i) (x (i + 3)) := hA d0 i (i + 3) hi
    let f : Fin 5 → Option V := ![some (x i), some (x (i + 1)), some (x (i + 2)),
      some (x (i + 3)), none]
    refine false_of_five hG' f (fun a b hab => ?_)
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | exact hTG _ _ a01 | exact (hTG _ _ a01).symm
      | exact hTG _ _ a12 | exact (hTG _ _ a12).symm
      | exact hTG _ _ a23 | exact (hTG _ _ a23).symm
      | exact hTG _ _ a02 | exact (hTG _ _ a02).symm
      | exact hTG _ _ a13 | exact (hTG _ _ a13).symm
      | exact hTG _ _ a03 | exact (hTG _ _ a03).symm
      | exact (hy' 0).symm | exact (hy' 1).symm | exact (hy' 2).symm | exact (hy' 3).symm
      | exact hy' 0 | exact hy' 1 | exact hy' 2 | exact hy' 3


end FabriciJendrol
