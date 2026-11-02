/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.AddEdge

/-!
# Stellating a triangular face

Let `M` be a plane map of `G` all of whose faces are triangles (`Tri`), let `a` be a dart
`u → v` whose face is `u v w`, and let `y` be an isolated vertex. Then `stell G y u v w`, the
graph `G` with `y` joined to `u`, `v` and `w`, has a plane map all of whose faces are triangles
(`exists_stell`): the face `u v w` is replaced by `u v y`, `v w y` and `w u y`, and every other
face is unchanged. Faces are recorded by vertices (`Third P u v w`: the dart `u → v` exists and
its face continues to `w`), so that the statement survives the change of graph.

The plane map is built by attaching `y` to `u` inside the corner of the face at `u`
(`exists_planeMap_pendant`) and adding the edges `y v` and `y w` inside the face
(`exists_planeMap_addEdge'`). The resulting rotation was checked on concrete triangulations
with Jacobian (`graph.embedding.orientable.check`) and with a Certo sweep before formalizing.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every face is a triangle. -/
def Tri {G : SimpleGraph V} (P : PlaneMap G) : Prop := ∀ d, (P.facePerm ^ 3) d = d

/-- The dart `u → v` exists and its face continues to `w`. -/
def Third {G : SimpleGraph V} (P : PlaneMap G) (u v w : V) : Prop :=
  ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ (P.facePerm d).snd = w

/-- `G` with a vertex `y` joined to `u`, `v` and `w`. -/
def stell (G : SimpleGraph V) (y u v w : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = y ∧ (b = u ∨ b = v ∨ b = w)) ∨
    (b = y ∧ (a = u ∨ a = v ∨ a = w))))
  symm := ⟨fun a b h => by
    rcases h with h | ⟨hne, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr h⟩
    · exact Or.inr ⟨hne.symm, Or.inl h⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨hne, -⟩
    · exact G.loopless.irrefl a h
    · exact hne rfl⟩

/-! ### Transport along equal graphs -/

section Congr

variable {G₁ G₂ : SimpleGraph V} (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b)

/-- The darts of `G₁` as darts of `G₂`. -/
def tr (d : G₁.Dart) : G₂.Dart := ⟨d.toProd, (h _ _).1 d.adj⟩

theorem tr_bijective : Function.Bijective (tr h) := by
  refine ⟨fun d e hde => ?_, fun e => ⟨⟨e.toProd, (h _ _).2 e.adj⟩, rfl⟩⟩
  have := congrArg (fun x : G₂.Dart => x.toProd) hde
  exact (SimpleGraph.Dart.ext_iff _ _).2 this

theorem exists_planeMap_congr (P : PlaneMap G₁) :
    ∃ Q : PlaneMap G₂, ∀ d, Q.rot (tr h d) = tr h (P.rot d) := by
  classical
  refine exists_planeMap_of_hypermap P.rot (dartSymm G₁) P.eulerDefect_eq_zero.le (tr h)
    (tr_bijective h) (fun d => rfl) (fun d => P.isRotationSystem.fst_apply d) ?_
  rw [cycleCount_eq_card_nonisolated P.isRotationSystem]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun v => by
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, (h _ _).1 ht⟩
    · rintro ⟨t, ht⟩; exact ⟨t, (h _ _).2 ht⟩)).le

variable {h}

theorem facePerm_tr {P : PlaneMap G₁} {Q : PlaneMap G₂} (hQ : ∀ d, Q.rot (tr h d) = tr h (P.rot d))
    (d : G₁.Dart) : Q.facePerm (tr h d) = tr h (P.facePerm d) := by
  rw [Q.facePerm_apply, P.facePerm_apply, ← hQ]
  rfl

theorem tri_tr {P : PlaneMap G₁} {Q : PlaneMap G₂} (hQ : ∀ d, Q.rot (tr h d) = tr h (P.rot d))
    (hT : Tri P) : Tri Q := by
  intro e
  obtain ⟨d, rfl⟩ := (tr_bijective h).2 e
  have : ∀ n : ℕ, (Q.facePerm ^ n) (tr h d) = tr h ((P.facePerm ^ n) d) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, facePerm_tr hQ, ← Perm.mul_apply, ← pow_succ']
  rw [this, hT]

theorem third_tr {P : PlaneMap G₁} {Q : PlaneMap G₂} (hQ : ∀ d, Q.rot (tr h d) = tr h (P.rot d))
    {u v w : V} (ht : Third P u v w) : Third Q u v w := by
  obtain ⟨d, h1, h2, h3⟩ := ht
  exact ⟨tr h d, h1, h2, by rw [facePerm_tr hQ]; exact h3⟩

end Congr

/-! ### The stellation -/

section Stell

variable {G : SimpleGraph V} (M : PlaneMap G)

theorem ne_of_fst {X : SimpleGraph V} {d e : X.Dart} (h : d.fst ≠ e.fst) : d ≠ e :=
  fun h' => h (by rw [h'])

set_option maxHeartbeats 1000000 in
/-- **Stellating a triangular face.** -/
theorem exists_stell (hT : Tri M) (y : V) (hy : ∀ x, ¬ G.Adj y x) (a : G.Dart) :
    ∃ P : PlaneMap (stell G y a.fst a.snd (M.facePerm a).snd), Tri P ∧
      Third P a.fst a.snd y ∧ Third P a.snd (M.facePerm a).snd y ∧
      Third P (M.facePerm a).snd a.fst y ∧
      ∀ e : G.Dart, e ≠ a → e ≠ M.facePerm a → e ≠ (M.facePerm ^ 2) a →
        Third P e.fst e.snd (M.facePerm e).snd := by
  classical
  -- the face `u v w`
  set b := M.facePerm a with hb
  set c := M.facePerm b with hc
  have hc2 : (M.facePerm ^ 2) a = c := by rw [pow_two, Perm.mul_apply]
  have hca : M.facePerm c = a := by
    have := hT a
    rwa [pow_succ', Perm.mul_apply, hc2] at this
  set u := a.fst with hu
  set v := a.snd with hv
  set w := b.snd with hw
  have hbu : b.fst = v := fst_facePerm M a
  have hcw : c.fst = w := fst_facePerm M b
  have hcu : c.snd = u := by rw [← fst_facePerm M c, hca]
  have huv : u ≠ v := a.adj.ne
  have hvw : v ≠ w := by rw [← hbu]; exact b.adj.ne
  have hwu : w ≠ u := by rw [← hcw, ← hcu]; exact c.adj.ne
  have hny : ∀ x, x ≠ y → ∀ z, G.Adj x z → True := fun _ _ _ _ => trivial
  have huy : u ≠ y := fun e => hy v (e ▸ a.adj)
  have hvy : v ≠ y := fun e => hy w (by rw [← e, ← hbu]; exact b.adj)
  have hwy : w ≠ y := fun e => hy u (by rw [← e, ← hcw, ← hcu]; exact c.adj)
  -- the rotation around the face
  set r := c.symm with hr
  have hrot_r : M.rot r = a := by rw [← hca, M.facePerm_apply]
  have hrot_a : M.rot a.symm = b := by rw [hb, M.facePerm_apply]
  have hrot_b : M.rot b.symm = c := by rw [hc, M.facePerm_apply]
  have hr_fst : r.fst = u := hcu
  have has_ne_r : a.symm ≠ r := fun e => huv (by
    have := congrArg (fun d : G.Dart => d.fst) e
    simp only [hr] at this
    change v = c.snd at this
    rw [hcu] at this
    exact this.symm)
  have hbs_ne_r : b.symm ≠ r := fun e => hwu (by
    have := congrArg (fun d : G.Dart => d.fst) e
    change w = c.snd at this
    rwa [hcu] at this)
  have hbs_ne_as : b.symm ≠ a.symm := fun e => hvw (by
    have := congrArg (fun d : G.Dart => d.fst) e
    change w = v at this
    exact this.symm)
  -- step 1: the pendant `u y`
  have h1 : u ≠ y := huy
  obtain ⟨P1, hP1z, hP1r, hP1c, hP1d⟩ := exists_planeMap_pendant M h1 hy r hr_fst
  rw [hrot_r] at hP1c
  have hP1a : P1.rot (incl h1 a.symm) = incl h1 b := by rw [hP1z _ has_ne_r, hrot_a]
  have hP1b : P1.rot (incl h1 b.symm) = incl h1 c := by rw [hP1z _ hbs_ne_r, hrot_b]
  -- step 2: the edge `y v`
  have h2 : y ≠ v := hvy.symm
  have hn2 : ¬ (addE G u y h1).Adj y v := by
    rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact hy v h
    · exact huy h.symm
    · exact huv h.symm
  have f1 : P1.facePerm (newIn h1) = incl h1 a := by rw [P1.facePerm_apply]; exact hP1c
  have f2 : P1.facePerm (incl h1 a) = incl h1 b := by rw [P1.facePerm_apply]; exact hP1a
  obtain ⟨P2, hP2z, hP2p, hP2c, hP2q, hP2d⟩ := exists_planeMap_addEdge' P1 h2 hn2 (newIn h1)
    (incl h1 b) rfl hbu ⟨2, by rw [zpow_two, Perm.mul_apply, f1, f2]⟩
  have i1 : P1.rot⁻¹ (newIn h1) = newIn h1 := by rw [Perm.inv_eq_iff_eq, hP1d]
  have i2 : P1.rot⁻¹ (incl h1 b) = incl h1 a.symm := by rw [Perm.inv_eq_iff_eq, hP1a]
  rw [i1] at hP2p
  rw [i2] at hP2q
  have hne_in1 : ∀ z : G.Dart, incl h1 z ≠ newIn h1 := fun z e => by
    have := congrArg (fun d : (addE G u y h1).Dart => d.fst) e
    exact hy z.snd (by have hz := z.adj; change z.fst = y at this; rwa [this] at hz)
  have hne_out1 : newOut h1 ≠ newIn h1 := fun e => h1 (congrArg (fun d : (addE G u y h1).Dart => d.fst) e)
  have hP2b : P2.rot (incl h2 (incl h1 b.symm)) = incl h2 (incl h1 c) := by
    rw [hP2z _ (by rw [i1]; exact hne_in1 _) (by
      rw [i2]; exact fun e => hbs_ne_as (inclDart_injective _ e)), hP1b]
  -- step 3: the edge `y w`
  have h3 : y ≠ w := hwy.symm
  have hn3 : ¬ (addE (addE G u y h1) y v h2).Adj y w := by
    rintro ((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨-, h⟩ | ⟨h, -⟩)
    · exact hy w h
    · exact huy h.symm
    · exact hwu h
    · exact hvw h.symm
    · exact hvy h.symm
  have g1 : P2.facePerm (newOut h2) = incl h2 (incl h1 b) := by rw [P2.facePerm_apply]; exact hP2d
  have g2 : P2.facePerm (incl h2 (incl h1 b)) = incl h2 (incl h1 c) := by
    rw [P2.facePerm_apply]; exact hP2b
  obtain ⟨P3, hP3z, hP3p, hP3c, hP3q, hP3d⟩ := exists_planeMap_addEdge' P2 h3 hn3 (newOut h2)
    (incl h2 (incl h1 c)) rfl hcw ⟨2, by rw [zpow_two, Perm.mul_apply, g1, g2]⟩
  have j1 : P2.rot⁻¹ (newOut h2) = incl h2 (newIn h1) := by rw [Perm.inv_eq_iff_eq, hP2p]
  have j2 : P2.rot⁻¹ (incl h2 (incl h1 c)) = incl h2 (incl h1 b.symm) := by
    rw [Perm.inv_eq_iff_eq, hP2b]
  rw [j1] at hP3p
  rw [j2] at hP3q
  -- the final graph and its darts
  let ι : G.Dart → (addE (addE (addE G u y h1) y v h2) y w h3).Dart := fun z => incl h3 (incl h2 (incl h1 z))
  let Uy : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := incl h3 (incl h2 (newOut h1))
  let yU : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := incl h3 (incl h2 (newIn h1))
  let yV : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := incl h3 (newOut h2)
  let Vy : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := incl h3 (newIn h2)
  let yW : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := newOut h3
  let Wy : (addE (addE (addE G u y h1) y v h2) y w h3).Dart := newIn h3
  -- the final rotation
  have hl2 : ∀ z : G.Dart, z ≠ a.symm → P2.rot (incl h2 (incl h1 z)) = incl h2 (P1.rot (incl h1 z)) :=
    fun z hz => hP2z _ (by rw [i1]; exact hne_in1 _) (by
      rw [i2]; exact fun e => hz (inclDart_injective _ e))
  have hl3 : ∀ z : G.Dart, z ≠ b.symm →
      P3.rot (ι z) = incl h3 (P2.rot (incl h2 (incl h1 z))) := fun z hz =>
    hP3z _ (by
      rw [j1]; exact fun e => hne_in1 z (inclDart_injective _ e)) (by
      rw [j2]; exact fun e => hz (inclDart_injective _ (inclDart_injective _ e)))
  have R_old : ∀ z : G.Dart, z ≠ r → z ≠ a.symm → z ≠ b.symm → P3.rot (ι z) = ι (M.rot z) :=
    fun z hzr hza hzb => by rw [hl3 z hzb, hl2 z hza, hP1z z hzr]
  have R_r : P3.rot (ι r) = Uy := by
    rw [hl3 r hbs_ne_r.symm, hl2 r has_ne_r.symm, hP1r]
  have R_Uy : P3.rot Uy = ι a := by
    show P3.rot (incl h3 (incl h2 (newOut h1))) = _
    rw [hP3z _ (by rw [j1]; exact ne_of_fst huy) (by rw [j2]; exact ne_of_fst hwu.symm),
      hP2z _ (by rw [i1]; exact ne_of_fst huy) (by rw [i2]; exact ne_of_fst huv), hP1c]
  have R_yU : P3.rot yU = yW := hP3p
  have R_yW : P3.rot yW = yV := hP3c
  have R_yV : P3.rot yV = yU := by
    show P3.rot (incl h3 (newOut h2)) = _
    rw [hP3z _ (by
        rw [j1]; intro e; exact huv.symm (congrArg (fun d : (addE (addE G u y h1) y v h2).Dart => d.snd) e))
      (by rw [j2]; exact ne_of_fst hwy.symm), hP2c]
  have R_as : P3.rot (ι a.symm) = Vy := by rw [hl3 _ hbs_ne_as.symm, hP2q]
  have R_Vy : P3.rot Vy = ι b := by
    show P3.rot (incl h3 (newIn h2)) = _
    rw [hP3z _ (by rw [j1]; exact ne_of_fst hvy) (by rw [j2]; exact ne_of_fst hvw), hP2d]
  have R_bs : P3.rot (ι b.symm) = Wy := hP3q
  have R_Wy : P3.rot Wy = ι c := hP3d
  -- the final faces
  have F_a : P3.facePerm (ι a) = Vy := by rw [P3.facePerm_apply]; exact R_as
  have F_Vy : P3.facePerm Vy = yU := by rw [P3.facePerm_apply]; exact R_yV
  have F_yU : P3.facePerm yU = ι a := by rw [P3.facePerm_apply]; exact R_Uy
  have F_b : P3.facePerm (ι b) = Wy := by rw [P3.facePerm_apply]; exact R_bs
  have F_Wy : P3.facePerm Wy = yV := by rw [P3.facePerm_apply]; exact R_yW
  have F_yV : P3.facePerm yV = ι b := by rw [P3.facePerm_apply]; exact R_Vy
  have F_c : P3.facePerm (ι c) = Uy := by rw [P3.facePerm_apply]; exact R_r
  have F_Uy : P3.facePerm Uy = yW := by rw [P3.facePerm_apply]; exact R_yU
  have F_yW : P3.facePerm yW = ι c := by rw [P3.facePerm_apply]; exact R_Wy
  have F_old : ∀ e : G.Dart, e ≠ a → e ≠ b → e ≠ c → P3.facePerm (ι e) = ι (M.facePerm e) := by
    intro e hea heb hec
    rw [P3.facePerm_apply, M.facePerm_apply]
    exact R_old e.symm (fun h => hec (by rw [← SimpleGraph.Dart.symm_symm e, h]; rfl))
      (fun h => hea (by rw [← SimpleGraph.Dart.symm_symm e, h, SimpleGraph.Dart.symm_symm]))
      (fun h => heb (by rw [← SimpleGraph.Dart.symm_symm e, h, SimpleGraph.Dart.symm_symm]))
  -- the old darts off the face stay off the face
  have hoff : ∀ e : G.Dart, e ≠ a → e ≠ b → e ≠ c →
      M.facePerm e ≠ a ∧ M.facePerm e ≠ b ∧ M.facePerm e ≠ c := by
    intro e hea heb hec
    refine ⟨fun h => hec (M.facePerm.injective (h.trans hca.symm)),
      fun h => hea (M.facePerm.injective (h.trans hb)),
      fun h => heb (M.facePerm.injective (h.trans hc))⟩
  -- every face is a triangle
  have hcover : ∀ d : (addE (addE (addE G u y h1) y v h2) y w h3).Dart, (∃ z, d = ι z) ∨ d = Uy ∨ d = yU ∨ d = yV ∨ d = Vy ∨ d = yW ∨
      d = Wy := by
    intro d
    have hd := d.adj
    rcases hd with ((h | ⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨⟨d.toProd, h⟩, rfl⟩
    · exact Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2)))
    · exact Or.inr (Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2)))))))
  have hcube : ∀ x : (addE (addE (addE G u y h1) y v h2) y w h3).Dart, (P3.facePerm ^ 3) x = P3.facePerm (P3.facePerm (P3.facePerm x)) :=
    fun x => by simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
  have hT3 : Tri P3 := by
    intro d
    rw [hcube]
    rcases hcover d with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hza : z = a
      · subst hza; rw [F_a, F_Vy, F_yU]
      by_cases hzb : z = b
      · subst hzb; rw [F_b, F_Wy, F_yV]
      by_cases hzc : z = c
      · subst hzc; rw [F_c, F_Uy, F_yW]
      obtain ⟨h1a, h1b, h1c⟩ := hoff z hza hzb hzc
      obtain ⟨h2a, h2b, h2c⟩ := hoff _ h1a h1b h1c
      rw [F_old z hza hzb hzc, F_old _ h1a h1b h1c, F_old _ h2a h2b h2c]
      have := hT z
      rw [show (M.facePerm ^ 3) z = M.facePerm (M.facePerm (M.facePerm z)) by
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]] at this
      rw [this]
    · rw [F_Uy, F_yW, F_c]
    · rw [F_yU, F_a, F_Vy]
    · rw [F_yV, F_b, F_Wy]
    · rw [F_Vy, F_yU, F_a]
    · rw [F_yW, F_c, F_Uy]
    · rw [F_Wy, F_yV, F_b]
  -- transport to `stell`
  have hadj : ∀ p q, (addE (addE (addE G u y h1) y v h2) y w h3).Adj p q ↔ (stell G y u v w).Adj p q := by
    intro p q
    constructor
    · rintro (((h | ⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [e1, e2]; exact huy, Or.inr ⟨e2, Or.inl e1⟩⟩
      · exact Or.inr ⟨by rw [e1, e2]; exact huy.symm, Or.inl ⟨e1, Or.inl e2⟩⟩
      · exact Or.inr ⟨by rw [e1, e2]; exact hvy.symm, Or.inl ⟨e1, Or.inr (Or.inl e2)⟩⟩
      · exact Or.inr ⟨by rw [e1, e2]; exact hvy, Or.inr ⟨e2, Or.inr (Or.inl e1)⟩⟩
      · exact Or.inr ⟨by rw [e1, e2]; exact hwy.symm, Or.inl ⟨e1, Or.inr (Or.inr e2)⟩⟩
      · exact Or.inr ⟨by rw [e1, e2]; exact hwy, Or.inr ⟨e2, Or.inr (Or.inr e1)⟩⟩
    · rintro (h | ⟨-, ⟨e1, e2 | e2 | e2⟩ | ⟨e1, e2 | e2 | e2⟩⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨e1, e2⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨e1, e2⟩))
      · exact Or.inr (Or.inl ⟨e1, e2⟩)
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨e2, e1⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨e2, e1⟩))
      · exact Or.inr (Or.inr ⟨e2, e1⟩)
  obtain ⟨P, hP⟩ := exists_planeMap_congr hadj P3
  refine ⟨P, tri_tr hP hT3, third_tr hP ⟨ι a, rfl, rfl, by rw [F_a]; rfl⟩,
    third_tr hP ⟨ι b, hbu, rfl, by rw [F_b]; rfl⟩,
    third_tr hP ⟨ι c, hcw, hcu, by rw [F_c]; rfl⟩, fun e hea heb hec => ?_⟩
  rw [hc2] at hec
  exact third_tr hP ⟨ι e, rfl, rfl, by rw [F_old e hea heb hec]; rfl⟩

end Stell

end FabriciJendrol
