/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Gadget

/-!
# Only paths are light (Fabrici–Jendrol' 1997, Theorem 2)

For every connected planar graph `H` that is not a path and every `m` there is a `3`-connected
planar graph `G` containing `H` such that every copy of `H` in `G` has a vertex of degree at
least `m` (`only_paths_light`).

Complete `H` to an edge-maximal planar graph `T` on the same vertices; its faces are triangles
(`tri_of_maximal`). Put two chains of `m + 1` stellations in every face (`gadgetGraph`). The
result is a plane triangulation, hence `3`-connected (`threeConnected_of_tri`); every vertex of
`T` has degree at least `m + 1`, and the new vertices only see the corners of their face and the
new vertices at the neighbouring positions of the same face. A copy of `H` avoiding the heavy
vertices therefore lies on the line of one face with consecutive positions along its edges, so
`H` would be a path (`nonempty_iso_pathGraph`).
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A connected graph on at most two vertices is a path. -/
theorem iso_path_of_card_le_two {H : SimpleGraph W} (hc : H.Connected)
    (h2 : Fintype.card W ≤ 2) : Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card W)) := by
  classical
  let e := Fintype.equivFin W
  refine nonempty_iso_pathGraph (fun x => ((e x : ℕ) : ℤ)) (fun a b hab => ?_) hc
    (fun a b h => e.injective (Fin.ext (by
      have h' : ((e a : ℕ) : ℤ) = ((e b : ℕ) : ℤ) := h
      exact_mod_cast h')))
  have hne : e a ≠ e b := fun h => hab.ne (e.injective h)
  have ha := (e a).2; have hb := (e b).2
  have : (e a : ℕ) ≠ e b := fun h => hne (Fin.ext h)
  omega

/-- An edge-maximal planar supergraph. -/
theorem exists_maximal_planar (H : SimpleGraph W) (hp : IsPlanar H) :
    ∃ T : SimpleGraph W, H ≤ T ∧ IsPlanar T ∧
      ∀ x z (hxz : x ≠ z), ¬ T.Adj x z → ¬ IsPlanar (addE T x z hxz) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun G : SimpleGraph W => H ≤ G ∧ IsPlanar G)
    (fun G => G.edgeFinset.card) ⟨H, by simp [hp]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hmax
  refine ⟨T, hT.1, hT.2, fun x z hxz hn hpl => ?_⟩
  have hlt : T < addE T x z hxz := by
    refine lt_of_le_of_ne (fun a b h => Or.inl h) fun h => hn ?_
    rw [h]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have := hmax _ ⟨hT.1.trans hlt.le, hpl⟩
  have := Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.2 hlt)
  omega

set_option maxHeartbeats 1000000 in
/-- **Fabrici–Jendrol' (1997), Theorem 2.** If `H` is a connected planar graph which is not a
path, then for every `m` there is a `3`-connected planar graph containing `H` in which every copy
of `H` has a vertex of degree at least `m`. -/
theorem only_paths_light (H : SimpleGraph W) (hc : H.Connected) (hp : IsPlanar H)
    (hnp : ¬ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card W))) (m : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (_ : DecidableRel G.Adj),
      IsPlanar G ∧ ThreeConnected G ∧
      (∃ f : W → U, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∧
      ∀ f : W → U, Function.Injective f → (∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
        ∃ x, m ≤ G.degree (f x) := by
  classical
  have h3 : 3 ≤ Fintype.card W := by
    by_contra h
    exact hnp (iso_path_of_card_le_two hc (by omega))
  obtain ⟨T, hHT, hTp, hmax⟩ := exists_maximal_planar H hp
  obtain ⟨M⟩ := hTp
  have hTc : T.Connected := hc.mono hHT
  have hT : Tri M := tri_of_maximal M hTc h3 hmax
  -- every vertex has a neighbour
  have hnb : ∀ x : W, ∃ y, T.Adj x y := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
      by_contra h
      push Not at h
      have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
      omega
    obtain ⟨p⟩ := hTc.preconnected x y
    cases p with
    | nil => exact absurd rfl hy
    | cons h _ => exact ⟨_, h⟩
  -- the faces
  let Fc := M.Face
  haveI : Finite Fc := Quotient.finite _
  haveI : Fintype Fc := Fintype.ofFinite _
  haveI : DecidableEq Fc := Classical.decEq _
  let rep : Fc → T.Dart := fun q => Quotient.out q
  have hface : ∀ q q', SameCycle M.facePerm (rep q) (rep q') → q = q' := by
    intro q q' h
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound h
  have hcover : ∀ d : T.Dart, ∃ q, SameCycle M.facePerm (rep q) d :=
    fun d => ⟨Quotient.mk _ d, Quotient.mk_out (s := SameCycle.setoid M.facePerm) d⟩
  set G := gadgetGraph M rep (r := m) with hG
  obtain ⟨P, hTP⟩ := exists_planeMap_gadget M rep (r := m) hT hface
  have hGc : G.Connected := gadget_connected M rep (r := m) hTc
  -- at least four vertices
  have h4 : 4 ≤ Fintype.card (GV W Fc m) := by
    obtain ⟨x⟩ := hTc.nonempty
    obtain ⟨y, hxy⟩ := hnb x
    have hFc : 0 < Fintype.card Fc := Fintype.card_pos_iff.2 ⟨Quotient.mk _ ⟨(x, y), hxy⟩⟩
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have hle := le_foldl_gad M rep ((Finset.univ : Finset Fc).toList)
    (T.map (inlE (Fc := Fc) (r := m)))
  refine ⟨GV W Fc m, inferInstance, inferInstance, G, inferInstance, ⟨P⟩,
    threeConnected_of_tri P hTP hGc h4, ⟨Sum.inl, Sum.inl_injective, fun a b h =>
      hle ((SimpleGraph.map_adj_apply (f := inlE (Fc := Fc) (r := m))).2 (hHT h))⟩, ?_⟩
  intro f hf hhom
  by_contra hlight
  push Not at hlight
  -- every vertex of the copy is new
  have hnew : ∀ x, ∃ q j, f x = Sum.inr (q, j) := by
    intro x
    rcases hfx : f x with y | ⟨q, j⟩
    · have := le_degree_gadget M rep (r := m) hT hface hcover y (hnb y)
      have h' := hlight x
      rw [hfx] at h'
      rw [← hG] at this
      rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card] at h' this
      omega
    · exact ⟨q, j, rfl⟩
  choose fq fj hfqj using hnew
  have hstep : ∀ a b, H.Adj a b → fq a = fq b ∧
      (gpos (fj a) = gpos (fj b) + 1 ∨ gpos (fj b) = gpos (fj a) + 1) := by
    intro a b h
    have := hhom a b h
    rw [hfqj a, hfqj b] at this
    exact light_step M rep this
  -- the whole copy sits in one face
  obtain ⟨w0⟩ := hc.nonempty
  have hsame : ∀ x, fq x = fq w0 := by
    intro x
    obtain ⟨p⟩ := hc.preconnected w0 x
    have : ∀ a b (p : H.Walk a b), fq a = fq b := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hstep _ _ h).1.trans ih
    exact (this _ _ p).symm
  apply hnp
  refine nonempty_iso_pathGraph (fun x => gpos (fj x)) (fun a b h => (hstep a b h).2) hc ?_
  intro a b h
  apply hf
  rw [hfqj a, hfqj b, hsame a, hsame b, gpos_inj h]

end FabriciJendrol
