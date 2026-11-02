/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Insert

/-!
# Adding an edge inside a face, with the full rotation

`exists_planeMap_addEdge'` is `exists_planeMap_addEdge` of the Kuratowski library with the
rotation at the two new darts made explicit: the new dart `u → v` comes right after the dart
preceding `p`, and is followed by `p`; symmetrically at `v`. The proof is the library's.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (M : PlaneMap G) {u v : V}
  (huv : u ≠ v)

theorem exists_planeMap_addEdge' (hn : ¬ G.Adj u v) (p q : G.Dart) (hp : p.fst = u)
    (hq : q.fst = v) (hf : SameCycle M.facePerm p q) :
    ∃ P : PlaneMap (addE G u v huv),
      (∀ z : G.Dart, z ≠ M.rot⁻¹ p → z ≠ M.rot⁻¹ q → P.rot (incl huv z) = incl huv (M.rot z)) ∧
      P.rot (incl huv (M.rot⁻¹ p)) = newOut huv ∧ P.rot (newOut huv) = incl huv p ∧
      P.rot (incl huv (M.rot⁻¹ q)) = newIn huv ∧ P.rot (newIn huv) = incl huv q := by
  classical
  set ι := inclDart (G' := addE G u v huv) (fun _ _ => Iff.rfl) with hιdef
  have hι := inclDart_injective (G' := addE G u v huv) (fun _ _ => Iff.rfl)
  set c := newOut huv with hcdef
  set d := newIn huv with hddef
  have hcd : c ≠ d := fun e => huv (congrArg (fun z : (addE G u v huv).Dart => z.fst) e)
  have hc : c ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (u, v) := congrArg SimpleGraph.Dart.toProd hz
    have hadjz := z.adj
    rw [show z.fst = u from congrArg Prod.fst h', show z.snd = v from congrArg Prod.snd h']
      at hadjz
    exact hn hadjz
  have hd : d ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (v, u) := congrArg SimpleGraph.Dart.toProd hz
    have hadjz := z.adj
    rw [show z.fst = v from congrArg Prod.fst h', show z.snd = u from congrArg Prod.snd h']
      at hadjz
    exact hn hadjz.symm
  have hcover : ∀ e : (addE G u v huv).Dart, e ∈ Set.range ι ∨ e = c ∨ e = d := by
    intro e
    rcases e.adj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨e.toProd, h⟩, rfl⟩
    · exact Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
  have hpq : p ≠ q := fun e => huv (by rw [← hp, ← hq, e])
  have hpq' : M.rot⁻¹ p ≠ M.rot⁻¹ q := fun e => hpq (M.rot⁻¹.injective e)
  have hιc : ∀ z, ι z ≠ c := fun z e => hc ⟨z, e⟩
  have hιd : ∀ z, ι z ≠ d := fun z e => hd ⟨z, e⟩
  set σ0 := extPerm ι hι M.rot with hσ0
  set α0 := extPerm ι hι (dartSymm G) with hα0
  have hσ0c : σ0 c = c := extPerm_apply_of_not ι hι _ hc
  have hσ0d : σ0 d = d := extPerm_apply_of_not ι hι _ hd
  have hα0c : α0 c = c := extPerm_apply_of_not ι hι _ hc
  have hα0d : α0 d = d := extPerm_apply_of_not ι hι _ hd
  have hσ0ι : ∀ z, σ0 (ι z) = ι (M.rot z) := extPerm_apply ι hι _
  have hα0ι : ∀ z, α0 (ι z) = ι z.symm := extPerm_apply ι hι _
  set σ1 := insertBefore σ0 (ι p) c with hσ1
  set σ2 := insertBefore σ1 (ι q) d with hσ2
  have e1p : σ1 (ι (M.rot⁻¹ p)) = c :=
    insertBefore_apply_of_eq (by rw [hσ0ι, perm_apply_inv_self]) hσ0c (hιc p)
  have e1z : ∀ z, z ≠ M.rot⁻¹ p → σ1 (ι z) = ι (M.rot z) := fun z hz => by
    rw [insertBefore_apply_of_ne' _ (hιc z), hσ0ι]
    rw [hσ0ι]
    exact fun e => hz (by rw [← hι e]; simp)
  have e1c : σ1 c = ι p := insertBefore_apply_new
  have e1d : σ1 d = d := by
    rw [insertBefore_apply_of_ne' _ hcd.symm, hσ0d]
    rw [hσ0d]
    exact (hιd p).symm
  have e2q : σ2 (ι (M.rot⁻¹ q)) = d :=
    insertBefore_apply_of_eq (by rw [e1z _ hpq'.symm, perm_apply_inv_self]) e1d (hιd q)
  have e2z : ∀ z, z ≠ M.rot⁻¹ q → σ2 (ι z) = σ1 (ι z) := fun z hz => by
    refine insertBefore_apply_of_ne' ?_ (hιd z)
    intro e
    by_cases hzp : z = M.rot⁻¹ p
    · rw [hzp, e1p] at e
      exact hιc q e.symm
    · rw [e1z z hzp] at e
      exact hz (by rw [← hι e]; simp)
  have e2d : σ2 d = ι q := insertBefore_apply_new
  have e2c : σ2 c = ι p := by
    rw [insertBefore_apply_of_ne' _ hcd, e1c]
    rw [e1c]
    exact fun e => hpq (hι e)
  set φ := σ2 * α0 with hφ
  have hstep : ∀ z, φ (ι z) = ι (M.facePerm z) ∨ φ (φ (ι z)) = ι (M.facePerm z) := by
    intro z
    simp only [hφ, Perm.mul_apply, hα0ι, PlaneMap.facePerm_apply]
    by_cases hzq : z.symm = M.rot⁻¹ q
    · right
      rw [hzq, e2q, hα0d, e2d, perm_apply_inv_self]
    by_cases hzp : z.symm = M.rot⁻¹ p
    · right
      rw [e2z _ hzq, hzp, e1p, hα0c, e2c, perm_apply_inv_self]
    · left
      rw [e2z _ hzq, e1z _ hzp]
  have hpqφ : SameCycle φ (ι p) (ι q) := sameCycle_of_two_step ι hstep hf
  have hcφ : φ c = ι p := by rw [hφ, Perm.mul_apply, hα0c, e2c]
  have hdφ : φ d = ι q := by rw [hφ, Perm.mul_apply, hα0d, e2d]
  have hfcd : SameCycle φ c d := by
    have h1 : SameCycle φ c (ι p) := hcφ ▸ (sameCycle_apply_right.2 (SameCycle.refl φ c))
    have h2 : SameCycle φ d (ι q) := hdφ ▸ (sameCycle_apply_right.2 (SameCycle.refl φ d))
    exact h1.trans (hpqφ.trans h2.symm)
  have hdef0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_extPerm]
    exact M.eulerDefect_eq_zero
  have hdef1 : eulerDefect σ1 α0 = 0 := by
    rw [hσ1, eulerDefect_insertBefore hσ0c hα0c (hιc p), hdef0]
  have hdef2 : eulerDefect σ2 α0 = 0 := by
    rw [hσ2, eulerDefect_insertBefore e1d hα0d (hιd q), hdef1]
  have hdef : eulerDefect σ2 (α0 * swap c d) ≤ 0 :=
    (eulerDefect_mulSwap_right_le hcd hα0c hα0d hfcd).trans hdef2.le
  have hcard : Nat.card {e // e ∉ Set.range ι} ≤ 2 := by
    have : Function.Injective fun e : {e // e ∉ Set.range ι} => decide (e.1 = c) := by
      intro e e' h
      rcases hcover e.1 with h1 | h1 | h1
      · exact absurd h1 e.2
      · rcases hcover e'.1 with h2 | h2 | h2
        · exact absurd h2 e'.2
        · exact Subtype.ext (h1.trans h2.symm)
        · simp [h1, h2, Ne.symm hcd] at h
      · rcases hcover e'.1 with h2 | h2 | h2
        · exact absurd h2 e'.2
        · simp [h1, h2, Ne.symm hcd] at h
        · exact Subtype.ext (h1.trans h2.symm)
    have := Nat.card_le_card_of_injective _ this
    simpa using this
  have hcc : cycleCount σ2 ≤ Nat.card {w // ∃ t, (addE G u v huv).Adj w t} := by
    have h1 := cycleCount_insertBefore (σ := σ0) (h := ι p) hσ0c (hιc p)
    have h2 := cycleCount_insertBefore (σ := σ1) (h := ι q) e1d (hιd q)
    have h3 := cycleCount_extPerm ι hι M.rot
    rw [cycleCount_eq_card_nonisolated M.isRotationSystem] at h3
    have h4 : Nat.card {w // ∃ t, G.Adj w t} ≤ Nat.card {w // ∃ t, (addE G u v huv).Adj w t} :=
      Nat.card_le_card_of_injective (fun w => ⟨w.1, w.2.elim fun t ht => ⟨t, Or.inl ht⟩⟩)
        (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    rw [← hσ1] at h1
    rw [← hσ2] at h2
    rw [← hσ0] at h3
    omega
  have hα : ∀ e, (α0 * swap c d) e = e.symm := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hιc z) (hιd z), hα0ι]
      rfl
    · rw [Perm.mul_apply, swap_apply_left, hα0d]
      rfl
    · rw [Perm.mul_apply, swap_apply_right, hα0c]
      rfl
  have hfst : ∀ e, (σ2 e).fst = e.fst := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · by_cases hzq : z = M.rot⁻¹ q
      · rw [hzq, e2q]
        change v = (M.rot⁻¹ q).fst
        rw [M.fst_rot_inv, hq]
      by_cases hzp : z = M.rot⁻¹ p
      · rw [e2z _ hzq, hzp, e1p]
        change u = (M.rot⁻¹ p).fst
        rw [M.fst_rot_inv, hp]
      · rw [e2z _ hzq, e1z _ hzp]
        exact M.isRotationSystem.fst_apply z
    · rw [e2c]; exact hp
    · rw [e2d]; exact hq
  obtain ⟨P, hP⟩ := exists_planeMap_of_hypermap σ2 (α0 * swap c d) hdef id Function.bijective_id
    hα hfst hcc
  have hPr : ∀ e, P.rot e = σ2 e := fun e => by have := hP e; simpa only [id] using this
  refine ⟨P, fun z hzp hzq => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPr, e2z _ hzq, e1z _ hzp]
  · rw [hPr, e2z _ hpq', e1p]
  · rw [hPr, e2c]
  · rw [hPr, e2q]
  · rw [hPr, e2d]

end FabriciJendrol
