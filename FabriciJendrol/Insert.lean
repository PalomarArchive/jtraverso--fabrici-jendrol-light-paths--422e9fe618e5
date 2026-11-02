/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Light

/-!
# Attaching a pendant vertex inside a corner

Let `M` be a plane map of `G`, let `y` be an isolated vertex and let `r` be a dart leaving `x`.
Then `G + xy` has a plane map whose rotation inserts the new dart `x → y` right after `r` and
agrees with `M` everywhere else (`exists_planeMap_pendant`). The proof follows
`exists_planeMap_addEdge` of the Kuratowski library: the new dart `x → y` is inserted in the
rotation cycle of `x`, the new dart `y → x` is a fixed point of the rotation, and the reversal
gains the transposition of the two new darts; both insertions keep the Euler defect.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

theorem cycleCount_mul_comm {D : Type*} [Finite D] (σ α : Perm D) :
    cycleCount (α * σ) = cycleCount (σ * α) := by
  have : (σ : D ≃ D).permCongr (α * σ) = σ * α := by
    ext z
    simp [Equiv.permCongr_apply, Perm.mul_apply]
  rw [← this, cycleCount_permCongr]

theorem eulerDefect_comm {D : Type*} [Finite D] (σ α : Perm D) :
    eulerDefect σ α = eulerDefect α σ := by
  unfold eulerDefect
  rw [numComponents_comm, cycleCount_mul_comm]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (M : PlaneMap G) {x y : V}
  (hxy : x ≠ y)

/-- The new dart `x → y` of `G + xy`. -/
def newOut : (addE G x y hxy).Dart := ⟨(x, y), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The new dart `y → x` of `G + xy`. -/
def newIn : (addE G x y hxy).Dart := ⟨(y, x), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The old darts in `G + xy`. -/
abbrev incl (z : G.Dart) : (addE G x y hxy).Dart := inclDart (fun _ _ => Iff.rfl) z

/-- **A pendant vertex.** If `y` is isolated, `G + xy` has a plane map whose rotation puts the
new dart `x → y` right after `r` and agrees with `M` elsewhere; the dart `y → x` is fixed. -/
theorem exists_planeMap_pendant (hy : ∀ w, ¬ G.Adj y w) (r : G.Dart) (hr : r.fst = x) :
    ∃ P : PlaneMap (addE G x y hxy),
      (∀ z : G.Dart, z ≠ r → P.rot (incl hxy z) = incl hxy (M.rot z)) ∧
      P.rot (incl hxy r) = newOut hxy ∧ P.rot (newOut hxy) = incl hxy (M.rot r) ∧
      P.rot (newIn hxy) = newIn hxy := by
  classical
  set ι := inclDart (G' := addE G x y hxy) (fun _ _ => Iff.rfl) with hιdef
  have hι := inclDart_injective (G' := addE G x y hxy) (fun _ _ => Iff.rfl)
  set c := newOut hxy with hcdef
  set d := newIn hxy with hddef
  have hcd : c ≠ d := fun e => hxy (congrArg (fun z : (addE G x y hxy).Dart => z.fst) e)
  have hc : c ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (x, y) := congrArg SimpleGraph.Dart.toProd hz
    have hadjz := z.adj
    rw [show z.fst = x from congrArg Prod.fst h', show z.snd = y from congrArg Prod.snd h']
      at hadjz
    exact hy x hadjz.symm
  have hd : d ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (y, x) := congrArg SimpleGraph.Dart.toProd hz
    have hadjz := z.adj
    rw [show z.fst = y from congrArg Prod.fst h', show z.snd = x from congrArg Prod.snd h']
      at hadjz
    exact hy x hadjz
  have hcover : ∀ e : (addE G x y hxy).Dart, e ∈ Set.range ι ∨ e = c ∨ e = d := by
    intro e
    rcases e.adj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨e.toProd, h⟩, rfl⟩
    · exact Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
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
  -- the rotation: `c` right after `r`; `d` fixed
  set σ1 := insertBefore σ0 (ι (M.rot r)) c with hσ1
  have e1r : σ1 (ι r) = c := insertBefore_apply_of_eq (hσ0ι r) hσ0c (hιc _)
  have e1z : ∀ z, z ≠ r → σ1 (ι z) = ι (M.rot z) := fun z hz => by
    rw [insertBefore_apply_of_ne' _ (hιc z), hσ0ι]
    rw [hσ0ι]
    exact fun e => hz (M.rot.injective (hι e))
  have e1c : σ1 c = ι (M.rot r) := insertBefore_apply_new
  have e1d : σ1 d = d := by
    rw [insertBefore_apply_of_ne' _ hcd.symm, hσ0d]
    rw [hσ0d]
    exact (hιd _).symm
  -- the reversal: swap `c` and `d`
  set α1 := insertBefore α0 c d with hα1
  have f1c : α1 c = d := insertBefore_apply_of_eq hα0c hα0d hcd
  have f1d : α1 d = c := insertBefore_apply_new
  have f1z : ∀ z, α1 (ι z) = ι z.symm := fun z => by
    rw [insertBefore_apply_of_ne' _ (hιd z), hα0ι]
    rw [hα0ι]
    exact hιc _
  -- the defect
  have hdef0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_extPerm]
    exact M.eulerDefect_eq_zero
  have hdef1 : eulerDefect σ1 α0 = 0 := by
    rw [hσ1, eulerDefect_insertBefore hσ0c hα0c (hιc _), hdef0]
  have hdef : eulerDefect σ1 α1 ≤ 0 := by
    rw [eulerDefect_comm, hα1, eulerDefect_insertBefore hα0d e1d hcd, eulerDefect_comm, hdef1]
  -- the cycle count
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
  have hcc : cycleCount σ1 ≤ Nat.card {w // ∃ t, (addE G x y hxy).Adj w t} := by
    have h1 := cycleCount_insertBefore (σ := σ0) (h := ι (M.rot r)) hσ0c (hιc _)
    have h3 := cycleCount_extPerm ι hι M.rot
    rw [cycleCount_eq_card_nonisolated M.isRotationSystem] at h3
    -- `y` becomes non-isolated
    have h4 : Nat.card {w // ∃ t, G.Adj w t} + 1 ≤
        Nat.card {w // ∃ t, (addE G x y hxy).Adj w t} := by
      let f : Option {w // ∃ t, G.Adj w t} → {w // ∃ t, (addE G x y hxy).Adj w t} :=
        fun o => o.elim ⟨y, x, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          (fun w => ⟨w.1, w.2.elim fun t ht => ⟨t, Or.inl ht⟩⟩)
      have hinj : Function.Injective f := by
        intro a b hab
        have h' := congrArg Subtype.val hab
        rcases a with _ | a <;> rcases b with _ | b
        · rfl
        · exfalso
          change y = b.1 at h'
          obtain ⟨t, ht⟩ := b.2
          rw [← h'] at ht
          exact hy t ht
        · exfalso
          change a.1 = y at h'
          obtain ⟨t, ht⟩ := a.2
          rw [h'] at ht
          exact hy t ht
        · exact congrArg some (Subtype.ext h')
      have := Nat.card_le_card_of_injective _ hinj
      rwa [Finite.card_option] at this
    rw [← hσ1] at h1
    rw [← hσ0] at h3
    omega
  have hα : ∀ e, α1 e = e.symm := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · rw [f1z]; rfl
    · rw [f1c]; rfl
    · rw [f1d]; rfl
  have hfst : ∀ e, (σ1 e).fst = e.fst := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · by_cases hzr : z = r
      · rw [hzr, e1r]
        change x = r.fst
        rw [hr]
      · rw [e1z _ hzr]
        exact M.isRotationSystem.fst_apply z
    · rw [e1c]
      change (M.rot r).fst = x
      rw [M.isRotationSystem.fst_apply, hr]
    · rw [e1d]
  obtain ⟨P, hP⟩ := exists_planeMap_of_hypermap σ1 α1 hdef id Function.bijective_id hα hfst hcc
  refine ⟨P, fun z hz => ?_, ?_, ?_, ?_⟩
  · have := hP (ι z); simp only [id] at this; rw [this, e1z _ hz]
  · have := hP (ι r); simp only [id] at this; rw [this, e1r]
  · have := hP c; simp only [id] at this; rw [this, e1c]
  · have := hP d; simp only [id] at this; rw [this, e1d]

end FabriciJendrol
