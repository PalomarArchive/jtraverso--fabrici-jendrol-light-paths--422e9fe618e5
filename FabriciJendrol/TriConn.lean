/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Stellate

/-!
# Triangulations are `3`-connected

A connected graph on at least four vertices without isolated vertices that has a plane map all
of whose faces are triangles is `3`-connected (`threeConnected_of_tri`).

Around a vertex `s` the neighbours, in rotation order, are cyclically adjacent
(`adj_snd_rot_inv`). Starting the rotation right after the dart `s → t`, the neighbours other
than `t` form a path avoiding `s` and `t`; so after deleting `s` and `t` all the other neighbours
of `s` stay together, and the third vertex of the face of `s → t` joins the neighbours of `s` to
those of `t`. Hence the set of vertices reachable from a given vertex, together with the deleted
vertices adjacent to it, is closed under adjacency, and it is everything.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (M : PlaneMap G)

set_option linter.unusedSectionVars false

theorem fLen_eq_three (hT : Tri M) (c : G.Dart) : fLen M c = 3 := by
  have hle : fLen M c ≤ 3 := card_cls_le_of_pow M.facePerm c (m := 3) (by norm_num) (hT c)
  have h1 : fLen M c ≠ 1 := by
    intro h1
    have hp := pow_card_cls M.facePerm c
    change (M.facePerm ^ fLen M c) c = c at hp
    rw [h1, pow_one] at hp
    have := fst_facePerm M c
    rw [hp] at this
    exact G.loopless.irrefl _ (this ▸ c.adj)
  have h2 : fLen M c ≠ 2 := by
    intro h2
    have hp := pow_card_cls M.facePerm c
    change (M.facePerm ^ fLen M c) c = c at hp
    have h3 := hT c
    rw [h2] at hp
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, Perm.mul_apply, hp, pow_one] at h3
    have := fst_facePerm M c
    rw [h3] at this
    exact G.loopless.irrefl _ (this ▸ c.adj)
  have h0 : 0 < fLen M c := card_cls_pos _ _
  omega

/-- The neighbours of `s` in rotation order from a dart `d0` leaving `s`. -/
theorem nbr_cycle (hT : Tri M) {s : V} (d0 : G.Dart) (hd0s : d0.fst = s) :
    (∀ m, G.Adj s ((M.rot ^ m) d0).snd) ∧
    (∀ m, G.Adj ((M.rot ^ m) d0).snd ((M.rot ^ (m + 1)) d0).snd) ∧
    (∀ y, G.Adj s y → ∃ i < G.degree s, ((M.rot ^ i) d0).snd = y) := by
  have hcard : (cls (SameCycle.setoid M.rot) d0).card = G.degree s := by rw [card_cls_rot, hd0s]
  refine ⟨fun m => ?_, fun m => ?_, fun y hy => ?_⟩
  · have := ((M.rot ^ m) d0).adj
    rwa [fst_rot_pow, hd0s] at this
  · have := adj_snd_rot_inv M ((M.rot ^ (m + 1)) d0) (fLen_eq_three M hT _)
    have e : M.rot⁻¹ ((M.rot ^ (m + 1)) d0) = (M.rot ^ m) d0 := by
      rw [pow_succ', Perm.mul_apply]; simp
    rw [e] at this
    exact this.symm
  · obtain ⟨n, hn⟩ := (M.isRotationSystem.sameCycle d0 ⟨(s, y), hy⟩ hd0s).exists_nat_pow_eq
    refine ⟨n % G.degree s, Nat.mod_lt _ (by rw [← hcard]; exact card_cls_pos _ _), ?_⟩
    have hpow : (M.rot ^ G.degree s) d0 = d0 := by rw [← hcard]; exact pow_card_cls M.rot d0
    have : (M.rot ^ (n % G.degree s)) d0 = (M.rot ^ n) d0 := by
      conv_rhs => rw [← Nat.mod_add_div n (G.degree s)]
      rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self hpow]
    rw [this, hn]

/-- Neighbours of `s` other than `t` are joined by a walk avoiding `s` and `t`. -/
theorem reachable_nbrs (hT : Tri M) (s t : V) {x z : V} (hx : G.Adj s x) (hz : G.Adj s z)
    (hxt : x ≠ t) (hzt : z ≠ t) :
    (G.induce {v | v ≠ s ∧ v ≠ t}).Reachable ⟨x, hx.ne.symm, hxt⟩ ⟨z, hz.ne.symm, hzt⟩ := by
  -- a starting dart and a bound `B` below which the neighbours avoid `t`
  obtain ⟨d0, B, hd0s, hlast, hcov⟩ : ∃ (d0 : G.Dart) (B : ℕ), d0.fst = s ∧
      (∀ i, i < B → ((M.rot ^ i) d0).snd ≠ t) ∧
      (∀ y, G.Adj s y → y ≠ t → ∃ i < B, ((M.rot ^ i) d0).snd = y) := by
    by_cases hst : G.Adj s t
    · set e : G.Dart := ⟨(s, t), hst⟩ with he
      have hcard : (cls (SameCycle.setoid M.rot) e).card = G.degree s := card_cls_rot M e
      have hpow : (M.rot ^ G.degree s) e = e := by rw [← hcard]; exact pow_card_cls M.rot e
      refine ⟨M.rot e, G.degree s - 1, M.isRotationSystem.fst_apply _, fun i hi h => ?_, fun y hy hyt => ?_⟩
      · have h1 : (M.rot ^ (i + 1)) e = (M.rot ^ 0) e := by
          apply (SimpleGraph.Dart.ext_iff _ _).2
          refine Prod.ext ?_ ?_
          · rw [fst_rot_pow, fst_rot_pow]
          · rw [pow_succ, Perm.mul_apply, h]; rfl
        exact pow_ne_pow M.rot e (Nat.succ_pos i) (by rw [hcard]; omega) h1.symm
      · obtain ⟨i, hi, hiy⟩ := (nbr_cycle M hT (s := s) (M.rot e) (M.isRotationSystem.fst_apply e)).2.2 y hy
        refine ⟨i, ?_, hiy⟩
        by_contra hge
        have hi' : i = G.degree s - 1 := by omega
        apply hyt
        rw [← hiy, hi', ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega), hpow]
    · exact ⟨⟨(s, x), hx⟩, G.degree s, rfl, fun i _ h => hst (by
        have := ((M.rot ^ i) (⟨(s, x), hx⟩ : G.Dart)).adj
        rw [fst_rot_pow, h] at this
        exact this), fun y hy _ => (nbr_cycle M hT ⟨(s, x), hx⟩ rfl).2.2 y hy⟩
  obtain ⟨hadjs, hadj, -⟩ := nbr_cycle M hT d0 hd0s
  set nb : ℕ → V := fun m => ((M.rot ^ m) d0).snd with hnb
  have hmem : ∀ i, i < B → nb i ≠ s ∧ nb i ≠ t := fun i hi => ⟨(hadjs i).ne.symm, hlast i hi⟩
  have hreach : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < B),
      (G.induce {v | v ≠ s ∧ v ≠ t}).Reachable ⟨nb i, hmem i (by omega)⟩ ⟨nb j, hmem j (by omega)⟩ := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hadj j))
  obtain ⟨i, hi, rfl⟩ := hcov x hx hxt
  obtain ⟨j, hj, rfl⟩ := hcov z hz hzt
  rcases le_total i j with h | h
  · exact hreach i j h hj
  · exact (hreach j i h hi).symm

/-- **Triangulations are `3`-connected.** -/
theorem threeConnected_of_tri (hT : Tri M) (hconn : G.Connected) (h4 : 4 ≤ Fintype.card V) :
    ThreeConnected G := by
  refine ⟨h4, fun S hS => ?_⟩
  -- the other deleted vertex
  have hother : ∀ b ∈ S, ∃ o, ∀ x, x ∈ S ↔ x = b ∨ x = o := by
    intro b hb
    rcases Nat.lt_or_ge S.card 2 with h | h
    · refine ⟨b, fun x => ⟨fun hx => Or.inl ?_, fun hx => by rcases hx with rfl | rfl <;> exact hb⟩⟩
      exact (Finset.card_le_one.1 (show S.card ≤ 1 by omega)) x hx b hb
    · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact ⟨d, fun x => by simp⟩
      · rw [Finset.mem_singleton] at hb'
        subst hb'
        exact ⟨c, fun x => by simp [or_comm]⟩
  -- a vertex outside `S`
  obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset V) ⊆ S := fun x _ => hall x
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  set T : Set V := {v | v ∉ S} with hTdef
  let A : V → Prop := fun z => ∃ hz : z ∉ S, (G.induce T).Reachable ⟨p, hp⟩ ⟨z, hz⟩
  let B : V → Prop := fun z => A z ∨ (z ∈ S ∧ ∃ a, A a ∧ G.Adj z a)
  -- neighbours of a deleted vertex next to `A` are in `A`
  have key : ∀ b ∈ S, ∀ a, A a → G.Adj b a → ∀ z, z ∉ S → G.Adj b z → A z := by
    intro b hb a ⟨ha, hpa⟩ hba z hz hbz
    obtain ⟨o, ho⟩ := hother b hb
    have hao : a ≠ o := fun e => ha ((ho a).2 (Or.inr e))
    have hzo : z ≠ o := fun e => hz ((ho z).2 (Or.inr e))
    have hsub : {v | v ≠ b ∧ v ≠ o} ⊆ T := fun v ⟨h1, h2⟩ hv => by
      rcases (ho v).1 hv with h | h
      · exact h1 h
      · exact h2 h
    have := (reachable_nbrs M hT b o hba hbz hao hzo).map (SimpleGraph.induceHomOfLE G hsub).toHom
    exact ⟨hz, hpa.trans this⟩
  have hclosed : ∀ x, B x → ∀ z, G.Adj x z → B z := by
    intro x hx z hxz
    by_cases hz : z ∈ S
    · rcases hx with hA | ⟨hxS, a, hA, hxa⟩
      · exact Or.inr ⟨hz, x, hA, hxz.symm⟩
      · -- two adjacent deleted vertices: use the third vertex of the face of `x → z`
        set d : G.Dart := ⟨(x, z), hxz⟩ with hd
        have hT3 := hT d
        set n := (M.facePerm d).snd with hn
        have hzn : G.Adj z n := by
          have := (M.facePerm d).adj
          rwa [fst_facePerm] at this
        have hnx : G.Adj n x := by
          have h2 : ((M.facePerm ^ 2) d).fst = n := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, fst_facePerm_pow_succ, pow_one]
          have h3 : ((M.facePerm ^ 2) d).snd = x := by
            rw [← fst_facePerm M, ← Perm.mul_apply, ← pow_succ', hT3]
          have := ((M.facePerm ^ 2) d).adj
          rwa [h2, h3] at this
        obtain ⟨o, ho⟩ := hother x hxS
        have hzo : z = o := by
          rcases (ho z).1 hz with h | h
          · exact absurd h hxz.ne.symm
          · exact h
        have hnS : n ∉ S := by
          intro hnS
          rcases (ho n).1 hnS with h | h
          · exact hnx.ne h
          · exact hzn.ne (by rw [h, hzo])
        exact Or.inr ⟨hz, n, key x hxS a hA hxa n hnS hnx.symm, hzn⟩
    · rcases hx with ⟨hxS, hpx⟩ | ⟨hxS, a, hA, hxa⟩
      · exact Or.inl ⟨hz, hpx.trans (SimpleGraph.Adj.reachable (show (G.induce T).Adj ⟨x, hxS⟩ ⟨z, hz⟩ from hxz))⟩
      · exact Or.inl (key x hxS a hA hxa z hz hxz)
  -- `B` is everything
  have hwalk : ∀ x y (w : G.Walk x y), B x → B y := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons a b c hab w ih => exact fun h => ih (hclosed a h b hab)
  have hB : ∀ z, B z := fun z => by
    obtain ⟨w⟩ := hconn.preconnected p z
    exact hwalk p z w (Or.inl ⟨hp, SimpleGraph.Reachable.refl _⟩)
  have hreach : ∀ z : T, (G.induce T).Reachable ⟨p, hp⟩ z := fun z => by
    obtain ⟨z, hz'⟩ := z
    rcases hB z with ⟨hz, h⟩ | ⟨hz, -⟩
    · exact h
    · exact absurd hz hz'
  have : Nonempty T := ⟨⟨p, hp⟩⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

end FabriciJendrol
