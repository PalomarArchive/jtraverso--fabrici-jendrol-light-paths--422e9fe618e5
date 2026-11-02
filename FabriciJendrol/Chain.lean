/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Fan

/-!
# Chains of stellations

`chainG G p q c ys` stellates the face `p q c` with the first vertex of `ys`, then the face
`p q y₀` with the next one, and so on: every vertex of `ys` is joined to `p` and `q` and to its
predecessor (`c` for the first one). In a plane map all of whose faces are triangles where the
dart `p → q` has third vertex `c`, this keeps the faces triangular (`exists_chain`), leaves the
dart `p → q` with third vertex the last new vertex, the dart `q → c` with third vertex the first
one, and preserves every face recorded away from the chain.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The chain of stellations. -/
def chainG (G : SimpleGraph V) (p q : V) : V → List V → SimpleGraph V
  | _, [] => G
  | c, y :: ys => chainG (stell G y p q c) p q y ys

theorem chainG_nil (G : SimpleGraph V) (p q c : V) : chainG G p q c [] = G := rfl

theorem chainG_cons (G : SimpleGraph V) (p q c y : V) (ys : List V) :
    chainG G p q c (y :: ys) = chainG (stell G y p q c) p q y ys := rfl

theorem le_stell (G : SimpleGraph V) (y p q c : V) : G ≤ stell G y p q c := fun _ _ h => Or.inl h

theorem le_chainG (p q : V) : ∀ (ys : List V) (G : SimpleGraph V) (c : V), G ≤ chainG G p q c ys
  | [], _, _ => le_rfl
  | y :: ys, G, c => (le_stell G y p q c).trans (le_chainG p q ys _ y)

/-- One stellation, with the faces it preserves. -/
theorem chain_step {G : SimpleGraph V} (P : PlaneMap G) (hT : Tri P) {p q c y : V}
    (h : Third P p q c) (hy : ∀ x, ¬ G.Adj y x) :
    ∃ P' : PlaneMap (stell G y p q c), Tri P' ∧ Third P' p q y ∧ Third P' q c y ∧
      ∀ x₁ x₂ x₃, Third P x₁ x₂ x₃ → (x₁, x₂) ≠ (p, q) → (x₁, x₂) ≠ (q, c) → (x₁, x₂) ≠ (c, p) →
        Third P' x₁ x₂ x₃ := by
  classical
  obtain ⟨d, rfl, rfl, rfl⟩ := h
  obtain ⟨P', hT', h1, h2, -, hpres⟩ := exists_stell P hT y hy d
  refine ⟨P', hT', h1, h2, fun x₁ x₂ x₃ ⟨e, he1, he2, he3⟩ n1 n2 n3 => ?_⟩
  have hc2 : (P.facePerm ^ 2) d = P.facePerm (P.facePerm d) := by rw [pow_two, Perm.mul_apply]
  have hpd : (P.facePerm (P.facePerm d)).snd = d.fst := by
    rw [← fst_facePerm P, ← Perm.mul_apply, ← pow_two, ← Perm.mul_apply, ← pow_succ, hT d]
  have h1' : e ≠ d := fun h => n1 (by rw [← he1, ← he2, h])
  have h2' : e ≠ P.facePerm d := fun h => n2 (by rw [← he1, ← he2, h, fst_facePerm])
  have h3' : e ≠ (P.facePerm ^ 2) d := fun h => n3 (by
    rw [← he1, ← he2, h, hc2, fst_facePerm, hpd])
  have := hpres e h1' h2' h3'
  rwa [he1, he2, he3] at this

/-- **A chain of stellations.** -/
theorem exists_chain (p q : V) : ∀ (ys : List V) (G : SimpleGraph V) (P : PlaneMap G) (c : V),
    Tri P → Third P p q c → ys.Nodup → (∀ y ∈ ys, ∀ x, ¬ G.Adj y x) → c ∉ ys → p ∉ ys →
    q ∉ ys →
    ∃ P' : PlaneMap (chainG G p q c ys), Tri P' ∧ Third P' p q (ys.getLastD c) ∧
      (∀ y₀ ∈ ys.head?, Third P' q c y₀) ∧
      ∀ x₁ x₂ x₃, Third P x₁ x₂ x₃ → x₁ ∉ ys → x₂ ∉ ys → (x₁, x₂) ≠ (p, q) →
        (x₁, x₂) ≠ (q, c) → (x₁, x₂) ≠ (c, p) → Third P' x₁ x₂ x₃
  | [], G, P, c, hT, h, _, _, _, _, _ =>
    ⟨P, hT, h, fun _ h => by simp at h, fun _ _ _ h _ _ _ _ _ => h⟩
  | y :: ys, G, P, c, hT, h, hnd, hiso, hc, hp, hq => by
    have hy : ∀ x, ¬ G.Adj y x := hiso y (List.mem_cons_self ..)
    obtain ⟨P1, hT1, h1, h2, hpres1⟩ := chain_step P hT h hy
    have hnd' := (List.nodup_cons.1 hnd)
    have hyp : y ≠ p := fun e => hp (e ▸ List.mem_cons_self ..)
    have hyq : y ≠ q := fun e => hq (e ▸ List.mem_cons_self ..)
    have hyc : y ≠ c := fun e => hc (e ▸ List.mem_cons_self ..)
    have hiso' : ∀ y' ∈ ys, ∀ x, ¬ (stell G y p q c).Adj y' x := by
      intro y' hy' x hadj
      have hy'y : y' ≠ y := fun e => hnd'.1 (e ▸ hy')
      have hy'p : y' ≠ p := fun e => hp (e ▸ List.mem_cons_of_mem _ hy')
      have hy'q : y' ≠ q := fun e => hq (e ▸ List.mem_cons_of_mem _ hy')
      have hy'c : y' ≠ c := fun e => hc (e ▸ List.mem_cons_of_mem _ hy')
      rcases hadj with h' | ⟨-, ⟨h', -⟩ | ⟨-, h' | h' | h'⟩⟩
      · exact hiso y' (List.mem_cons_of_mem _ hy') x h'
      · exact hy'y h'
      · exact hy'p h'
      · exact hy'q h'
      · exact hy'c h'
    obtain ⟨P', hT', h1', -, hpres'⟩ := exists_chain p q ys _ P1 y hT1 h1 hnd'.2 hiso' hnd'.1
      (fun e => hp (List.mem_cons_of_mem _ e)) (fun e => hq (List.mem_cons_of_mem _ e))
    refine ⟨P', hT', ?_, fun y₀ hy₀ => ?_, fun x₁ x₂ x₃ hx h₁ h₂ n1 n2 n3 => ?_⟩
    · rw [List.getLastD_cons]; exact h1'
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy₀
      subst hy₀
      have hpq : p ≠ q := by obtain ⟨d, hd1, hd2, -⟩ := h; rw [← hd1, ← hd2]; exact d.adj.ne
      exact hpres' q c y h2 (fun e => hq (List.mem_cons_of_mem _ e))
        (fun e => hc (List.mem_cons_of_mem _ e)) (fun e => hpq (Prod.mk.inj e).1.symm)
        (fun e => hyc (Prod.mk.inj e).2.symm) (fun e => hyq (Prod.mk.inj e).1.symm)
    · have h₁' : x₁ ≠ y := fun e => h₁ (e ▸ List.mem_cons_self ..)
      have h₂' : x₂ ≠ y := fun e => h₂ (e ▸ List.mem_cons_self ..)
      exact hpres' x₁ x₂ x₃ (hpres1 x₁ x₂ x₃ hx n1 n2 n3) (fun e => h₁ (List.mem_cons_of_mem _ e))
        (fun e => h₂ (List.mem_cons_of_mem _ e)) n1 (fun e => h₂' (Prod.mk.inj e).2)
        (fun e => h₁' (Prod.mk.inj e).1)

/-- The new vertices are joined to `p` and `q`. -/
theorem chainG_adj_mem (p q : V) : ∀ (ys : List V) (G : SimpleGraph V) (c : V), p ∉ ys → q ∉ ys →
    ∀ y ∈ ys, (chainG G p q c ys).Adj y p ∧ (chainG G p q c ys).Adj y q
  | [], _, _, _, _, y, hy => by simp at hy
  | z :: ys, G, c, hp, hq, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · have hyp : y ≠ p := fun e => hp (e ▸ List.mem_cons_self ..)
      have hyq : y ≠ q := fun e => hq (e ▸ List.mem_cons_self ..)
      exact ⟨le_chainG p q ys _ y (Or.inr ⟨hyp, Or.inl ⟨rfl, Or.inl rfl⟩⟩),
        le_chainG p q ys _ y (Or.inr ⟨hyq, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩)⟩
    · exact chainG_adj_mem p q ys _ z (fun e => hp (List.mem_cons_of_mem _ e))
        (fun e => hq (List.mem_cons_of_mem _ e)) y hy'

end FabriciJendrol
