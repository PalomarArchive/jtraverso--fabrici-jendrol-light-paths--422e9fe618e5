/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Graphs that sit on a line are paths

A connected graph whose vertices carry distinct integer positions such that adjacent vertices
have consecutive positions is a path (`nonempty_iso_pathGraph`): the positions fill an interval
(a walk changes the position one step at a time), and two consecutive positions are adjacent,
since otherwise no edge would cross between them.
-/

@[expose] public section

namespace FabriciJendrol

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} (pos : W → ℤ)
  (hstep : ∀ a b, H.Adj a b → pos a = pos b + 1 ∨ pos b = pos a + 1)

include hstep in
/-- A walk passes through every position between its ends. -/
theorem exists_pos_of_walk {a b : W} (p : H.Walk a b) (k : ℤ) (hk : pos a ≤ k ∧ k ≤ pos b ∨
    pos b ≤ k ∧ k ≤ pos a) : ∃ v ∈ p.support, pos v = k := by
  induction p with
  | nil =>
    refine ⟨_, SimpleGraph.Walk.start_mem_support _, ?_⟩
    rcases hk with h | h <;> omega
  | @cons a c b hac p ih =>
    by_cases hka : pos a = k
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hka⟩
    have hc := hstep a c hac
    obtain ⟨v, hv, hvk⟩ := ih (by rcases hk with h | h <;> rcases hc with h' | h' <;> omega)
    exact ⟨v, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv, hvk⟩

include hstep in
/-- Every edge from below a cut to above it joins the two positions next to the cut. -/
theorem exists_cross {a b : W} (p : H.Walk a b) (k : ℤ) (ha : pos a ≤ k) (hb : k < pos b) :
    ∃ v w, H.Adj v w ∧ pos v = k ∧ pos w = k + 1 := by
  induction p with
  | nil => omega
  | @cons a c b hac p ih =>
    by_cases hc : pos c ≤ k
    · exact ih hc hb
    · rcases hstep a c hac with h | h
      · omega
      · exact ⟨a, c, hac, by omega, by omega⟩

include hstep in
/-- **Graphs on a line are paths.** -/
theorem nonempty_iso_pathGraph (hc : H.Connected) (hinj : Function.Injective pos) :
    Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card W)) := by
  classical
  obtain ⟨w0⟩ := hc.nonempty
  -- the lowest and the highest position
  obtain ⟨lo, -, hlo⟩ := Finset.exists_min_image Finset.univ pos ⟨w0, Finset.mem_univ _⟩
  obtain ⟨hi, -, hhi⟩ := Finset.exists_max_image Finset.univ pos ⟨w0, Finset.mem_univ _⟩
  -- the positions fill `[pos lo, pos hi]`
  have hfill : ∀ k, pos lo ≤ k → k ≤ pos hi → ∃ v, pos v = k := by
    intro k h1 h2
    obtain ⟨p⟩ := hc.preconnected lo hi
    obtain ⟨v, -, hv⟩ := exists_pos_of_walk pos hstep p k (Or.inl ⟨h1, h2⟩)
    exact ⟨v, hv⟩
  set n := Fintype.card W with hn
  have hcard : (pos hi - pos lo).toNat + 1 = n := by
    have himg : Finset.univ.image pos = Finset.Icc (pos lo) (pos hi) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨hlo v (Finset.mem_univ _), hhi v (Finset.mem_univ _)⟩
      · rintro ⟨h1, h2⟩; exact hfill k h1 h2
    have := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Int.card_Icc] at this
    have hle : pos lo ≤ pos hi := hlo hi (Finset.mem_univ _)
    omega
  -- the index along the line
  let e : W → Fin n := fun v => ⟨(pos v - pos lo).toNat, by
    have := hhi v (Finset.mem_univ _); have := hlo v (Finset.mem_univ _); omega⟩
  have he : ∀ v, ((e v : ℕ) : ℤ) = pos v - pos lo := fun v => by
    have := hlo v (Finset.mem_univ _)
    change ((pos v - pos lo).toNat : ℤ) = _
    omega
  have heinj : Function.Injective e := by
    intro a b hab
    apply hinj
    have := congrArg (fun i : Fin n => ((i : ℕ) : ℤ)) hab
    simp only [he] at this
    omega
  have hebij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨heinj, by simp [hn]⟩
  refine ⟨⟨Equiv.ofBijective e hebij, fun {a b} => ?_⟩⟩
  simp only [Equiv.ofBijective_apply, SimpleGraph.pathGraph_adj]
  constructor
  · intro h
    have h1 := he a; have h2 := he b
    rcases h with h | h
    · by_contra hn'
      -- consecutive positions not adjacent: no edge crosses the cut
      obtain ⟨p⟩ := hc.preconnected a b
      obtain ⟨v, w, hvw, hv, hw⟩ := exists_cross pos hstep p (pos a) le_rfl (by omega)
      have hva : v = a := hinj hv
      have hwb : w = b := hinj (by omega)
      exact hn' (hva ▸ hwb ▸ hvw)
    · by_contra hn'
      obtain ⟨p⟩ := hc.preconnected b a
      obtain ⟨v, w, hvw, hv, hw⟩ := exists_cross pos hstep p (pos b) le_rfl (by omega)
      have hvb : v = b := hinj hv
      have hwa : w = a := hinj (by omega)
      exact hn' (hvb ▸ hwa ▸ hvw).symm
  · intro h
    have h1 := he a; have h2 := he b
    rcases hstep a b h with h' | h' <;> [right; left] <;> omega

end FabriciJendrol
