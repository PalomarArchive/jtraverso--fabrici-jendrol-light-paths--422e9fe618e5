/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FabriciJendrol.Chain
public import FabriciJendrol.PathLemma

/-!
# The gadget: two chains of stellations in every face

Let `M` be a plane map of `T` all of whose faces are triangles, with faces indexed by `Fc`
through representative darts `rep q = u → v` (third vertex `w`). On the vertex type
`W ⊕ (Fc × Fin (2 (r + 1)))`, the face `q` receives two chains of `r + 1` new vertices: the
first chain (positions `0, …, r`) stellates the face of `u → v` again and again, so its
vertices are joined to `u` and `v`; the second one (positions `r + 1, …, 2 r + 1`) starts in the
face `v w t₀` and its vertices are joined to `v` and `w`.

* The result has a plane map all of whose faces are triangles (`exists_planeMap_gadget`).
* Every vertex of `T` gains at least `r + 1` neighbours (`le_degree_gadget`).
* Every edge at a new vertex goes to a corner of its face or to the new vertex at the previous
  or next position of the same face (`gadget_adj`).

The construction was checked on concrete triangulations with Jacobian and a Certo sweep before
it was formalized.
-/

@[expose] public section

namespace FabriciJendrol

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

/-! ### Chains: upper bound and isolated vertices -/

section ChainFacts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every new vertex of the chain is related, by `R`, to `p`, `q` and its predecessor. -/
def ChainOK (R : V → V → Prop) (p q : V) : V → List V → Prop
  | _, [] => True
  | c, y :: ys => R y p ∧ R y q ∧ R y c ∧ ChainOK R p q y ys

theorem chainG_le {S R : V → V → Prop} (hS : ∀ y x, R y x → S y x ∧ S x y) (p q : V) :
    ∀ (ys : List V) (G : SimpleGraph V) (c : V), (∀ a b, G.Adj a b → S a b) →
      ChainOK R p q c ys → ∀ a b, (chainG G p q c ys).Adj a b → S a b
  | [], G, c, hG, _ => hG
  | y :: ys, G, c, hG, ⟨h1, h2, h3, hok⟩ => by
    refine chainG_le hS p q ys _ y (fun a b hab => ?_) hok
    rcases hab with h | ⟨-, ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩⟩
    · exact hG a b h
    · exact (hS _ _ h1).1
    · exact (hS _ _ h2).1
    · exact (hS _ _ h3).1
    · exact (hS _ _ h1).2
    · exact (hS _ _ h2).2
    · exact (hS _ _ h3).2

theorem chainOK_range' (R : V → V → Prop) (f : ℕ → V) (p q : V) : ∀ (n s : ℕ) (c : V),
    (∀ k, s ≤ k → k < s + n → R (f k) p ∧ R (f k) q ∧ R (f k) (if k = s then c else f (k - 1))) →
    ChainOK R p q c ((List.range' s n).map f)
  | 0, _, _, _ => trivial
  | n + 1, s, c, h => by
    rw [List.range'_succ, List.map_cons]
    obtain ⟨h1, h2, h3⟩ := h s le_rfl (by omega)
    rw [if_pos rfl] at h3
    refine ⟨h1, h2, h3, chainOK_range' R f p q n (s + 1) (f s) fun k hk1 hk2 => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h k (by omega) (by omega)
    rw [if_neg (by omega)] at g3
    refine ⟨g1, g2, ?_⟩
    by_cases hks : k = s + 1
    · rw [if_pos hks, hks]; simpa [hks] using g3
    · rw [if_neg hks]; exact g3

theorem chainG_iso (p q : V) : ∀ (ys : List V) (G : SimpleGraph V) (c z : V),
    (∀ x, ¬ G.Adj z x) → z ∉ ys → z ≠ p → z ≠ q → z ≠ c → ∀ x, ¬ (chainG G p q c ys).Adj z x
  | [], _, _, _, hz, _, _, _, _ => hz
  | y :: ys, G, c, z, hz, hzy, hzp, hzq, hzc => by
    have hzy' : z ≠ y := fun e => hzy (e ▸ List.mem_cons_self ..)
    refine chainG_iso p q ys _ y z (fun x hx => ?_) (fun e => hzy (List.mem_cons_of_mem _ e))
      hzp hzq hzy'
    rcases hx with h | ⟨-, ⟨h, -⟩ | ⟨-, h | h | h⟩⟩
    · exact hz x h
    · exact hzy' h
    · exact hzp h
    · exact hzq h
    · exact hzc h

end ChainFacts

/-! ### The construction -/

section Construction

variable {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]
  (M : PlaneMap T) {Fc : Type*} [Fintype Fc] [DecidableEq Fc] (rep : Fc → T.Dart) (r : ℕ)

/-- The vertex type: the old vertices and `2 (r + 1)` new vertices per face. -/
abbrev GV (W Fc : Type*) (r : ℕ) := W ⊕ (Fc × Fin (2 * (r + 1)))

variable {r}

/-- The corners of the face `q`. -/
def cu (q : Fc) : GV W Fc r := Sum.inl (rep q).fst
def cv (q : Fc) : GV W Fc r := Sum.inl (rep q).snd
def cw (q : Fc) : GV W Fc r := Sum.inl (M.facePerm (rep q)).snd

/-- The new vertex at position `k` of the face `q`. -/
def gv (q : Fc) (k : ℕ) : GV W Fc r := Sum.inr (q, ⟨k % (2 * (r + 1)), Nat.mod_lt _ (by omega)⟩)

theorem gv_inj (q : Fc) {k l : ℕ} (hk : k < 2 * (r + 1)) (hl : l < 2 * (r + 1))
    (h : (gv q k : GV W Fc r) = gv q l) : k = l := by
  have := congrArg (fun z : GV W Fc r => match z with | Sum.inr (_, j) => j.val | Sum.inl _ => 0) h
  simp only [gv] at this
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this

/-- The two chains of the face `q`. -/
def chA (q : Fc) : List (GV W Fc r) := (List.range' 0 (r + 1)).map (gv q)
def chB (q : Fc) : List (GV W Fc r) := (List.range' (r + 1) (r + 1)).map (gv q)

/-- The gadget of the face `q`. -/
def gad (G : SimpleGraph (GV W Fc r)) (q : Fc) : SimpleGraph (GV W Fc r) :=
  chainG (chainG G (cu rep q) (cv rep q) (cw M rep q) (chA q)) (cv rep q) (cw M rep q) (gv q 0)
    (chB q)

theorem le_gad (G : SimpleGraph (GV W Fc r)) (q : Fc) : G ≤ gad M rep G q :=
  (le_chainG _ _ _ _ _).trans (le_chainG _ _ _ _ _)

theorem le_foldl_gad : ∀ (L : List Fc) (G : SimpleGraph (GV W Fc r)), G ≤ L.foldl (gad M rep) G
  | [], _ => le_rfl
  | q :: L, G => (le_gad M rep G q).trans (le_foldl_gad L _)

theorem gv_eq (q : Fc) {k : ℕ} (hk : k < 2 * (r + 1)) :
    (gv q k : GV W Fc r) = Sum.inr (q, ⟨k, hk⟩) := by
  simp only [gv, Nat.mod_eq_of_lt hk]

theorem mem_chA {q : Fc} {y : GV W Fc r} : y ∈ chA q ↔ ∃ k, k < r + 1 ∧ gv q k = y := by
  simp [chA, List.mem_map, List.mem_range']

theorem mem_chB {q : Fc} {y : GV W Fc r} :
    y ∈ chB q ↔ ∃ k, r + 1 ≤ k ∧ k < 2 * (r + 1) ∧ gv q k = y := by
  simp only [chB, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨k, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨r + 1 + 1 * i, by omega, by omega, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩; exact ⟨k, ⟨k - (r + 1), by omega, by omega⟩, rfl⟩

theorem inl_not_mem_chA {q : Fc} (x : W) : (Sum.inl x : GV W Fc r) ∉ chA q := by
  rw [mem_chA]; rintro ⟨k, -, h⟩; simp [gv] at h

theorem inl_not_mem_chB {q : Fc} (x : W) : (Sum.inl x : GV W Fc r) ∉ chB q := by
  rw [mem_chB]; rintro ⟨k, -, -, h⟩; simp [gv] at h

theorem chA_nodup (q : Fc) : (chA q : List (GV W Fc r)).Nodup :=
  (List.nodup_range' ..).map_on fun a ha b hb h => gv_inj q
    (by rw [List.mem_range'] at ha; omega) (by rw [List.mem_range'] at hb; omega) h

theorem chB_nodup (q : Fc) : (chB q : List (GV W Fc r)).Nodup :=
  (List.nodup_range' ..).map_on fun a ha b hb h => gv_inj q
    (by rw [List.mem_range'] at ha; omega) (by rw [List.mem_range'] at hb; omega) h

theorem chA_head (q : Fc) : (chA q : List (GV W Fc r)).head? = some (gv q 0) := by
  simp [chA, List.range'_succ]

theorem gv0_not_mem_chB (q : Fc) : (gv q 0 : GV W Fc r) ∉ chB q := by
  rw [mem_chB]
  rintro ⟨k, h1, h2, h⟩
  have := gv_inj q (by omega) (by omega) h
  omega

theorem chB_not_mem_chA {q : Fc} {y : GV W Fc r} (hy : y ∈ chB q) : y ∉ chA q := by
  rw [mem_chB] at hy
  obtain ⟨k, h1, h2, rfl⟩ := hy
  rw [mem_chA]
  rintro ⟨l, hl, h⟩
  have := gv_inj q (by omega) (by omega) h
  omega

theorem gv_ne_other {q q' : Fc} (hq : q ≠ q') (k l : ℕ) : (gv q k : GV W Fc r) ≠ gv q' l := by
  intro h
  simp only [gv, Sum.inr.injEq, Prod.mk.injEq] at h
  exact hq h.1

variable (hT : Tri M) (hface : ∀ q q', SameCycle M.facePerm (rep q) (rep q') → q = q')
include hT hface

/-- Distinct faces have no common dart. -/
theorem corners_ne {q q' : Fc} (hq : q ≠ q') :
    (cu rep q', cv rep q') ≠ ((cu rep q, cv rep q) : GV W Fc r × GV W Fc r) ∧
    (cu rep q', cv rep q') ≠ ((cv rep q, cw M rep q) : GV W Fc r × GV W Fc r) ∧
    (cu rep q', cv rep q') ≠ ((cw M rep q, cu rep q) : GV W Fc r × GV W Fc r) := by
  classical
  have key : ∀ n : ℕ, (rep q').toProd ≠ ((M.facePerm ^ n) (rep q)).toProd := by
    intro n h
    have hd : rep q' = (M.facePerm ^ n) (rep q) := (SimpleGraph.Dart.ext_iff _ _).2 h
    exact hq.symm (hface q' q ⟨-(n : ℤ), by rw [hd, zpow_neg, zpow_natCast]; simp⟩)
  have hφ2 : (M.facePerm ^ 2) (rep q) = M.facePerm (M.facePerm (rep q)) := by
    rw [pow_two, Perm.mul_apply]
  have hsnd2 : (M.facePerm (M.facePerm (rep q))).snd = (rep q).fst := by
    rw [← fst_facePerm M, ← Perm.mul_apply, ← pow_two, ← Perm.mul_apply, ← pow_succ, hT]
  refine ⟨fun h => key 0 ?_, fun h => key 1 ?_, fun h => key 2 ?_⟩
  · simp only [cu, cv, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · simp only [cu, cv, cw, Prod.mk.injEq, Sum.inl.injEq] at h
    rw [pow_one]
    exact Prod.ext (h.1.trans (fst_facePerm M _).symm) h.2
  · simp only [cu, cv, cw, Prod.mk.injEq, Sum.inl.injEq] at h
    rw [hφ2]
    exact Prod.ext (h.1.trans (fst_facePerm M _).symm) (h.2.trans hsnd2.symm)

set_option maxHeartbeats 1000000 in
/-- The faces processed one after the other keep a plane map with triangular faces. -/
theorem exists_planeMap_foldl : ∀ (L : List Fc) (G : SimpleGraph (GV W Fc r)) (P : PlaneMap G),
    L.Nodup → Tri P → (∀ q ∈ L, Third P (cu rep q) (cv rep q) (cw M rep q)) →
    (∀ q ∈ L, ∀ k < 2 * (r + 1), ∀ x, ¬ G.Adj (gv q k) x) →
    ∃ P' : PlaneMap (L.foldl (gad M rep) G), Tri P'
  | [], G, P, _, hTP, _, _ => ⟨P, hTP⟩
  | q :: L, G, P, hnd, hTP, hth, hiso => by
    classical
    have hnd' := List.nodup_cons.1 hnd
    -- the first chain
    obtain ⟨P1, hT1, -, hhead, hpres1⟩ := exists_chain (cu rep q) (cv rep q) (chA q) G P
      (cw M rep q) hTP (hth q (List.mem_cons_self ..)) (chA_nodup q)
      (fun y hy => by
        obtain ⟨k, hk, rfl⟩ := mem_chA.1 hy
        exact hiso q (List.mem_cons_self ..) k (by omega))
      (inl_not_mem_chA _) (inl_not_mem_chA _) (inl_not_mem_chA _)
    have hvw := hhead (gv q 0) (by rw [chA_head]; rfl)
    -- the second chain
    obtain ⟨P2, hT2, -, -, hpres2⟩ := exists_chain (cv rep q) (cw M rep q) (chB q) _ P1 (gv q 0)
      hT1 hvw (chB_nodup q)
      (fun y hy => by
        obtain ⟨k, hk1, hk2, rfl⟩ := mem_chB.1 hy
        refine chainG_iso _ _ _ _ _ _ (hiso q (List.mem_cons_self ..) k hk2)
          (chB_not_mem_chA hy) ?_ ?_ ?_ <;> simp [gv, cu, cv, cw])
      (gv0_not_mem_chB q) (inl_not_mem_chB _) (inl_not_mem_chB _)
    -- the other faces
    refine exists_planeMap_foldl L _ P2 hnd'.2 hT2 (fun q' hq' => ?_) (fun q' hq' k hk x => ?_)
    · have hne : q ≠ q' := fun e => hnd'.1 (e ▸ hq')
      obtain ⟨n1, n2, n3⟩ := corners_ne M rep hT hface hne
      refine hpres2 _ _ _ (hpres1 _ _ _ (hth q' (List.mem_cons_of_mem _ hq'))
        (inl_not_mem_chA _) (inl_not_mem_chA _) n1 n2 n3) (inl_not_mem_chB _)
        (inl_not_mem_chB _) n2 ?_ ?_
      · simp [cu, cv, cw, gv]
      · simp [cu, cv, gv]
    · have hne : q ≠ q' := fun e => hnd'.1 (e ▸ hq')
      have hz : ∀ x, ¬ G.Adj (gv q' k) x := hiso q' (List.mem_cons_of_mem _ hq') k hk
      refine chainG_iso _ _ _ _ _ _ (chainG_iso _ _ _ _ _ _ hz ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ x
      · rw [mem_chA]; rintro ⟨l, -, h⟩; exact gv_ne_other hne l k h
      · simp [gv, cu]
      · simp [gv, cv]
      · simp [gv, cw]
      · rw [mem_chB]; rintro ⟨l, -, -, h⟩; exact gv_ne_other hne l k h
      · simp [gv, cv]
      · simp [gv, cw]
      · exact (gv_ne_other hne 0 k).symm

/-- The embedding of the old vertices. -/
def inlE : W ↪ GV W Fc r := ⟨Sum.inl, Sum.inl_injective⟩

/-- The final graph. -/
noncomputable def gadgetGraph : SimpleGraph (GV W Fc r) :=
  (Finset.univ : Finset Fc).toList.foldl (gad M rep) (T.map (inlE (Fc := Fc) (r := r)))

/-- **The gadget is a plane triangulation.** -/
theorem exists_planeMap_gadget : ∃ P : PlaneMap (gadgetGraph M rep (r := r)), Tri P := by
  classical
  obtain ⟨Q, hQ⟩ := exists_planeMap_map (inlE (Fc := Fc) (r := r)) M
  refine exists_planeMap_foldl M rep hT hface _ _ Q (Finset.nodup_toList _) ?_ ?_ ?_
  · intro e
    obtain ⟨d, rfl⟩ := (mapDart_bijective (inlE (Fc := Fc) (r := r))).2 e
    rw [facePerm_pow_map _ hQ, hT]
  · intro q _
    refine ⟨mapDart _ (rep q), rfl, rfl, ?_⟩
    have := facePerm_pow_map (inlE (Fc := Fc) (r := r)) hQ (rep q) 1
    rw [pow_one, pow_one] at this
    rw [this]; rfl
  · intro q _ k _ x h
    obtain ⟨a, b, -, ha, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    simp [inlE, gv] at ha

omit hT hface in
/-- What a new vertex may be adjacent to. -/
def GR : GV W Fc r → GV W Fc r → Prop
  | Sum.inl _, _ => False
  | Sum.inr (q, j), x =>
      (j.val ≤ r ∧ (x = cu rep q ∨ x = cv rep q ∨ (j.val = 0 ∧ x = cw M rep q) ∨
        (0 < j.val ∧ x = gv q (j.val - 1)))) ∨
      (r < j.val ∧ (x = cv rep q ∨ x = cw M rep q ∨ (j.val = r + 1 ∧ x = gv q 0) ∨
        (r + 1 < j.val ∧ x = gv q (j.val - 1))))

omit hT hface in
theorem chainOK_A (q : Fc) : ChainOK (GR M rep (r := r)) (cu rep q) (cv rep q) (cw M rep q) (chA q) := by
  refine chainOK_range' _ _ _ _ _ _ _ fun k hk1 hk2 => ?_
  rw [gv_eq q (show k < 2 * (r + 1) by first | (dsimp only; omega) | omega)]
  refine ⟨Or.inl ⟨by first | (dsimp only; omega) | omega, Or.inl rfl⟩, Or.inl ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inl rfl)⟩, ?_⟩
  split_ifs with h0
  · exact Or.inl ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))⟩
  · exact Or.inl ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inr (Or.inr ⟨by first | (dsimp only; omega) | omega, rfl⟩))⟩

omit hT hface in
theorem chainOK_B (q : Fc) : ChainOK (GR M rep (r := r)) (cv rep q) (cw M rep q) (gv q 0) (chB q) := by
  refine chainOK_range' _ _ _ _ _ _ _ fun k hk1 hk2 => ?_
  rw [gv_eq q (show k < 2 * (r + 1) by first | (dsimp only; omega) | omega)]
  refine ⟨Or.inr ⟨by first | (dsimp only; omega) | omega, Or.inl rfl⟩, Or.inr ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inl rfl)⟩, ?_⟩
  split_ifs with h0
  · exact Or.inr ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))⟩
  · exact Or.inr ⟨by first | (dsimp only; omega) | omega, Or.inr (Or.inr (Or.inr ⟨by first | (dsimp only; omega) | omega, rfl⟩))⟩

omit hT hface in
/-- **Edges of the gadget.** Every edge is an old edge or joins a new vertex to what it may be
adjacent to. -/
theorem gadget_adj (a b : GV W Fc r) (h : (gadgetGraph M rep (r := r)).Adj a b) :
    (T.map (inlE (Fc := Fc) (r := r))).Adj a b ∨ GR M rep a b ∨ GR M rep b a := by
  have hS : ∀ y x, GR M rep y x →
      ((T.map (inlE (Fc := Fc) (r := r))).Adj y x ∨ GR M rep y x ∨ GR M rep x y) ∧
      ((T.map (inlE (Fc := Fc) (r := r))).Adj x y ∨ GR M rep x y ∨ GR M rep y x) :=
    fun y x h => ⟨Or.inr (Or.inl h), Or.inr (Or.inr h)⟩
  have key : ∀ (L : List Fc) (G : SimpleGraph (GV W Fc r)),
      (∀ a b, G.Adj a b → (T.map (inlE (Fc := Fc) (r := r))).Adj a b ∨ GR M rep a b ∨
        GR M rep b a) →
      ∀ a b, (L.foldl (gad M rep) G).Adj a b →
        (T.map (inlE (Fc := Fc) (r := r))).Adj a b ∨ GR M rep a b ∨ GR M rep b a := by
    intro L
    induction L with
    | nil => intro G hG; exact hG
    | cons q L ih =>
      intro G hG
      exact ih _ (chainG_le hS _ _ _ _ _ (chainG_le hS _ _ _ _ _ hG (chainOK_A M rep q))
        (chainOK_B M rep q))
  exact key _ _ (fun a b h => Or.inl h) a b h

omit hT hface in
/-- The chains are in the final graph. -/
theorem gadget_chain_adj (q : Fc) :
    (∀ y ∈ chA q, (gadgetGraph M rep (r := r)).Adj y (cu rep q) ∧
      (gadgetGraph M rep (r := r)).Adj y (cv rep q)) ∧
    (∀ y ∈ chB q, (gadgetGraph M rep (r := r)).Adj y (cv rep q) ∧
      (gadgetGraph M rep (r := r)).Adj y (cw M rep q)) := by
  have key : ∀ (L : List Fc) (G : SimpleGraph (GV W Fc r)), q ∈ L →
      (∀ y ∈ chA q, (L.foldl (gad M rep) G).Adj y (cu rep q) ∧
        (L.foldl (gad M rep) G).Adj y (cv rep q)) ∧
      (∀ y ∈ chB q, (L.foldl (gad M rep) G).Adj y (cv rep q) ∧
        (L.foldl (gad M rep) G).Adj y (cw M rep q)) := by
    intro L
    induction L with
    | nil => intro G h; simp at h
    | cons q' L ih =>
      intro G h
      by_cases hq : q' = q
      · subst hq
        have hle := le_foldl_gad M rep L (gad M rep G q')
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · obtain ⟨h1, h2⟩ := chainG_adj_mem _ _ (chA q') G (cw M rep q') (inl_not_mem_chA _)
            (inl_not_mem_chA _) y hy
          exact ⟨hle (le_chainG _ _ _ _ _ h1), hle (le_chainG _ _ _ _ _ h2)⟩
        · obtain ⟨h1, h2⟩ := chainG_adj_mem _ _ (chB q') _ (gv q' 0) (inl_not_mem_chB _)
            (inl_not_mem_chB _) y hy
          exact ⟨hle h1, hle h2⟩
      · exact ih _ (List.mem_of_ne_of_mem (Ne.symm hq) h)
  exact key _ _ (Finset.mem_toList.2 (Finset.mem_univ q))

/-- Every old vertex is a corner of some face. -/
theorem corner_of (hcover : ∀ d : T.Dart, ∃ q, SameCycle M.facePerm (rep q) d) (d : T.Dart) :
    ∃ q, (Sum.inl d.fst : GV W Fc r) = cu rep q ∨ (Sum.inl d.fst : GV W Fc r) = cv rep q ∨
      (Sum.inl d.fst : GV W Fc r) = cw M rep q := by
  classical
  obtain ⟨q, hq⟩ := hcover d
  obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
  refine ⟨q, ?_⟩
  have hmod : (M.facePerm ^ (n % 3)) (rep q) = d := by
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self (hT _)]
  have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 3
  · left; rw [← hmod, pow_zero]; rfl
  · right; left; rw [← hmod, pow_one, fst_facePerm]; rfl
  · right; right; rw [← hmod, pow_two, Perm.mul_apply, fst_facePerm]; rfl

/-- **Old vertices are heavy.** -/
theorem le_degree_gadget [DecidableRel (gadgetGraph M rep (r := r)).Adj]
    (hcover : ∀ d : T.Dart, ∃ q, SameCycle M.facePerm (rep q) d) (x : W) (hx : ∃ y, T.Adj x y) :
    r + 1 ≤ (gadgetGraph M rep (r := r)).degree (Sum.inl x) := by
  classical
  obtain ⟨y, hxy⟩ := hx
  obtain ⟨q, hq⟩ := corner_of M rep hT hface hcover (⟨(x, y), hxy⟩ : T.Dart)
  obtain ⟨hA, hB⟩ := gadget_chain_adj M rep (r := r) q
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ∀ (l : List (GV W Fc r)), l.Nodup → l.length = r + 1 →
      (∀ z ∈ l, (gadgetGraph M rep (r := r)).Adj z (Sum.inl x)) →
      r + 1 ≤ ((gadgetGraph M rep (r := r)).neighborFinset (Sum.inl x)).card := by
    intro l hnd hlen hl
    calc r + 1 = l.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hlen]
      _ ≤ _ := Finset.card_le_card fun z hz => by
        rw [SimpleGraph.mem_neighborFinset]
        exact (hl z (List.mem_toFinset.1 hz)).symm
  rcases hq with h | h | h
  · exact hsub (chA q) (chA_nodup q) (by simp [chA]) fun z hz => by
      have := (hA z hz).1; rwa [← h] at this
  · exact hsub (chA q) (chA_nodup q) (by simp [chA]) fun z hz => by
      have := (hA z hz).2; rwa [← h] at this
  · exact hsub (chB q) (chB_nodup q) (by simp [chB]) fun z hz => by
      have := (hB z hz).2; rwa [← h] at this

omit hT hface in
/-- The position of a new vertex along the line of its face. -/
def gpos (j : Fin (2 * (r + 1))) : ℤ := if j.val ≤ r then j.val + 1 else (r + 1 : ℤ) - j.val

omit hT hface in
theorem gv_eq_inr {q q' : Fc} {k : ℕ} {j : Fin (2 * (r + 1))} (hk : k < 2 * (r + 1))
    (h : (gv q k : GV W Fc r) = Sum.inr (q', j)) : q = q' ∧ j.val = k := by
  rw [gv_eq q hk] at h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
  exact ⟨h.1, by rw [← h.2]⟩

omit hT hface in
theorem gr_inr {q q' : Fc} {j j' : Fin (2 * (r + 1))}
    (h : GR M rep (Sum.inr (q, j)) (Sum.inr (q', j'))) :
    q = q' ∧ (gpos j = gpos j' + 1 ∨ gpos j' = gpos j + 1) := by
  simp only [GR] at h
  rcases h with ⟨hj, h | h | ⟨-, h⟩ | ⟨hj0, h⟩⟩ | ⟨hj, h | h | ⟨hj1, h⟩ | ⟨hj1, h⟩⟩
  · simp [cu] at h
  · simp [cv] at h
  · simp [cw] at h
  · obtain ⟨hq, hv⟩ := gv_eq_inr (by omega) h.symm
    refine ⟨hq, Or.inl ?_⟩
    simp only [gpos, if_pos hj, if_pos (show j'.val ≤ r by omega)]
    omega
  · simp [cv] at h
  · simp [cw] at h
  · obtain ⟨hq, hv⟩ := gv_eq_inr (by omega) h.symm
    refine ⟨hq, Or.inr ?_⟩
    simp only [gpos, if_neg (show ¬ j.val ≤ r by omega), if_pos (show j'.val ≤ r by omega)]
    omega
  · obtain ⟨hq, hv⟩ := gv_eq_inr (by omega) h.symm
    refine ⟨hq, Or.inr ?_⟩
    simp only [gpos, if_neg (show ¬ j.val ≤ r by omega), if_neg (show ¬ j'.val ≤ r by omega)]
    omega

omit hT hface in
/-- **Edges between new vertices** join consecutive positions of the same face. -/
theorem light_step {q q' : Fc} {j j' : Fin (2 * (r + 1))}
    (h : (gadgetGraph M rep (r := r)).Adj (Sum.inr (q, j)) (Sum.inr (q', j'))) :
    q = q' ∧ (gpos j = gpos j' + 1 ∨ gpos j' = gpos j + 1) := by
  rcases gadget_adj M rep _ _ h with h | h | h
  · obtain ⟨a, b, -, ha, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    simp [inlE] at ha
  · exact gr_inr M rep h
  · obtain ⟨hq, h'⟩ := gr_inr M rep h
    exact ⟨hq.symm, h'.symm⟩

omit hT hface in
theorem gpos_inj : Function.Injective (gpos (r := r)) := by
  intro j j' h
  simp only [gpos] at h
  apply Fin.ext
  split_ifs at h <;> omega

omit hT hface in
/-- **The gadget graph is connected.** -/
theorem gadget_connected (hTc : T.Connected) : (gadgetGraph M rep (r := r)).Connected := by
  classical
  obtain ⟨x0⟩ := hTc.nonempty
  have hle := le_foldl_gad M rep ((Finset.univ : Finset Fc).toList)
    (T.map (inlE (Fc := Fc) (r := r)))
  have hold : ∀ x : W, (gadgetGraph M rep (r := r)).Reachable (Sum.inl x0) (Sum.inl x) :=
    fun x => ((hTc.preconnected x0 x).map
      (SimpleGraph.Embedding.map (inlE (Fc := Fc) (r := r)) T).toHom).mono hle
  have hreach : ∀ z : GV W Fc r, (gadgetGraph M rep (r := r)).Reachable (Sum.inl x0) z := by
    rintro (x | ⟨q, j⟩)
    · exact hold x
    · obtain ⟨hA, hB⟩ := gadget_chain_adj M rep (r := r) q
      have hj : (Sum.inr (q, j) : GV W Fc r) = gv q j.val := (gv_eq q j.2).symm
      by_cases hjr : j.val ≤ r
      · have := (hA _ (mem_chA.2 ⟨j.val, by omega, hj.symm⟩)).2
        exact (hold _).trans this.symm.reachable
      · have := (hB _ (mem_chB.2 ⟨j.val, by omega, j.2, hj.symm⟩)).1
        exact (hold _).trans this.symm.reachable
  have : Nonempty (GV W Fc r) := ⟨Sum.inl x0⟩
  exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩

end Construction

end FabriciJendrol
