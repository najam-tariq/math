import Mathlib

open Finset
open scoped BigOperators

namespace BasteMatching

/-- The source defines maximality by independence of the uncovered vertices. -/
def MaximalMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ u v, u ∉ M.verts → v ∉ M.verts → ¬ G.Adj u v

noncomputable def matchingSize {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : ℕ :=
  Nat.card M.coe.edgeSet

theorem matchingSize_eq_ambient_card {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    matchingSize M = Nat.card M.edgeSet := by
  unfold matchingSize
  rw [← M.image_coe_edgeSet_coe]
  exact Nat.card_congr (Equiv.Set.image _ _ (Sym2.map.injective Subtype.val_injective))

def RHS (n d : ℕ) : ℚ := (2 * (d : ℚ) - 1) * n / (4*d) + 1/2

/-- The numerical clause of Baste et al., Conjecture 1.
This is an upper bound on the size of some maximal matching. -/
def NumericalConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    3 ≤ d → G.Connected → G.IsRegularOfDegree d →
    ∃ M : G.Subgraph, MaximalMatching M ∧ (matchingSize M : ℚ) ≤ RHS (Fintype.card V) d

/-- A mate relation packages the exact matching constraints. Fixed points
are the uncovered vertices. -/
structure ValidMate {V : Type*} (G : SimpleGraph V) (mate : V → V) : Prop where
  involutive : Function.Involutive mate
  adjacent : ∀ u, mate u ≠ u → G.Adj u (mate u)
  uncoveredIndependent : ∀ u v, mate u = u → mate v = v → ¬ G.Adj u v

noncomputable def mateOf {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (h : M.IsMatching) (u : V) : V := by
  classical
  exact if hu : u ∈ M.verts then Classical.choose (h hu) else u

theorem mate_adj_of_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (h : M.IsMatching)
    {u : V} (hu : u ∈ M.verts) : M.Adj u (mateOf M h u) := by
  classical
  simpa only [mateOf, dif_pos hu] using (Classical.choose_spec (h hu)).1

theorem mate_fixed_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (h : M.IsMatching)
    (u : V) : mateOf M h u = u ↔ u ∉ M.verts := by
  classical
  constructor
  · intro he hu
    have hadj := mate_adj_of_mem h hu
    rw [he] at hadj
    exact G.loopless.irrefl u (M.adj_sub hadj)
  · intro hu
    simp [mateOf, hu]

theorem mate_valid {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (h : MaximalMatching M) : ValidMate G (mateOf M h.1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ M.verts
    · have hadj := mate_adj_of_mem h.1 hu
      have hv := M.edge_vert (M.symm hadj)
      exact h.1.eq_of_adj_left (mate_adj_of_mem h.1 hv) (M.symm hadj)
    · have he := (mate_fixed_iff h.1 u).mpr hu
      simp [he]
  · intro u hn
    have hu : u ∈ M.verts := by
      by_contra hh
      exact hn ((mate_fixed_iff h.1 u).mpr hh)
    exact M.adj_sub (mate_adj_of_mem h.1 hu)
  · intro u v hu hv
    exact h.2 u v ((mate_fixed_iff h.1 u).mp hu) ((mate_fixed_iff h.1 v).mp hv)

noncomputable def fixedCount {V : Type*} [Fintype V] (mate : V → V) : ℕ := by
  classical exact (univ.filter (fun u => mate u = u)).card

theorem matchingSize_two_eq_verts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (h : M.IsMatching) :
    ∀ [Fintype M.verts], 2 * matchingSize M = M.verts.toFinset.card := by
  classical
  intro inst
  letI (v : M.verts) : Fintype (M.coe.neighborSet v) := M.coe.neighborSetFintype v
  change 2 * Nat.card M.coe.edgeSet = M.verts.toFinset.card
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  change 2 * M.coe.edgeFinset.card = M.verts.toFinset.card
  rw [← M.coe.sum_degrees_eq_twice_card_edges]
  have hd (v : M.verts) : M.coe.degree v = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨w, hw⟩ := h v.property
    exact ⟨⟨w, M.edge_vert (M.symm hw.1)⟩, hw.1,
      fun y hy => Subtype.ext (hw.2 y.val hy)⟩
  calc
    (∑ v : M.verts, M.coe.degree v) = ∑ _v : M.verts, (1 : ℕ) :=
      Finset.sum_congr rfl (fun v _ => hd v)
    _ = _ := by simp [Set.toFinset_card]

theorem matched_unmatched_balance {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (h : M.IsMatching) :
    2 * matchingSize M + fixedCount (mateOf M h) = Fintype.card V := by
  classical
  rw [matchingSize_two_eq_verts h]
  unfold fixedCount
  have he : univ.filter (fun u => mateOf M h u = u) = M.verts.toFinsetᶜ := by
    ext u
    simp [mate_fixed_iff]
  rw [he, Finset.card_add_card_compl]

#print axioms matched_unmatched_balance

end BasteMatching
