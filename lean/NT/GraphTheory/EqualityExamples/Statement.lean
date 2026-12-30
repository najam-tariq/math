import Mathlib

open Finset
open scoped BigOperators

namespace BasteMatchingEquality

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

abbrev BlockVertices (d k : ℕ) := Fin k × (Bool × Fin d)

def deletedBlockAdj {d k : ℕ} (u v : BlockVertices d k) : Prop :=
  u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ ¬ (u.2.2.val = 0 ∧ v.2.2.val = 0)

instance {d k : ℕ} : DecidableRel (@deletedBlockAdj d k) := fun u v =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬ (_ ∧ _)))

/-- An enumeration of all vertices by an odd number of deleted-edge blocks.
Only block edges are required to lie in G: the spanning subgraph need not be induced. -/
def HasOddDeletedBlockUnion {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ k : ℕ, Odd k ∧ ∃ e : BlockVertices d k ≃ V,
    ∀ u v, deletedBlockAdj u v → G.Adj (e u) (e v)

def AttainsMinimum {V : Type*} (G : SimpleGraph V) (q : ℚ) : Prop :=
  (∃ M : G.Subgraph, MaximalMatching M ∧ (matchingSize M : ℚ) = q) ∧
    ∀ M : G.Subgraph, MaximalMatching M → q ≤ (matchingSize M : ℚ)

/-- The equality clause, considered separately from the numerical upper bound. -/
def EqualityConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    3 ≤ d → G.Connected → G.IsRegularOfDegree d →
    (AttainsMinimum G (RHS (Fintype.card V) d) ↔ HasOddDeletedBlockUnion G d)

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

end BasteMatchingEquality
