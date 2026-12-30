import NT.NetworkScience.CascadeWindows.EdgeCylinders
import Mathlib.Data.Finset.Powerset

open Finset SimpleGraph MeasureTheory
open scoped ENNReal NNReal unitInterval BigOperators

namespace Watts

open unitInterval

noncomputable def presentAmong {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    Finset (Sym2 V) := by
  classical
  exact C.filter (fun e => e∈G.edgeSet)

theorem presentAmong_spec {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V))
    (e : Sym2 V) : e∈presentAmong G C ↔ e∈C ∧ e∈G.edgeSet := by
  classical
  exact mem_filter

theorem cylinder_pins_tested_edges {V : Type*} [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    {A C S : Finset (Sym2 V)} (hS : S ⊆ C)
    (h : G∈edgeCylinder (A∪S) (C\S)) :
    presentAmong G C=S := by
  classical
  ext e
  rw [presentAmong_spec]
  constructor
  · rintro ⟨heC,heG⟩
    by_contra heS
    exact Set.disjoint_left.mp h.2 (Finset.mem_sdiff.mpr ⟨heC,heS⟩) heG
  · exact fun he => ⟨hS he,h.1 (mem_union_right A he)⟩

/-- Counts on a prescribed finite tested set have their exact binomial
law jointly with an independent, disjoint family of forced edges. -/
theorem binomial_forced_and_count {V : Type*} [Countable V] (p : I)
    (A C : Finset (Sym2 V)) (hAC : Disjoint A C) (j : ℕ)
    (hA : ∀ e∈A, ¬e.IsDiag) (hC : ∀ e∈C, ¬e.IsDiag) :
    binomialRandom V p {G | (↑A : Set (Sym2 V)) ⊆ G.edgeSet ∧ (presentAmong G C).card=j} =
      (toNNReal p : ℝ≥0∞)^A.card *
        ((C.card.choose j : ℕ) : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^j *
        (toNNReal (σ p) : ℝ≥0∞)^(C.card-j) := by
  classical
  let family := fun S : Finset (Sym2 V) => edgeCylinder (A∪S) (C\S)
  have he : {G | (↑A : Set (Sym2 V)) ⊆ G.edgeSet ∧ (presentAmong G C).card=j} =
      ⋃ S ∈ C.powersetCard j, family S := by
    ext G
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_powersetCard]
    constructor
    · rintro ⟨ha,hj⟩
      let S := presentAmong G C
      refine ⟨S,⟨?_,hj⟩,?_,?_⟩
      · intro e he
        exact ((presentAmong_spec G C e).mp he).1
      · intro e he
        exact (Finset.mem_union.mp he).elim (fun h => ha h) (fun hu => ((presentAmong_spec G C e).mp hu).2)
      · apply Set.disjoint_left.mpr
        intro e he heG
        exact (Finset.mem_sdiff.mp he).2 ((presentAmong_spec G C e).mpr ⟨(Finset.mem_sdiff.mp he).1,heG⟩)
    · rintro ⟨S,⟨hS,hj⟩,h⟩
      exact ⟨fun e he => h.1 (mem_union_left S he),by rw [cylinder_pins_tested_edges hS h,hj]⟩
  have hs : (↑(C.powersetCard j) : Set (Finset (Sym2 V))).PairwiseDisjoint family := by
    intro S hS T hT hne
    apply Set.disjoint_left.mpr
    intro G hGS hGT
    exact hne ((cylinder_pins_tested_edges (Finset.mem_powersetCard.mp hS).1 hGS).symm.trans
      (cylinder_pins_tested_edges (Finset.mem_powersetCard.mp hT).1 hGT))
  rw [he,measure_biUnion_finset hs (fun S _ => edgeCylinder_measurable _ _)]
  have hconst (S) (hS : S ∈ C.powersetCard j) :
      binomialRandom V p (family S) =
        (toNNReal p : ℝ≥0∞)^(A.card+j)*(toNNReal (σ p) : ℝ≥0∞)^(C.card-j) := by
    have hh := Finset.mem_powersetCard.mp hS
    have hx : Disjoint (A∪S) (C\S) := by
      rw [Finset.disjoint_union_left]
      exact ⟨hAC.mono_right sdiff_subset,Finset.disjoint_sdiff⟩
    change binomialRandom V p (edgeCylinder (A∪S) (C\S)) = _
    rw [binomial_edge_cylinder p _ _ hx
      (fun e he => (mem_union.mp he).elim (hA e) (fun h => hC e (hh.1 h)))
      (fun e he => hC e (mem_sdiff.mp he).1),
      card_union_of_disjoint (hAC.mono_right hh.1),card_sdiff_of_subset hh.1,hh.2]
  rw [Finset.sum_congr rfl hconst,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,pow_add]
  ac_rfl

#print axioms binomial_forced_and_count

end Watts
