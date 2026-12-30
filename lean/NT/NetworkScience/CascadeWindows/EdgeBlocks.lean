import NT.NetworkScience.CascadeWindows.EdgeCounts
import Mathlib

open Set MeasureTheory SimpleGraph
open scoped ENNReal NNReal unitInterval BigOperators

namespace Watts

open unitInterval

/-- Binomial mass on a tested edge block of size b. -/
noncomputable def testedMass (p : I) (b j : ℕ) : ℝ≥0∞ :=
  ((b.choose j : ℕ) : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^j *
    (toNNReal (σ p) : ℝ≥0∞)^(b-j)

theorem tested_count_measurable {V : Type*} (C : Finset (Sym2 V)) (j : ℕ) :
    MeasurableSet {G : SimpleGraph V | (presentAmong G C).card = j} := by
  classical
  have he : {G : SimpleGraph V | (presentAmong G C).card = j} =
      ⋃ S ∈ C.powersetCard j, edgeCylinder S (C \ S) := by
    ext G
    simp only [mem_setOf_eq,mem_iUnion,Finset.mem_powersetCard]
    constructor
    · intro hj
      refine ⟨presentAmong G C,⟨?_,hj⟩,?_,?_⟩
      · exact fun e he => ((presentAmong_spec G C e).mp he).1
      · exact fun e he => ((presentAmong_spec G C e).mp he).2
      · apply Set.disjoint_left.mpr
        intro e he heG
        exact (Finset.mem_sdiff.mp he).2 ((presentAmong_spec G C e).mpr
          ⟨(Finset.mem_sdiff.mp he).1,heG⟩)
    · rintro ⟨S,⟨hS,hj⟩,h⟩
      have he : G ∈ edgeCylinder (∅ ∪ S) (C \ S) := by simpa using h
      rw [cylinder_pins_tested_edges hS he,hj]
  rw [he]
  exact MeasurableSet.biUnion (C.powersetCard j).countable_toSet (fun _ _ =>
    edgeCylinder_measurable _ _)

/-- The actual graph event with forced edges and one count in each
tested block. No independence is built into this event definition. -/
def edgeAndCounts {V J : Type*} (A D : Finset (Sym2 V)) (U : Finset J)
    (C : J → Finset (Sym2 V)) (b : J → ℕ) : Set (SimpleGraph V) :=
  edgeCylinder A D ∩ {G | ∀ i ∈ U, (presentAmong G (C i)).card = b i}

theorem edgeAndCounts_measurable {V J : Type*} (A D : Finset (Sym2 V)) (U : Finset J)
    (C : J → Finset (Sym2 V)) (b : J → ℕ) :
    MeasurableSet (edgeAndCounts A D U C b) := by
  have he : {G | ∀ i∈U, (presentAmong G (C i)).card = b i} =
      ⋂ i∈U, {G | (presentAmong G (C i)).card = b i} := by
    ext G
    simp
  unfold edgeAndCounts
  rw [he]
  exact (edgeCylinder_measurable _ _).inter
    (MeasurableSet.biInter U.countable_toSet (fun i _ => tested_count_measurable (C i) (b i)))

/-- Conditional on all the forced edges, the count variables for
disjoint tested edge blocks have independent binomial laws. This is
proved directly in Mathlib's actual binomial random graph measure. -/
theorem binomial_edge_block_counts {V J : Type*} [Countable V] (p : I)
    (A D : Finset (Sym2 V)) (U : Finset J) (C : J → Finset (Sym2 V)) (b : J → ℕ)
    (hAD : Disjoint A D)
    (hA : ∀ e ∈ A, ¬e.IsDiag) (hD : ∀ e ∈ D, ¬e.IsDiag)
    (hAC : ∀ i ∈ U, Disjoint A (C i)) (hDC : ∀ i ∈ U, Disjoint D (C i))
    (hCC : (↑U : Set J).PairwiseDisjoint C)
    (hC : ∀ i ∈ U, ∀ e ∈ C i, ¬e.IsDiag) :
    SimpleGraph.binomialRandom V p (edgeAndCounts A D U C b) =
      ((toNNReal p : ℝ≥0∞)^A.card *
        (toNNReal (σ p) : ℝ≥0∞)^D.card) *
        ∏ i ∈ U, testedMass p (C i).card (b i) := by
  classical
  induction U using Finset.induction_on generalizing A D with
  | empty =>
    simpa [edgeAndCounts] using binomial_edge_cylinder p A D hAD hA hD
  | @insert i U hnot ih =>
    let K := (C i).powersetCard (b i)
    let family := fun S : Finset (Sym2 V) =>
      edgeAndCounts (A ∪ S) (D ∪ (C i \ S)) U C b
    have hei : edgeAndCounts A D (insert i U) C b = ⋃ S ∈ K, family S := by
      ext G
      simp only [edgeAndCounts,mem_inter_iff,mem_setOf_eq,Finset.forall_mem_insert,
        mem_iUnion, K,Finset.mem_powersetCard]
      constructor
      · rintro ⟨hforce,hj,htail⟩
        let S := presentAmong G (C i)
        refine ⟨S,⟨fun e he => ((presentAmong_spec G _ _).mp he).1,hj⟩,?_,htail⟩
        refine ⟨?_,?_⟩
        · intro e he
          exact (Finset.mem_union.mp he).elim (fun h => hforce.1 h)
            (fun h => ((presentAmong_spec G _ _).mp h).2)
        · apply Set.disjoint_left.mpr
          intro e he heG
          rcases Finset.mem_union.mp he with hd|hc
          · exact Set.disjoint_left.mp hforce.2 hd heG
          · exact (Finset.mem_sdiff.mp hc).2 ((presentAmong_spec G _ _).mpr
              ⟨(Finset.mem_sdiff.mp hc).1,heG⟩)
      · rintro ⟨S,⟨hS,hj⟩,hforce,htail⟩
        have hcyl : G ∈ edgeCylinder (A ∪ S) (C i \ S) :=
          ⟨hforce.1,hforce.2.mono_left (fun _ h => Finset.mem_union_right _ h)⟩
        refine ⟨⟨?_,?_⟩,by rw [cylinder_pins_tested_edges hS hcyl,hj],htail⟩
        · exact fun e he => hforce.1 (Finset.mem_union_left _ he)
        · exact hforce.2.mono_left (fun _ h => Finset.mem_union_left _ h)
    have hdis : (↑K : Set (Finset (Sym2 V))).PairwiseDisjoint family := by
      intro S hS T hT hne
      apply Set.disjoint_left.mpr
      intro G hGS hGT
      have hf (R : Finset (Sym2 V)) (hr : G ∈ family R) :
          G ∈ edgeCylinder (A ∪ R) (C i \ R) :=
        ⟨hr.1.1,hr.1.2.mono_left (fun _ h => Finset.mem_union_right _ h)⟩
      exact hne ((cylinder_pins_tested_edges (Finset.mem_powersetCard.mp hS).1 (hf _ hGS)).symm.trans
        (cylinder_pins_tested_edges (Finset.mem_powersetCard.mp hT).1 (hf _ hGT)))
    rw [hei,measure_biUnion_finset hdis (fun _ _ => edgeAndCounts_measurable _ _ _ _ _)]
    have hconst (S : Finset (Sym2 V)) (hS : S∈K) :
        SimpleGraph.binomialRandom V p (family S) =
          ((toNNReal p : ℝ≥0∞)^(A.card+b i) *
            (toNNReal (σ p) : ℝ≥0∞)^(D.card+((C i).card-b i))) *
            ∏ j ∈ U, testedMass p (C j).card (b j) := by
      have hS' := Finset.mem_powersetCard.mp hS
      have hi : i ∈ insert i U := Finset.mem_insert_self _ _
      have hACi := hAC i hi
      have hDCi := hDC i hi
      have htail (j : J) (hj : j∈U) : Disjoint (C i) (C j) :=
        hCC hi (Finset.mem_insert_of_mem hj) (fun he => hnot (he.symm ▸ hj))
      have hAD' : Disjoint (A ∪ S) (D ∪ (C i \ S)) := by
        rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
        exact ⟨⟨hAD,hACi.mono_right Finset.sdiff_subset⟩,
          ⟨(hDCi.mono_right hS'.1).symm,Finset.disjoint_sdiff⟩⟩
      have hAi : ∀ e∈A ∪ S, ¬e.IsDiag := fun e he =>
        (Finset.mem_union.mp he).elim (hA e) (fun h => hC i hi e (hS'.1 h))
      have hDi : ∀ e∈D ∪ (C i \ S), ¬e.IsDiag := fun e he =>
        (Finset.mem_union.mp he).elim (hD e) (fun h => hC i hi e (Finset.mem_sdiff.mp h).1)
      change SimpleGraph.binomialRandom V p (edgeAndCounts (A ∪ S) (D ∪ (C i \ S)) U C b) = _
      rw [ih _ _ hAD' hAi hDi
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hAC j (Finset.mem_insert_of_mem hj),(htail j hj).mono_left hS'.1⟩)
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hDC j (Finset.mem_insert_of_mem hj),(htail j hj).mono_left Finset.sdiff_subset⟩)
        (fun _ hj _ hl hne => hCC (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hne)
        (fun j hj => hC j (Finset.mem_insert_of_mem hj))]
      rw [Finset.card_union_of_disjoint (hACi.mono_right hS'.1),
        Finset.card_union_of_disjoint (hDCi.mono_right Finset.sdiff_subset),
        Finset.card_sdiff_of_subset hS'.1,hS'.2]
    rw [Finset.sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul,Finset.prod_insert hnot]
    unfold K testedMass
    rw [Finset.card_powersetCard,pow_add,pow_add]
    ac_rfl

#print axioms binomial_edge_block_counts

end Watts
