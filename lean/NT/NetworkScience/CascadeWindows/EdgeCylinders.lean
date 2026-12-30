import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

open scoped ENNReal NNReal BigOperators unitInterval Finset

namespace Watts

open Set MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph

/-- Specifying a finite family of present edges and a disjoint finite
family of absent edges, with no constraints on the remaining edges. -/
def edgeCylinder {V : Type*} (A D : Finset (Sym2 V)) : Set (SimpleGraph V) :=
  {G | (↑A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (↑D : Set (Sym2 V)) G.edgeSet}

theorem edgeCylinder_measurable {V : Type*} (A D : Finset (Sym2 V)) :
    MeasurableSet (edgeCylinder A D) := by
  have h :
      edgeCylinder A D =
        (⋂ e ∈ A, {G : SimpleGraph V | e ∈ G.edgeSet}) ∩
        (⋂ e ∈ D, {G : SimpleGraph V | e ∉ G.edgeSet}) := by
    ext G
    simp [edgeCylinder,Set.disjoint_left,Set.subset_def]
  rw [h]
  refine .inter (MeasurableSet.biInter A.finite_toSet.countable (fun e _ => ?_))
    (MeasurableSet.biInter D.finite_toSet.countable (fun e _ => ?_))
  · simpa only [Set.preimage_singleton_true] using (measurable_set_iff.mp measurable_edgeSet e) (measurableSet_singleton True)
  · have h₀ : MeasurableSet {G : SimpleGraph V | e ∈ G.edgeSet} :=
      by simpa only [Set.preimage_singleton_true] using (measurable_set_iff.mp measurable_edgeSet e) (measurableSet_singleton True)
    exact h₀.compl

/-- The exact finite-cylinder probability of the actual Mathlib
binomial random graph, not an independent approximation to it. -/
theorem binomial_edge_cylinder {V : Type*} [Countable V] (p : I)
    (A D : Finset (Sym2 V)) (hAD : Disjoint A D)
    (hA : ∀ e∈A, ¬e.IsDiag) (hD : ∀ e∈D, ¬e.IsDiag) :
    SimpleGraph.binomialRandom V p (edgeCylinder A D) =
      (toNNReal p : ℝ≥0∞)^A.card * (toNNReal (σ p) : ℝ≥0∞)^D.card := by
  classical
  rw [SimpleGraph.binomialRandom_eq_map,Measure.map_apply measurable_fromEdgeSet
    (edgeCylinder_measurable A D)]
  let P : Set (Set (Sym2 V)) :=
    {S | (↑A : Set (Sym2 V)) ⊆ S ∧ Disjoint (↑D : Set (Sym2 V)) S}
  have he : fromEdgeSet ⁻¹' edgeCylinder A D=P := by
    ext S
    simp only [P,mem_preimage,edgeCylinder,mem_setOf_eq,edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨ha,hd⟩
      refine ⟨fun e he => (ha he).1,Set.disjoint_left.mpr ?_⟩
      intro e he heS
      exact Set.disjoint_left.mp hd he ⟨heS,hD e he⟩
    · rintro ⟨ha,hd⟩
      exact ⟨fun e he => ⟨ha he,hA e he⟩,hd.mono_right Set.diff_subset⟩
  rw [he,setBernoulli_apply']
  let choices : Sym2 V → Set Prop := fun e => if e∈A then {True} else {False}
  have hchoices :
      (fun f : Sym2 V → Prop => {e | f e}) ⁻¹' P = (↑(A∪D) : Set (Sym2 V)).pi choices := by
    ext f
    change ((↑A : Set (Sym2 V)) ⊆ {e | f e} ∧ Disjoint (↑D : Set (Sym2 V)) {e | f e})
      ↔ ∀ e∈(↑(A∪D) : Set (Sym2 V)), f e∈choices e
    constructor
    · rintro ⟨ha,hd⟩ e he
      by_cases h : e∈A
      · simpa [choices,h] using ha h
      · have h' : e∈D := (Finset.mem_union.mp he).resolve_left h
        have hf : ¬f e := fun hfe => Set.disjoint_left.mp hd h' hfe
        simpa [choices,h] using hf
    · intro h
      refine ⟨fun e he => ?_,Set.disjoint_left.mpr ?_⟩
      · have he' : e∈A := he
        simpa [choices,he'] using h e (Finset.mem_union_left D he')
      · intro e he
        have hf : e∉A := fun ha => Finset.disjoint_left.mp hAD ha he
        simpa [choices,hf] using h e (Finset.mem_union_right A he)
  rw [hchoices,infinitePi_pi _ (fun e _ => by unfold choices; split <;> exact measurableSet_singleton _),
    Finset.prod_union hAD]
  congr 1
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro e he
    simp [choices,he,hA e he,ENNReal.smul_def,dirac_apply']
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro e he
    have hn : e∉A := fun ha => Finset.disjoint_left.mp hAD ha he
    simp [choices,hn,hD e he,ENNReal.smul_def,dirac_apply']

theorem binomial_forced_edges {V : Type*} [Countable V] (p : I)
    (A : Finset (Sym2 V)) (hA : ∀ e∈A, ¬e.IsDiag) :
    SimpleGraph.binomialRandom V p {G | (↑A : Set (Sym2 V)) ⊆ G.edgeSet} =
      (toNNReal p : ℝ≥0∞)^A.card := by
  simpa [edgeCylinder] using binomial_edge_cylinder (V:=V) p A ∅ (by simp) hA (by simp)

#print axioms binomial_edge_cylinder

end Watts
