import NT.DynamicalSystems.BasinCrisis.PlaqueHistoryObservation

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology BasinCrisis

noncomputable section

def consistentHistorySet {X : Type*} (F : X→X) : Set (ℕ→X) :=
  {p | ∀ i, F (p (i+1))=p i}

theorem consistentHistorySet_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : X→X} (hF : Continuous F) : IsClosed (consistentHistorySet F) := by
  have he : consistentHistorySet F=⋂ i : ℕ, {p : ℕ→X | F (p (i+1))=p i} := by
    ext p
    simp only [consistentHistorySet,mem_setOf_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (hF.comp (continuous_apply (i+1))) (continuous_apply i)

/-- On consistent histories the shift that appends the next
state is invertible; its inverse simply drops the present. -/
def consistentHistoryShift {X : Type*} [TopologicalSpace X] (F : X→X) (hF : Continuous F) :
    consistentHistorySet F ≃ₜ consistentHistorySet F where
  toFun p := ⟨appendPresent F p,by
    intro i
    cases i with
    | zero => rfl
    | succ i => exact p.property i⟩
  invFun p := ⟨fun i => p.val (i+1),fun i => p.property (i+1)⟩
  left_inv p := Subtype.ext (funext fun _ => rfl)
  right_inv p := Subtype.ext (funext fun i => by
    cases i with
    | zero => exact p.property 0
    | succ _ => rfl)
  continuous_toFun := ((appendPresent_continuous hF).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun p : consistentHistorySet F => fun i : ℕ => p.val (i+1)) :=
      continuous_pi fun i => (continuous_apply (i+1)).comp continuous_subtype_val
    exact h.subtype_mk _

/-- The complete-plaques joint law projects to histories whose
map relation holds at every age almost surely. -/
theorem joint_law_ae_consistent {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (F : X→X) (hF : Continuous F) (Λ : ℝ)
    (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0) :
    ∀ᵐ q ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation, q∈consistentHistorySet F := by
  have hA (i : ℕ) : ∀ᵐ p ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), p.1∈chartGoodAt F Λ i :=
    ae_iff.mpr (hGood i)
  have hM : Measurable (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X) :=
    chartEvaluation_continuous.measurable
  apply (ae_map_iff hM.aemeasurable (consistentHistorySet_closed hF).measurableSet).2
  exact (ae_all_iff.mpr hA).mono fun {p} hp i => (hp i).1 p.2

/-- Invariance of the history law also gives invariance of its
present-state marginal. -/
theorem present_marginal_preserves {X : Type*} [MeasurableSpace X] (F : X→X) (hF : Measurable F)
    (ν : Measure (ℕ→X)) (hν : MeasurePreserving (appendPresent F) ν ν) :
    MeasurePreserving F (ν.map (fun p => p 0)) (ν.map (fun p => p 0)) := by
  have hP : Measurable (fun p : ℕ→X => p 0) := measurable_pi_apply 0
  refine ⟨hF,?_⟩
  rw [Measure.map_map hF hP]
  change ν.map ((fun p : ℕ→X => p 0) ∘ appendPresent F)=ν.map (fun p => p 0)
  rw [←Measure.map_map hP hν.measurable,hν.map_eq]

#print axioms consistentHistoryShift
#print axioms joint_law_ae_consistent
#print axioms present_marginal_preserves

end
end BasinCrisis
