import NT.DynamicalSystems.BasinCrisis.PlaqueSelectorRestriction
import NT.DynamicalSystems.BasinCrisis.PlaqueErgodicComponents
import NT.DynamicalSystems.BasinCrisis.ConditionalPlaqueDensity

namespace BasinCrisis

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BasinCrisis

noncomputable section

private theorem appendPresent_eq_self_after_drop_of_consistent {X : Type*} {F : X→X}
    {p : ℕ→X} (hp : p∈consistentHistorySet F) : appendPresent F (dropPresent p)=p := by
  funext i
  cases i with
  | zero => exact hp 0
  | succ _ => rfl

theorem appendPresent_ergodic_of_backward {X : Type*} [MeasurableSpace X] {F : X→X} {μ : Measure (ℕ→X)}
    (hB : Ergodic dropPresent μ) (hF : MeasurePreserving (appendPresent F) μ μ)
    (hC : ∀ᵐ p ∂μ, p∈consistentHistorySet F) : Ergodic (appendPresent F) μ := by
  refine ⟨hF,⟨fun S hS hs => hB.quasiErgodic.aeconst_set₀ hS.nullMeasurableSet ?_⟩⟩
  filter_upwards [hC] with p hp
  have he : appendPresent F (dropPresent p)=p := appendPresent_eq_self_after_drop_of_consistent hp
  have hh : appendPresent F (dropPresent p)∈S ↔ dropPresent p∈S := by
    change dropPresent p∈(appendPresent F ⁻¹' S) ↔ _
    rw [hs]
  rw [he] at hh
  exact propext hh.symm

theorem present_marginal_ergodic {X : Type*} [MeasurableSpace X] (F : X→X) (hF : Measurable F)
    (μ : Measure (ℕ→X)) (hμ : Ergodic (appendPresent F) μ) :
    Ergodic F (μ.map (fun p => p 0)) := by
  have hProj : MeasurePreserving (fun p : ℕ→X => p 0) μ (μ.map (fun p => p 0)) :=
    ⟨measurable_pi_apply 0,rfl⟩
  exact hProj.ergodic_of_ergodic_semiconj hμ hF (fun _ => rfl)

local instance : Nonempty PlaqueInterval := ⟨unitize 0⟩

local instance {X : Type*} [MetricSpace X] [Nonempty X] : Nonempty (HistoryCharts X) :=
  ⟨fun _ => ⟨ContinuousMap.const _ (Classical.choice inferInstance),
    LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩⟩

set_option maxHeartbeats 1000000 in
/-- The invariant joint law of complete history plaques passes
to ergodic components with the same horizontal density bounds.
The empirical backward component is constant on each compatible
chart and its regular conditional joint law still has the
original density bounds relative to its own graph marginal. -/
theorem invariant_plaque_law_ergodic_components {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) {Λ : ℝ} (hΛ : 1 < Λ)
    (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (hInv : let μ := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) μ μ)
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (c C : ℝ≥0∞)
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval)
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)))
    (hHi : (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤C •
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))) :
    let Tape := ℕ→X
    let P := ProbabilityMeasure Tape
    letI : MeasurableSpace P := borel _
    let e : HistoryCharts X × PlaqueInterval→Tape := chartEvaluation
    let μ := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map e
    ∃ q : Tape→P, ∃ label : HistoryCharts X→P,
      Measurable q ∧ Measurable label ∧
      (∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), q (e u)=label u.1) ∧
      ∀ᵐ p ∂μ,
        let law := (q p : Measure Tape)
        let joint := condDistrib id (label ∘ Prod.fst) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) (q p)
        joint.map e=law ∧
        c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) joint≤joint ∧
        joint≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) joint ∧
        Ergodic (appendPresent F) law ∧
        Ergodic F (law.map (fun t => t 0)) := by
  let Tape := ℕ→X
  let P := ProbabilityMeasure Tape
  letI : MetricSpace Tape := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace Tape := inferInstanceAs (CompactSpace (ℕ→X))
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (HistoryCharts X) := TopologicalSpace.metrizableSpaceMetric _
  let J := HistoryCharts X × PlaqueInterval
  let e : J→Tape := chartEvaluation
  have he : Continuous e := chartEvaluation_continuous
  let μ : ProbabilityMeasure Tape := Ξ.map he.measurable.aemeasurable
  let ξ : Measure J := Ξ
  letI : Nonempty P := ⟨μ⟩
  obtain ⟨q,label,hq,hLabel,hqInv,hFactor,hEmp,hFwd,hCons,hRestr⟩ :=
    empirical_assignment_preserves_plaque_parts F hF hΛ Ξ hInv hGood c C hLo hHi
  let l : J→P := label ∘ Prod.fst
  have hl : Measurable l := hLabel.comp measurable_fst
  have hFactor' : q ∘ e =ᵐ[ξ] l := hFactor
  have hMarg : (μ : Measure Tape).map q=ξ.map l := by
    change (ξ.map e).map q=ξ.map l
    rw [Measure.map_map hq he.measurable,Measure.map_congr hFactor']
  let K := condDistrib id l ξ
  have hEvalCond : ∀ᵐ p ∂(μ : Measure Tape), (K (q p)).map e=condDistrib id q (μ : Measure Tape) (q p) := by
    have h1 := condDistrib_map (mβ:=borel P) (X:=q) (Y:=id) (ν:=ξ) (f:=e)
      hq.aemeasurable measurable_id.aemeasurable he.measurable.aemeasurable
    have h2 := condDistrib_comp (mβ:=borel P) (μ:=ξ) (Y:=id) l measurable_id.aemeasurable he.measurable
    have h3 := condDistrib_congr_right (mβ:=borel P) (Y:=e) hFactor'
    rw [Measure.map_congr hFactor'] at h1
    have h1' : condDistrib id q (μ : Measure Tape) =ᵐ[ξ.map l] condDistrib e l ξ := by
      simpa only [Function.id_comp,h3] using h1
    have h2' : condDistrib e l ξ =ᵐ[ξ.map l] K.map e := by
      simpa only [Function.comp_id,K] using h2
    have h4 := (h1'.trans h2').symm
    rw [←hMarg] at h4
    have h5 := (Measure.tendsto_ae_map (μ:=(μ : Measure Tape)) hq.aemeasurable).eventually h4
    filter_upwards [h5] with p hp
    simpa only [Kernel.map_apply _ he.measurable] using hp
  have hb := conditional_plaque_density Ξ unitPlaqueLength label hLabel c C hLo hHi
  have hBounds : ∀ᵐ p ∂(μ:Measure Tape),
      c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (K (q p))≤K (q p) ∧
        K (q p)≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (K (q p)) := by
    rw [←hMarg] at hb
    exact (Measure.tendsto_ae_map (μ:=(μ : Measure Tape)) hq.aemeasurable).eventually hb
  have heq := empirical_selector_conditional_ergodic (dropPresent : Tape→Tape) dropPresent_continuous μ
    (dropPresent_preserves hInv) q hq hqInv hEmp
  refine ⟨q,label,hq,hLabel,hFactor,?_⟩
  filter_upwards [heq,hEvalCond,hBounds,hFwd,hCons] with p hp hEval hDen hPres hCons'
  have hErg := appendPresent_ergodic_of_backward hp.2 hPres hCons'
  exact ⟨hEval.trans hp.1,hDen.1,hDen.2,hErg,present_marginal_ergodic F hF.measurable _ hErg⟩

#print axioms appendPresent_ergodic_of_backward
#print axioms present_marginal_ergodic
#print axioms invariant_plaque_law_ergodic_components

end
end BasinCrisis
