import NT.DynamicalSystems.BasinCrisis.CoupledErgodicHistory

namespace BasinCrisis

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BasinCrisis

noncomputable section

local instance : Nonempty PlaqueInterval := ⟨unitize 0⟩

local instance {X : Type*} [MetricSpace X] [Nonempty X] : Nonempty (HistoryCharts X) :=
  ⟨fun _ => ⟨ContinuousMap.const _ (Classical.choice inferInstance),
    LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩⟩

set_option maxHeartbeats 850000 in
/-- An almost-sure property proved in every admissible ergodic
chart law also holds for their invariant mixture. An additional
measurable full-measure chart property is retained componentwise. -/
theorem ae_of_full_chart_components {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle)
    {Λ : ℝ} (hΛ : 1 < Λ) (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (hInv : let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) ν ν)
    (hWrap : (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0)
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (R : Set (HistoryCharts X)) (hR : (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (c C : ℝ≥0∞)
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval)
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)))
    (hHi : (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤C •
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)))
    (U : Set (HistoryCharts X × PlaqueInterval)) (hU : MeasurableSet U)
    (hPart : ∀ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let z := (ζ : Measure (HistoryCharts X × PlaqueInterval))
      Ergodic F ((z.map chartEvaluation).map (fun p => p 0)) →
      c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) z≤z →
      z≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) z →
      z ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0 → z ((Prod.fst ⁻¹' R)ᶜ)=0 → z Uᶜ=0) :
    (Ξ : Measure (HistoryCharts X × PlaqueInterval)) Uᶜ=0 := by
  let Xp := HistoryCharts X × PlaqueInterval
  let Tape := ℕ→X
  let P := ProbabilityMeasure Tape
  letI : MetricSpace Tape := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace Tape := inferInstanceAs (CompactSpace (ℕ→X))
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (HistoryCharts X) := TopologicalSpace.metrizableSpaceMetric _
  let e : Xp→Tape := chartEvaluation
  have he : Continuous e := chartEvaluation_continuous
  let μ : ProbabilityMeasure Tape := Ξ.map he.measurable.aemeasurable
  let ξ : Measure Xp := Ξ
  obtain ⟨q,label,hq,hLabel,hFactor,hComponents⟩ :=
    invariant_plaque_law_ergodic_components F hF hΛ Ξ hInv hGood c C hLo hHi
  let l : Xp→P := label ∘ Prod.fst
  have hl : Measurable l := hLabel.comp measurable_fst
  have hMarg : (μ : Measure Tape).map q=ξ.map l := by
    change (ξ.map e).map q=ξ.map l
    rw [Measure.map_map hq he.measurable]
    exact Measure.map_congr (show q ∘ e =ᵐ[ξ] l from hFactor)
  let K := condDistrib id l ξ
  have hK : K ∘ₘ (ξ.map l)=ξ := by
    simpa only [K,Measure.map_id] using
      (condDistrib_comp_map (mβ:=borel P) (μ:=ξ) (X:=l) (Y:=id) hl.aemeasurable measurable_id.aemeasurable)
  have hPreserved {s : Set Xp} (hs : ξ sᶜ=0) : ∀ᵐ p ∂(μ : Measure Tape), K (q p) sᶜ=0 := by
    have hA : ∀ᵐ x ∂(K ∘ₘ ξ.map l), x∈s := by rw [hK]; exact ae_iff.mpr hs
    have hB := Measure.ae_ae_of_ae_comp hA
    rw [←hMarg] at hB
    exact ((Measure.tendsto_ae_map (μ:=(μ : Measure Tape)) hq.aemeasurable).eventually hB).mono
      (fun {p} h => ae_iff.mp h)
  have hComp : ∀ᵐ p ∂(μ : Measure Tape), K (q p) Uᶜ=0 := by
    filter_upwards [hComponents,hPreserved hWrap,hPreserved hR] with p hp hw hr
    obtain ⟨hEval,hL,hU,hErg,hState⟩ := hp
    let ζ : ProbabilityMeasure Xp := ⟨K (q p),inferInstance⟩
    exact hPart ζ (hEval.symm ▸ hState) hL hU hw hr
  have hKmeas : MeasurableSet {y : P | K y Uᶜ=0} :=
    measurableSet_eq_fun (K.measurable_coe hU.compl) measurable_const
  have hComp' : ∀ᵐ y ∂(μ : Measure Tape).map q, K y Uᶜ=0 :=
    (ae_map_iff hq.aemeasurable hKmeas).2 hComp
  rw [hMarg] at hComp'
  have hA : ∀ᵐ x ∂K ∘ₘ ξ.map l, x∈U :=
    Measure.ae_comp_of_ae_ae hU (hComp'.mono fun {y} hy => ae_iff.mpr hy)
  rw [hK] at hA
  exact ae_iff.mp hA

#print axioms ae_of_full_chart_components

end
end BasinCrisis
