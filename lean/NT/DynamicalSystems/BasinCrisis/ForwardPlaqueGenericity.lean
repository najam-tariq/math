import NT.DynamicalSystems.BasinCrisis.RealizedCenterNorm

namespace BasinCrisis

open Real Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Forward empirical probabilities of an ergodic law converge
weakly to that law at almost every initial point. -/
theorem forward_orbit_empirical_ae {G : X→X} {m : ProbabilityMeasure X}
    (hG : Ergodic G (m : Measure X)) :
    ∀ᵐ x ∂(m : Measure X), Tendsto (orbitEmpirical G x) atTop (𝓝 m) := by
  obtain ⟨f,hTest⟩ := exists_countable_probability_tests (X:=X)
  let moments (p : ProbabilityMeasure X) (j : ℕ) := ∫ x, f j x ∂(p : Measure X)
  have hmC : Continuous moments := continuous_pi fun j =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f j)
  have hmE : IsClosedEmbedding moments := hmC.isClosedEmbedding hTest
  have hEach (j : ℕ) := ergodic_bounded_plaque_average hG (f j).continuous.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using (f j).norm_coe_le_norm x)
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  apply hmE.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.2
  intro j
  simpa only [moments,Function.comp_def,orbitEmpirical_test] using (hx j).comp (tendsto_add_atTop_nat 1)

end

theorem RealizedBandCenterLaw.ae_on_plaque {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) {P : BandState lo hi→Prop}
    (hP : ∀ᵐ x ∂(D.law : Measure (BandState lo hi)), P x) :
    ∀ᵐ Γ ∂((D.charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval)).map Prod.fst),
      Γ∈chartWrapSet (bandHorizontal lo hi) ∧
      (∀ j, Γ∈chartGoodAt (bandDynamics F lo hi hIn) D.backward_expansion j) ∧
      (∀ j, Γ∈D.source.tail j) ∧
      ∀ᵐ t ∂(unitPlaqueLength : Measure PlaqueInterval), P ((Γ 0).1 t) := by
  let X := BandState lo hi
  let J := HistoryCharts X × PlaqueInterval
  let ζ : Measure J := D.charts
  let p (u : J) : X := (u.1 0).1 u.2
  have hp : Continuous p := (continuous_apply 0).comp chartEvaluation_continuous
  have hLift : ∀ᵐ u ∂ζ, P (p u) := by
    rw [D.present_eq] at hP
    exact (Measure.tendsto_ae_map hp.measurable.aemeasurable).eventually hP
  have hWrap : ∀ᵐ u ∂ζ, u.1∈chartWrapSet (bandHorizontal lo hi) := ae_iff.mpr D.chart_wrap
  have hHist : ∀ᵐ u ∂ζ, ∀ j, u.1∈chartGoodAt (bandDynamics F lo hi hIn) D.backward_expansion j :=
    ae_all_iff.mpr (fun j => ae_iff.mpr (D.chart_history j))
  have hTail : ∀ᵐ u ∂ζ, ∀ j, u.1∈D.source.tail j :=
    ae_all_iff.mpr (fun j => ae_iff.mpr (D.chart_source_tail j))
  have hAC : plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ζ ≪ ζ :=
    (Measure.absolutelyContinuous_smul D.chart_weight_ne_zero).trans
      (Measure.absolutelyContinuous_of_le D.chart_lower)
  have hh := hAC.ae_le (hWrap.and (hHist.and (hTail.and hLift)))
  have hFib := Measure.ae_ae_of_ae_prod hh
  filter_upwards [hFib] with Γ hΓ
  change ∀ᵐ t ∂(unitPlaqueLength : Measure PlaqueInterval),
    Γ∈chartWrapSet (bandHorizontal lo hi) ∧
    (∀ j, Γ∈chartGoodAt (bandDynamics F lo hi hIn) D.backward_expansion j) ∧
    (∀ j, Γ∈D.source.tail j) ∧ P ((Γ 0).1 t) at hΓ
  obtain ⟨_,hW,hH,hT,_⟩ := hΓ.exists
  exact ⟨hW,hH,hT,hΓ.mono (fun _ h => h.2.2.2)⟩

#print axioms forward_orbit_empirical_ae
#print axioms RealizedBandCenterLaw.ae_on_plaque

end
end BasinCrisis
