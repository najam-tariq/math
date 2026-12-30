import NT.DynamicalSystems.BasinCrisis.StableGraphSliceVolume
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace BasinCrisis

open Real Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

theorem orbitEmpirical_continuous {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X→X} (hT : Continuous T) (n : ℕ) :
    Continuous (fun x => orbitEmpirical T x n) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h : Continuous (fun y => (∑ k ∈ Finset.range (n+1), f ((T^[k]) y))/((n+1:ℕ):ℝ)) :=
    (continuous_finset_sum _ fun k _ => f.continuous.comp (hT.iterate k)).div_const _
  simpa only [orbitEmpirical_test,real_birkhoffAverage_eq_div,birkhoffSum] using
    h.continuousAt (x:=x)

/-- For a continuous physical map the full ambient basin of
one probability is Borel, even when the physical phase
space itself is not compact. -/
theorem forwardBasin_measurable_of_continuous {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X→X} (hT : Continuous T) (m : ProbabilityMeasure X) :
    MeasurableSet (forwardBasin T m) := by
  letI : MeasurableSpace (ProbabilityMeasure X) := borel _
  letI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  exact measurableSet_tendsto (𝓝 m) (fun n => (orbitEmpirical_continuous hT n).measurable)

theorem lifted_physical_basin_measurable {F : State→State} (hF : Continuous F)
    (m : ProbabilityMeasure State) :
    MeasurableSet (liftProjection ⁻¹' forwardBasin F m) := by
  have hLip : LipschitzWith 1 liftProjection := LipschitzWith.of_dist_le_mul (fun a b => by
    simpa using liftProjection_dist_le a b)
  exact (forwardBasin_measurable_of_continuous hF m).preimage hLip.continuous.measurable

#print axioms orbitEmpirical_continuous
#print axioms forwardBasin_measurable_of_continuous
#print axioms lifted_physical_basin_measurable

end
end BasinCrisis
