import NT.DynamicalSystems.BasinCrisis.PlaqueContractionSeed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace BasinCrisis

open Real Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Forward-asymptotic points have the same empirical limit.
The comparison is in the physical metric, without tangent or
backward-history conditions on the point being transported. -/
theorem forwardBasin_of_asymptotic_on_compact {G : X→X} {m : ProbabilityMeasure X} {x y : X}
    {K : Set X} (hK : IsCompact K)
    (hOrbits : ∀ᶠ n : ℕ in atTop, ((G^[n]) x)∈K ∧ ((G^[n]) y)∈K)
    (hx : x∈forwardBasin G m)
    (hxy : Tendsto (fun n : ℕ => dist ((G^[n]) x) ((G^[n]) y)) atTop (𝓝 0)) :
    y∈forwardBasin G m := by
  have hx' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hx
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hu : UniformContinuousOn f K := hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  have hDiff : Tendsto (fun n : ℕ => f ((G^[n]) y)-f ((G^[n]) x)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hxy) δ hδ,hOrbits] with n hn hmem
    have hd : dist ((G^[n]) x) ((G^[n]) y)<δ := by
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at hn
    simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hδ' _ hmem.1 _ hmem.2 hd
  have hh := hDiff.cesaro.comp (tendsto_add_atTop_nat 1)
  have he (n : ℕ) : (∫ z, f z ∂(orbitEmpirical G y n : Measure X)) -
      (∫ z, f z ∂(orbitEmpirical G x n : Measure X)) =
      ((↑(n+1) : ℝ)⁻¹) * ∑ i ∈ Finset.range (n+1), (f ((G^[i]) y)-f ((G^[i]) x)) := by
    simp only [orbitEmpirical_test,real_birkhoffAverage_eq_div,birkhoffSum,Finset.sum_sub_distrib]
    ring
  have hZero : Tendsto (fun n => (∫ z, f z ∂(orbitEmpirical G y n : Measure X)) -
      (∫ z, f z ∂(orbitEmpirical G x n : Measure X))) atTop (𝓝 0) := by
    simpa only [he,Function.comp_def] using hh
  have hf := hZero.add (hx' f)
  simpa only [sub_add_cancel,zero_add] using hf

variable [CompactSpace X]

theorem forwardBasin_of_asymptotic {G : X→X} {m : ProbabilityMeasure X} {x y : X}
    (hx : x∈forwardBasin G m)
    (hxy : Tendsto (fun n : ℕ => dist ((G^[n]) x) ((G^[n]) y)) atTop (𝓝 0)) :
    y∈forwardBasin G m :=
  forwardBasin_of_asymptotic_on_compact isCompact_univ
    (Eventually.of_forall (fun _ => ⟨mem_univ _,mem_univ _⟩)) hx hxy

/-- A measurable box has positive basin volume if a positive
set of center parameters has positive horizontal sections
tracking generic orbits. The box evaluation need only push
its product law absolutely continuously into the ambient measure. -/
theorem forwardBasin_pos_of_tracking_box
    {G : X→X} (hG : Measurable G) (m : ProbabilityMeasure X)
    {Y I : Type*} [MeasurableSpace Y] [MeasurableSpace I]
    (a : Measure Y) (b : Measure I) [SFinite a] [SFinite b]
    (vol : Measure X) (E : Y×I→X) (hE : Measurable E)
    (hAC : (a.prod b).map E ≪ vol) {U : Set Y} (hU : 0<a U)
    (hTrack : ∀ s∈U, ∃ V : Set I, 0 < b V ∧ ∀ t∈V,
      ∃ x∈forwardBasin G m,
        Tendsto (fun n : ℕ => dist ((G^[n]) x) ((G^[n]) (E (s,t)))) atTop (𝓝 0)) :
    0 < vol (forwardBasin G m) := by
  by_contra! h
  have hz : vol (forwardBasin G m)=0 := nonpos_iff_eq_zero.mp h
  have hm := forwardBasin_measurable hG m
  have hNull : (a.prod b) (E ⁻¹' forwardBasin G m)=0 := by
    rw [←Measure.map_apply hE hm]
    exact hAC hz
  have hNull' : ∀ᵐ p ∂a.prod b, E p∉forwardBasin G m := ae_iff.mpr (by simpa using hNull)
  have hSlices := Measure.ae_ae_of_ae_prod hNull'
  have hOut : ∀ᵐ s ∂a, s∉U := by
    filter_upwards [hSlices] with s hs
    change ∀ᵐ t ∂b, E (s,t)∉forwardBasin G m at hs
    intro hsu
    obtain ⟨V,hV,hTV⟩ := hTrack s hsu
    have hv : V⊆{t | E (s,t)∈forwardBasin G m} := by
      intro t ht
      obtain ⟨x,hx,hDist⟩ := hTV t ht
      exact forwardBasin_of_asymptotic hx hDist
    exact hV.ne' (measure_mono_null hv (by simpa only [not_not] using ae_iff.mp hs))
  exact hU.ne' (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hOut)

#print axioms forwardBasin_of_asymptotic_on_compact
#print axioms forwardBasin_of_asymptotic
#print axioms forwardBasin_pos_of_tracking_box

end
end BasinCrisis
