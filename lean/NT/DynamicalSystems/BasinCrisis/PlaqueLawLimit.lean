import NT.DynamicalSystems.BasinCrisis.PlaqueHistories
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

private theorem measure_le_of_nonneg_continuous_tests {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0, (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, f x ∂ν) : μ≤ν := by
  have hC (K : Set X) (hK : IsClosed K) : μ K≤ν K := by
    let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto (tendsto_lintegral_thickenedIndicator_of_isClosed μ hK hr hLim)
      (tendsto_lintegral_thickenedIndicator_of_isClosed ν hK hr hLim)
      (Eventually.of_forall fun n => h (thickenedIndicator (hr n) K))
  refine Measure.le_iff.mpr ?_
  intro U hU
  rw [hU.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ _)]
  exact iSup_le fun K => iSup_le fun hKU => iSup_le fun hK =>
    (hC K hK).trans (measure_mono hKU)

/-- Domination up to a finite multiplier passes to simultaneous
weak limits of the two measures and of the multiplier. -/
theorem probability_le_smul_of_tendsto {X T : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter T} [NeBot l]
    {p q : T→ProbabilityMeasure X} {p₀ q₀ : ProbabilityMeasure X}
    {c : T→ℝ≥0} {c₀ : ℝ≥0}
    (hp : Tendsto p l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) (hc : Tendsto c l (𝓝 c₀))
    (h : ∀ᶠ t in l, (p t : Measure X) ≤ (c t : ℝ≥0∞) • (q t : Measure X)) :
    (p₀ : Measure X) ≤ (c₀ : ℝ≥0∞) • (q₀ : Measure X) := by
  letI : IsFiniteMeasure ((c₀:ℝ≥0∞) • (q₀:Measure X)) :=
    ⟨by
      rw [Measure.smul_apply,measure_univ]
      change (c₀:ℝ≥0∞)*1 < ∞
      rw [mul_one]
      exact ENNReal.coe_lt_top⟩
  apply measure_le_of_nonneg_continuous_tests
  intro f
  let e (Q : ProbabilityMeasure X) : ℝ≥0∞ := ∫⁻ x, f x ∂(Q : Measure X)
  have hf : e q₀≠∞ := by
    obtain ⟨M,hM⟩ := f.isBounded_range.bddAbove
    have hb : ∀ x, (f x : ℝ≥0∞) ≤ (M:ℝ≥0∞) :=
      fun x => ENNReal.coe_le_coe.mpr (hM (mem_range_self x))
    have hTop := lintegral_mono hb (μ := (q₀ : Measure X))
    rw [lintegral_const,measure_univ,mul_one] at hTop
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hTop
  have hp' := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hp) f
  have hq' : Tendsto (fun t => e (q t)) l (𝓝 (e q₀)) :=
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hq) f
  have hc' : Tendsto (fun t => (c t:ℝ≥0∞)) l (𝓝 (c₀:ℝ≥0∞)) :=
    ENNReal.continuous_coe.continuousAt.tendsto.comp hc
  have hR := ENNReal.Tendsto.mul hc' (Or.inr hf) hq' (Or.inr ENNReal.coe_ne_top)
  have h' := le_of_tendsto_of_tendsto hp' hR (h.mono fun {t} ht => by
    have H := lintegral_mono' ht (le_refl (fun x => (f x : ℝ≥0∞)))
    rw [lintegral_smul_measure] at H
    exact H)
  rw [lintegral_smul_measure]
  exact h'

/-- Fixed lower density bounds pass to weak limits as well. The
right-hand measure is allowed to vary along with the left-hand one. -/
theorem smul_probability_le_of_tendsto {X T : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter T} [NeBot l]
    {p q : T→ProbabilityMeasure X} {p₀ q₀ : ProbabilityMeasure X} (c : ℝ≥0)
    (hp : Tendsto p l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀))
    (h : ∀ᶠ t in l, (c:ℝ≥0∞) • (p t : Measure X) ≤ (q t : Measure X)) :
    (c:ℝ≥0∞) • (p₀ : Measure X) ≤ (q₀ : Measure X) := by
  by_cases hc : c=0
  · simpa only [hc,ENNReal.coe_zero,zero_smul] using (Measure.zero_le (q₀ : Measure X))
  have he (μ ν : Measure X) : (c:ℝ≥0∞) • μ≤ν ↔ μ≤((c⁻¹:ℝ≥0):ℝ≥0∞) • ν := by
    have hprod : ((c⁻¹:ℝ≥0):ℝ≥0∞)*(c:ℝ≥0∞)=1 := by norm_cast; exact inv_mul_cancel₀ hc
    have hprod' : (c:ℝ≥0∞)*((c⁻¹:ℝ≥0):ℝ≥0∞)=1 := by rw [mul_comm,hprod]
    have hMon (d : ℝ≥0∞) {a b : Measure X} (h : a≤b) : d • a≤d • b := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_left' (Measure.le_iff.mp h s hs) d
    constructor
    · intro hh
      have h' := hMon ((c⁻¹:ℝ≥0):ℝ≥0∞) hh
      rwa [smul_smul,hprod,one_smul] at h'
    · intro hh
      have h' := hMon (c:ℝ≥0∞) hh
      rwa [smul_smul,hprod',one_smul] at h'
  exact (he _ _).2 (probability_le_smul_of_tendsto hp hq tendsto_const_nhds
    (h.mono fun {t} ht => (he _ _).1 ht))

/-- Density inequalities for an entire mixture of plaques can be
formulated on the joint law of plaque and horizontal coordinate.
Their reference is the product of the current plaque marginal and
the chosen uniform horizontal law, so this reference varies too. -/
theorem joint_plaque_density_limits {P I T : Type*}
    [MetricSpace P] [MetricSpace I] [SecondCountableTopology P] [SecondCountableTopology I]
    [MeasurableSpace P] [MeasurableSpace I] [BorelSpace P] [BorelSpace I]
    {l : Filter T} [NeBot l] {ζ : T→ProbabilityMeasure (P×I)} {ζ₀ : ProbabilityMeasure (P×I)}
    (dx : ProbabilityMeasure I) (c C : ℝ≥0) (hζ : Tendsto ζ l (𝓝 ζ₀))
    (hBound : ∀ᶠ t in l,
      let u := ((ζ t).map (continuous_fst.measurable.aemeasurable)).prod dx
      (c:ℝ≥0∞) • (u : Measure (P×I)) ≤ (ζ t : Measure (P×I)) ∧
        (ζ t : Measure (P×I)) ≤ (C:ℝ≥0∞) • (u : Measure (P×I))) :
    let u₀ := (ζ₀.map (continuous_fst.measurable.aemeasurable)).prod dx
    (c:ℝ≥0∞) • (u₀ : Measure (P×I)) ≤ (ζ₀ : Measure (P×I)) ∧
      (ζ₀ : Measure (P×I)) ≤ (C:ℝ≥0∞) • (u₀ : Measure (P×I)) := by
  let u (p : ProbabilityMeasure (P×I)) : ProbabilityMeasure (P×I) :=
    (p.map (continuous_fst.measurable.aemeasurable)).prod dx
  have hU : Continuous u := ProbabilityMeasure.continuous_prod.comp
    ((ProbabilityMeasure.continuous_map continuous_fst).prodMk continuous_const)
  have h := hU.continuousAt.tendsto.comp hζ
  exact ⟨smul_probability_le_of_tendsto c h hζ (hBound.mono fun {t} ht => ht.1),
    probability_le_smul_of_tendsto hζ h tendsto_const_nhds (hBound.mono fun {t} ht => ht.2)⟩

#print axioms probability_le_smul_of_tendsto
#print axioms smul_probability_le_of_tendsto
#print axioms joint_plaque_density_limits

end
end BasinCrisis
