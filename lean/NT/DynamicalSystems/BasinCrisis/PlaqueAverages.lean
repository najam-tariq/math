import NT.DynamicalSystems.BasinCrisis.PlaqueLawLimit
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

/-- Average of the first `n+1` probability measures. -/
def plaqueAverage {X : Type*} [MeasurableSpace X] (μ : ℕ→ProbabilityMeasure X) (n : ℕ) :
    ProbabilityMeasure X :=
  ⟨((↑(n+1):ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n+1), (μ k : Measure X), ⟨by
    rw [Measure.smul_apply,Measure.finset_sum_apply]
    simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_cast) (ENNReal.natCast_ne_top _)⟩⟩

theorem plaqueAverage_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ℕ→ProbabilityMeasure X) {g : X→Y} (hg : Measurable g) (n : ℕ) :
    (plaqueAverage μ n).map hg.aemeasurable =
      plaqueAverage (fun k => (μ k).map hg.aemeasurable) n := by
  apply Subtype.ext
  change Measure.map g (((↑(n+1):ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n+1), (μ k : Measure X))=
    ((↑(n+1):ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n+1), (μ k : Measure X).map g
  simp only [← Measure.mapₗ_apply_of_measurable hg,map_smul,map_sum]

theorem plaqueAverage_apply {X : Type*} [MeasurableSpace X] (μ : ℕ→ProbabilityMeasure X)
    (n : ℕ) (S : Set X) :
    (plaqueAverage μ n : Measure X) S =
      ((↑(n+1):ℝ≥0∞)⁻¹) * ∑ k ∈ Finset.range (n+1), (μ k : Measure X) S := by
  simp only [plaqueAverage,ProbabilityMeasure.toMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.finset_sum_apply]

theorem plaqueAverage_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ℕ→ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(plaqueAverage μ n : Measure X)) =
      (1/((n:ℝ)+1))*∑ k ∈ Finset.range (n+1), ∫ x, f x ∂(μ k : Measure X) := by
  change (∫ x, f x ∂(((↑(n+1):ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n+1), (μ k : Measure X)))=_
  rw [integral_smul_measure,integral_finset_sum_measure (fun k _ => f.integrable (μ:=(μ k : Measure X)))]
  simp [ENNReal.toReal_add,ENNReal.natCast_ne_top,smul_eq_mul,one_div]

theorem plaqueAverage_integral_difference_tendsTo_zero {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : ℕ→ProbabilityMeasure X) (f : X →ᵇ ℝ)
    (h : Tendsto (fun k => (∫ x, f x ∂(μ k : Measure X))-(∫ x, f x ∂(ν k : Measure X)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, f x ∂(plaqueAverage μ n : Measure X))-
      (∫ x, f x ∂(plaqueAverage ν n : Measure X))) atTop (𝓝 0) := by
  have he (n : ℕ) : (∫ x, f x ∂(plaqueAverage μ n : Measure X))-
        (∫ x, f x ∂(plaqueAverage ν n : Measure X)) =
      ((1:ℝ)/(n+1))*∑ k ∈ Finset.range (n+1),
        ((∫ x, f x ∂(μ k : Measure X))-(∫ x, f x ∂(ν k : Measure X))) := by
    rw [plaqueAverage_integral,plaqueAverage_integral,←mul_sub,←Finset.sum_sub_distrib]
  simp_rw [he]
  have hh := h.cesaro.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,one_div] using hh

/-- If two probability measures share all but small finite
remainders, their bounded continuous observables agree in the
limit. The common parts need not be probability measures. -/
theorem common_part_integral_difference {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : ℕ→ProbabilityMeasure X)
    (p a b : ℕ→Measure X) (e : ℕ→ℝ)
    (hμ : ∀ n, (μ n : Measure X)=p n+a n) (hν : ∀ n, (ν n : Measure X)=p n+b n)
    (ha : ∀ n, a n Set.univ ≤ ENNReal.ofReal (e n)) (hb : ∀ n, b n Set.univ ≤ ENNReal.ofReal (e n))
    (he : Tendsto e atTop (𝓝 0)) (he₀ : ∀ n, 0 ≤ e n) (f : X →ᵇ ℝ) :
    Tendsto (fun n => (∫ x, f x ∂(μ n : Measure X))-
      (∫ x, f x ∂(ν n : Measure X))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a:=fun n => (2*‖f‖)*e n) (fun n => ?_) ?_
  · have hP : p n ≤ (μ n : Measure X) := hμ n ▸ Measure.le_add_right (le_rfl)
    have hA : a n ≤ (μ n : Measure X) := hμ n ▸ Measure.le_add_left (le_rfl)
    have hB : b n ≤ (ν n : Measure X) := hν n ▸ Measure.le_add_left (le_rfl)
    haveI : IsFiniteMeasure (p n) := isFiniteMeasure_of_le _ hP
    haveI : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ hA
    haveI : IsFiniteMeasure (b n) := isFiniteMeasure_of_le _ hB
    rw [hμ n,hν n,
      integral_add_measure (f.integrable (μ:=p n)) (f.integrable (μ:=a n)),
      integral_add_measure (f.integrable (μ:=p n)) (f.integrable (μ:=b n)),add_sub_add_left_eq_sub]
    have hBound (ω : Measure X) [IsFiniteMeasure ω] (hω : ω univ≤ENNReal.ofReal (e n)) :
        ‖∫ x, f x ∂ω‖≤‖f‖*e n := by
      have h1 := norm_integral_le_of_norm_le_const (μ:=ω) (ae_of_all _ f.norm_coe_le_norm)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
      rw [ENNReal.toReal_ofReal (he₀ n)] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg f))
    exact (norm_sub_le _ _).trans ((add_le_add (hBound _ (ha n)) (hBound _ (hb n))).trans_eq (by ring))
  · rw [←mul_zero (2*‖f‖)]
    exact tendsto_const_nhds.mul he

private theorem shift_sum_sub (u : ℕ→ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, u (k+1))-(∑ k ∈ Finset.range n, u k)=u n-u 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ]; linarith only [ih]

/-- The drift of a Cesàro law under the continuous shift is the
telescoping endpoint error, bounded by twice the observable norm
divided by the number of terms. -/
theorem plaqueAverage_shift_error {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : X→X) (hS : Continuous S) (μ : ℕ→ProbabilityMeasure X)
    (hShift : ∀ n, (μ n).map hS.measurable.aemeasurable=μ (n+1)) (f : X →ᵇ ℝ) :
    Tendsto (fun n => (∫ x, f x ∂((plaqueAverage μ n).map hS.measurable.aemeasurable : Measure X))-
      (∫ x, f x ∂(plaqueAverage μ n : Measure X))) atTop (𝓝 0) := by
  let u (n : ℕ) := ∫ x, f x ∂(μ n : Measure X)
  have heq (n : ℕ) :
      (∫ x, f x ∂((plaqueAverage μ n).map hS.measurable.aemeasurable : Measure X))-
      (∫ x, f x ∂(plaqueAverage μ n : Measure X)) =
      (1/((n:ℝ)+1))*(u (n+1)-u 0) := by
    rw [plaqueAverage_map μ hS.measurable,plaqueAverage_integral,plaqueAverage_integral]
    simp only [hShift,←mul_sub]
    exact congrArg (fun x => (1/((n:ℝ)+1))*x) (shift_sum_sub u (n+1))
  simp_rw [heq]
  refine squeeze_zero_norm (f:=fun n : ℕ => (1/((n:ℝ)+1))*(u (n+1)-u 0))
    (a:=fun n => (1/((n:ℝ)+1))*(2*‖f‖)) (fun n => ?_) ?_
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/((n:ℝ)+1))]
    have hU (k : ℕ) : ‖u k‖≤‖f‖ := by
      simpa only [probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ:=(μ k : Measure X)) (ae_of_all _ f.norm_coe_le_norm))
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (hU _) (hU _)).trans_eq (by ring))) (by positivity)
  · rw [←zero_mul (2*‖f‖)]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds

/-- An invariant limit survives when the averaged approximate
laws and the averaged exact orbit laws differ by a vanishing
amount on every bounded continuous observable. -/
theorem plaqueAverage_limit_invariant {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (S : X→X) (hS : Continuous S)
    (exactLaw approx : ℕ→ProbabilityMeasure X)
    (hShift : ∀ n, (exactLaw n).map hS.measurable.aemeasurable=exactLaw (n+1))
    (hErr : ∀ f : X →ᵇ ℝ, Tendsto
      (fun n => (∫ x, f x ∂(approx n : Measure X))-(∫ x, f x ∂(exactLaw n : Measure X))) atTop (𝓝 0))
    {φ : ℕ→ℕ} (hφ : Tendsto φ atTop atTop) {ν : ProbabilityMeasure X}
    (hν : Tendsto (fun n => plaqueAverage approx (φ n)) atTop (𝓝 ν)) :
    (ν : Measure X).map S = ν := by
  have hExact (f : X →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, f x ∂(plaqueAverage exactLaw (φ n) : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
    have h2 := (plaqueAverage_integral_difference_tendsTo_zero approx exactLaw f (hErr f)).comp hφ
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using h1.sub h2
  have hShift' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hExact) hS
  let ν' := ν.map hS.measurable.aemeasurable
  have he : ν'.toFiniteMeasure=ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hShift' f
    have h2 := (plaqueAverage_shift_error S hS exactLaw hShift f).comp hφ
    have h3 := h2.add (hExact f)
    simp only [Function.comp_def,sub_add_cancel,zero_add] at h3
    exact tendsto_nhds_unique h1 h3
  exact congrArg FiniteMeasure.toMeasure he

#print axioms plaqueAverage_map
#print axioms common_part_integral_difference
#print axioms plaqueAverage_shift_error
#print axioms plaqueAverage_limit_invariant

end
end BasinCrisis
