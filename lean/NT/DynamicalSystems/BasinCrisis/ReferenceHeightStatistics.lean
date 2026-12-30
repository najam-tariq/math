import NT.DynamicalSystems.BasinCrisis.ReferenceStatistics
import NT.DynamicalSystems.BasinCrisis.ReferenceTrap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace BasinCrisis

open Set Function Real MeasureTheory
open scoped Topology

noncomputable section

theorem radial_hasDerivAt (z : ℝ) :
    HasDerivAt radial (2*(sin z*sin (z+1)+(1-cos z)*cos (z+1))/sin 1) z := by
  have h₁ := (Real.hasDerivAt_cos z).const_sub 1
  have h₂ := (Real.hasDerivAt_sin (z+1)).comp z ((hasDerivAt_id z).add_const 1)
  convert ((h₁.mul h₂).const_mul 2).div_const (sin 1) using 1
  · funext x
    simp only [radial,id_eq,comp_def,Pi.mul_apply]
    ring
  · simp only [id_eq,comp_def,mul_one,neg_neg]

theorem radial_deriv_lower_on_upper {z : ℝ} (hz : z∈Icc (0:ℝ) highTop) :
    z ≤ deriv radial z := by
  have h₀ : 0 ≤ z := hz.1
  have h₁ : z ≤ 1/4 := hz.2
  have hs : z/2 ≤ sin z := by
    rcases h₀.eq_or_lt with he|hp
    · simp [←he]
    · have ht := sin_gt_sub_cube hp (by linarith)
      have hsq : z*z ≤ z := by simpa using mul_le_mul_of_nonneg_right (show z ≤ 1 by linarith) h₀
      have hc : z*z*z ≤ z := (mul_le_mul_of_nonneg_right hsq h₀).trans hsq
      nlinarith only [ht,hc,h₀]
  have hS : sin 1 ≤ sin (z+1) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_gt_three])
      (by linarith only [h₁,pi_gt_three]) (by linarith)
  have hC : 0 ≤ cos (z+1) := cos_nonneg_of_mem_Icc
    ⟨by linarith only [h₀,pi_gt_three],by linarith only [h₁,pi_gt_three]⟩
  have hT := mul_le_mul hs hS sin_one_pos.le (by linarith only [hs,h₀])
  have hN := mul_nonneg (sub_nonneg.mpr (cos_le_one z)) hC
  rw [(radial_hasDerivAt z).deriv,le_div_iff₀ sin_one_pos]
  linarith only [hT,hN]

theorem heightDerivative_on_upper {z ε B : ℝ} (hε : 0 ≤ ε) (hεB : ε*B < 1)
    (hB : ∀ w∈Icc (-2:ℝ) 2, |deriv radial w| ≤ B) (hz : z∈Icc (0:ℝ) highTop) :
    0 < 1-ε*deriv radial z ∧ log (1-ε*deriv radial z) ≤ -ε*z := by
  have hz' : z∈Icc (-2:ℝ) 2 := ⟨by linarith only [hz.1],hz.2.trans (by norm_num)⟩
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB z hz')) hε
  have hp : 0 < 1-ε*deriv radial z := by linarith only [h,hεB]
  have hl := log_le_sub_one_of_pos hp
  have hZ := mul_le_mul_of_nonneg_left (radial_deriv_lower_on_upper hz) hε
  exact ⟨hp,by linarith only [hl,hZ]⟩

/-- The same trapping window may be chosen with strict positivity
of the normal derivative on the whole physical band. -/
theorem exists_good_parameters_with_derivative_margin :
    ∃ ε η ρ B : ℝ, GoodParameters ε η ρ ∧ ε*B < 1 ∧
      ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B := by
  obtain ⟨e,η,ρ,P⟩ := exists_good_parameters
  obtain ⟨B,hB,hder⟩ := radial_derivative_bound
  let ε := 1/(2*(B+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεB : ε*B < 1 := by
    dsimp [ε]
    rw [one_div,mul_comm,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith only [hB]
  exact ⟨ε,η,ρ,B,⟨hε,P.positive_forcing,P.positive_window,
    fun x μ => height_strict_mono hε.le hεB hder η μ x,
    P.below_physical,P.below_low,P.low_inward,P.high_inward,P.physical_inward⟩,hεB,hder⟩

theorem forcing_circle_mean (η : ℝ) : (∫ x : Circle, forcing η x)=η := by
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  rw [←AddCircle.intervalIntegral_preimage (1:ℝ) 0 (forcing η),zero_add]
  have he (x : ℝ) : forcing η (x:Circle)= η*(1-waveCos 1 x) := by
    unfold forcing waveCos frequency
    rw [cos1_coe_all]
    simp only [Int.cast_one,one_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((waveCos_continuous 1).intervalIntegrable _ _),
    integral_waveCos (show (1:ℤ)≠0 by norm_num),intervalIntegral.integral_const]
  norm_num

private theorem integrable_of_ae_on_compact {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {m : Measure α} [IsFiniteMeasure m]
    {K : Set α} (hK : IsCompact K) (hm : ∀ᵐ s ∂m, s∈K) {f : α→ℝ}
    (hF : Measurable f) (hCont : ContinuousOn f K) : Integrable f m := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hCont
  exact Integrable.of_bound hF.aestronglyMeasurable C (hm.mono hC)

/-- An invariant reference probability on the upper band with
Lebesgue horizontal marginal has strictly negative mean logarithm
of the height derivative. No independence of height is required. -/
theorem reference_height_log_mean {k : ℕ} {δ ν ε η μ ρ B : ℝ} (P : GoodParameters ε η ρ)
    (hμ : μ ≤ 0) (hεB : ε*B < 1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B)
    (m : Measure State) [IsProbabilityMeasure m]
    (hm : ∀ᵐ s ∂m, s∈upperBand)
    (hInv : MeasurePreserving (reference k δ ν ε η μ) m m)
    (hHorizontal : MeasurePreserving (Prod.fst : State→Circle) m volume) :
    ε*η ≤ (∫ s, s.2.2 ∂m) ∧
    (∫ s, log (1-ε*deriv radial s.2.2) ∂m) ≤ -(ε^2*η) := by
  let H : State→ℝ := fun s => s.2.2
  let Q : State→ℝ := fun s => forcing η s.1
  let K := upperBand
  let F := reference k δ ν ε η μ
  have hK : IsCompact K := slab_compact _ _
  have hH : Continuous H := continuous_snd.comp continuous_snd
  have hHint := integrable_of_ae_on_compact hK hm hH.measurable hH.continuousOn
  have hFc := hInv.integrable_comp_of_integrable (g:=H) hHint
  have hQ : Continuous Q := (forcing_continuous η).comp continuous_fst
  have hQint := integrable_of_ae_on_compact hK hm hQ.measurable hQ.continuousOn
  have hAvg : (∫ s, Q s ∂m)=η := by
    have hMap := integral_map (μ:=m) hHorizontal.measurable.aemeasurable
      (f:=forcing η) (forcing_continuous η).aestronglyMeasurable
    rw [hHorizontal.map_eq,forcing_circle_mean] at hMap
    exact hMap.symm
  have hInvAvg : (∫ s, H (F s) ∂m)=(∫ s, H s ∂m) := by
    have hMap := integral_map (μ:=m) hInv.measurable.aemeasurable (f:=H) hH.aestronglyMeasurable
    rw [hInv.map_eq] at hMap
    exact hMap.symm
  have hLower : ∀ᵐ s ∂m, ε*Q s ≤ H (F s) := hm.mono (fun {s} hs => by
    change s.2.2∈Icc 0 highTop at hs
    have hM := (P.increasing s.1 0).monotoneOn (by norm_num : (0:ℝ)∈Icc (-2:ℝ) 2)
      ⟨by linarith only [hs.1],hs.2.trans (by norm_num)⟩ hs.1
    have hU : 0 ≤ s.2.2-ε*radial s.2.2 := by
      simp only [realHeight,radial_zero,mul_zero,sub_zero] at hM
      linarith only [hM]
    change ε*forcing η s.1 ≤ s.2.2-ε*radial s.2.2+ε*(forcing η s.1-μ)
    have hc := mul_nonneg P.positive_step.le (neg_nonneg.mpr hμ)
    linarith only [hU,hc])
  have hHeight := integral_mono_ae (hQint.const_mul ε) hFc hLower
  change (∫ s, ε*Q s ∂m) ≤ (∫ s, H (F s) ∂m) at hHeight
  rw [integral_const_mul,hAvg,hInvAvg] at hHeight
  refine ⟨hHeight,?_⟩
  let D : State→ℝ := fun s => 1-ε*deriv radial (H s)
  have hD : Continuous D := continuous_const.sub (continuous_const.mul
    (((radial_contDiff 1).continuous_deriv (by norm_num)).comp hH))
  have hPos (s : State) (hs : s∈K) : 0 < D s :=
    (heightDerivative_on_upper P.positive_step.le hεB hB hs).1
  have hLf : Measurable (fun s => log (D s)) := Real.measurable_log.comp hD.measurable
  have hLc : ContinuousOn (fun s => log (D s)) K :=
    hD.continuousOn.log (fun s hs => (hPos s hs).ne')
  have hLint := integrable_of_ae_on_compact hK hm hLf hLc
  have hDle : ∀ᵐ s ∂m, log (D s) ≤ (-ε)*H s := hm.mono fun {s} hs =>
    (heightDerivative_on_upper P.positive_step.le hεB hB hs).2
  have hv := integral_mono_ae hLint (hHint.const_mul (-ε)) hDle
  rw [integral_const_mul] at hv
  have hp := mul_le_mul_of_nonpos_left hHeight (neg_nonpos.mpr P.positive_step.le)
  exact hv.trans (hp.trans_eq (by ring))

#print axioms radial_hasDerivAt
#print axioms radial_deriv_lower_on_upper
#print axioms exists_good_parameters_with_derivative_margin
#print axioms forcing_circle_mean
#print axioms reference_height_log_mean

end
end BasinCrisis
