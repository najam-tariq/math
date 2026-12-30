import NT.MetricGeometry.SparseBranches.HorizontalDerivativeField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Interval
namespace SparseBranching
noncomputable section

lemma lipschitz_real_mul_left (a : ℝ) : LipschitzWith ‖a‖₊ (fun x : ℝ => a*x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,coe_nnnorm,Real.norm_eq_abs]

lemma lipschitz_real_difference {X : Type*} [MetricSpace X] {f g : X→ℝ} {K J : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith J g) :
    LipschitzWith (K+J) (fun x => f x-g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := hf.dist_le_mul x y
  have h₂ := hg.dist_le_mul x y
  rw [Real.dist_eq] at h₁ h₂ ⊢
  rw [NNReal.coe_add,add_mul]
  have he : f x-g x-(f y-g y)=(f x-f y)+(g y-g x) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ (by rwa [abs_sub_comm]))

def slopeResidual (f : TowerLimit→ℝ) (a : ℝ) : TowerLimit→ℝ :=
  fun p => f p-a*limitBase p

theorem slopeResidual_lipschitz {f : TowerLimit→ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (a : ℝ) : LipschitzWith (K+‖a‖₊) (slopeResidual f a) := by
  have h := lipschitz_real_difference hf ((lipschitz_real_mul_left a).comp limitBase_lipschitz)
  simpa only [mul_one] using h

lemma edist_le_integral_abs_deriv {F : ℝ→ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (x y : ℝ) :
    edist (F x) (F y)≤∫⁻ t in uIcc x y, ENNReal.ofReal |deriv F t| := by
  have ha : AbsolutelyContinuousOnInterval F x y :=
    hF.lipschitzOnWith.absolutelyContinuousOnInterval
  have hni := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ:=(volume : Measure ℝ)) (f:=deriv F) (a:=x) (b:=y)
  rw [ha.integral_deriv_eq_sub,Real.norm_eq_abs,abs_sub_comm] at hni
  have HB := ENNReal.ofReal_le_ofReal hni
  rw [ofReal_integral_norm_eq_lintegral_enorm (intervalIntegrable_iff.mp ha.intervalIntegrable_deriv)] at HB
  rw [edist_dist,Real.dist_eq]
  refine HB.trans ?_
  have he (z : ℝ) : ‖deriv F z‖ₑ=ENNReal.ofReal |deriv F z| := by
    rw [← Real.norm_eq_abs,ofReal_norm_eq_enorm]
  simp only [he]
  exact lintegral_mono_set uIoc_subset_uIcc

theorem residual_horizontal_derivative_ae {f : TowerLimit→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (a : ℝ) (b : BitStream) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)),
      deriv (fun s => f (horizontalCurve b s)-a*s) t =
        baseSlopeField f K (horizontalCurve b t)-a := by
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  have hbad : ∀ᵐ t ∂(volume : Measure ℝ), t∉gluingCoordinates := by
    rw [ae_iff]
    simpa using gluingCoordinates_null
  filter_upwards [horizontalCurve_ae_derivative hf b,hbad] with t ht htg ht01
  obtain ⟨v,hv⟩ := ht
  let x : RealPosition := ⟨t,ht01⟩
  have hx : x.val∉gluingCoordinates := htg
  have hv' : HasDerivAt (f ∘ horizontalCurve b) v x.val := hv
  have hfield := baseSlopeField_horizontal_of_deriv hf hx hv'
  have hlin : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hder : HasDerivAt (fun s : ℝ => f (horizontalCurve b s)-a*s) (v-a) t :=
    hv.sub hlin
  rw [hder.deriv]
  change v-a=baseSlopeField f K (horizontalCurve b x.val)-a
  rw [horizontalCurve_at,hfield]

/-- The absolute residual derivative is a horizontal control for
the full-space residual. The fundamental theorem is applied on
each sheet, where the field agrees almost everywhere with the
ordinary derivative for that sheet. -/
theorem residual_horizontalControl {f : TowerLimit→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (a : ℝ) :
    IsHorizontalUpperControl (slopeResidual f a)
      (fun p => ENNReal.ofReal |baseSlopeField f K p-a|) := by
  refine ⟨ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((baseSlopeField_measurable hf.continuous K).sub measurable_const)),
    ?_⟩
  intro b x y
  let F := fun t : ℝ => f (horizontalCurve b t)-a*t
  have hF := lipschitz_real_difference (hf.comp (horizontalCurve_lipschitz b))
    (lipschitz_real_mul_left a)
  have hx : F x.val=slopeResidual f a (horizontalSheet b x) := by
    dsimp only [F,slopeResidual]
    rw [horizontalCurve_at,horizontalSheet_base]
  have hy : F y.val=slopeResidual f a (horizontalSheet b y) := by
    dsimp only [F,slopeResidual]
    rw [horizontalCurve_at,horizontalSheet_base]
  rw [← hx,← hy]
  refine (edist_le_integral_abs_deriv hF x.val y.val).trans_eq ?_
  apply lintegral_congr_ae
  have hsub : uIcc x.val y.val⊆Icc (0:ℝ) 1 := uIcc_subset_Icc x.property y.property
  have he := (residual_horizontal_derivative_ae hf a b).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl : (volume : Measure ℝ).restrict _≤_))
  filter_upwards [he] with t ht
  change ENNReal.ofReal |deriv F t|=_
  rw [show deriv F t=baseSlopeField f K (horizontalCurve b t)-a from ht]

#print axioms residual_horizontalControl

end
end SparseBranching
