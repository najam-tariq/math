import NT.DynamicalSystems.BasinCrisis.NewtonAmbientReflection
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralReferenceJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function
open scoped Topology ComplexConjugate
noncomputable section

def gaugeCircleFrequency : ℂ := 2*(Real.pi:ℂ)

def referenceGaugeD (m : ℝ) (ν : ℂ) : ℂ :=
  ((m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1)^2 +
    ((m:ℂ)*Complex.sin (gaugeCircleFrequency*ν))^2

/-- The bounded fast-to-phase change of frame is solved at the
expanding multiplier, not by dividing by the rotation small divisor. -/
def referenceGaugeSlope (m δ : ℝ) (ν θ : ℂ) : ℂ :=
  let c := (m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1
  let d := (m:ℂ)*Complex.sin (gaugeCircleFrequency*ν)
  (δ:ℂ)*((c+2*d)*Complex.sin (gaugeCircleFrequency*θ) +
    (2*c-d)*Complex.cos (gaugeCircleFrequency*θ))/referenceGaugeD m ν

theorem referenceGaugeD_eq (m : ℝ) (ν : ℂ) :
    referenceGaugeD m ν=(m:ℂ)^2+1-2*(m:ℂ)*Complex.cos (gaugeCircleFrequency*ν) := by
  unfold referenceGaugeD
  have h := Complex.sin_sq_add_cos_sq (gaugeCircleFrequency*ν)
  linear_combination (m:ℂ)^2 * h

theorem referenceGaugeD_real_ne_zero {m : ℝ} (hm : 1 < m) (ν : ℝ) :
    referenceGaugeD m (ν:ℂ)≠0 := by
  rw [referenceGaugeD_eq]
  have hc : Real.cos (2*Real.pi*ν)≤1 := Real.cos_le_one _
  have hh : 0 < m^2+1-2*m*Real.cos (2*Real.pi*ν) := by
    have hm₀ : 0 < m := zero_lt_one.trans hm
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hm.ne'),
      mul_nonneg hm₀.le (sub_nonneg.mpr hc)]
  have he : ((m^2+1-2*m*Real.cos (2*Real.pi*ν):ℝ):ℂ)=
      (m:ℂ)^2+1-2*(m:ℂ)*Complex.cos (gaugeCircleFrequency*(ν:ℂ)) := by
    push_cast
    rfl
  rw [←he]
  exact Complex.ofReal_ne_zero.mpr hh.ne'

theorem referenceGaugeSlope_deck (m δ : ℝ) (ν θ : ℂ) :
    referenceGaugeSlope m δ ν (θ+1)=referenceGaugeSlope m δ ν θ := by
  unfold referenceGaugeSlope
  rw [show gaugeCircleFrequency*(θ+1)=gaugeCircleFrequency*θ+2*(Real.pi:ℂ) by
    unfold gaugeCircleFrequency; ring,Complex.sin_add_two_pi,Complex.cos_add_two_pi]

theorem referenceGaugeSlope_parameter_deck (m δ : ℝ) (ν θ : ℂ) :
    referenceGaugeSlope m δ (ν+1) θ=referenceGaugeSlope m δ ν θ := by
  unfold referenceGaugeSlope referenceGaugeD
  rw [show gaugeCircleFrequency*(ν+1)=gaugeCircleFrequency*ν+2*(Real.pi:ℂ) by
    unfold gaugeCircleFrequency; ring,Complex.sin_add_two_pi,Complex.cos_add_two_pi]

/-- Exact transport of the fast shear. The denominator is
nonzero for real angular parameters and expanding degree. -/
theorem referenceGaugeSlope_equation (m δ : ℝ) (ν θ : ℂ) (hD : referenceGaugeD m ν≠0) :
    (m:ℂ)*referenceGaugeSlope m δ ν (θ+ν)-referenceGaugeSlope m δ ν θ =
      complexReferenceShear δ θ := by
  have he : complexReferenceShear δ θ =
      (δ:ℂ)*(Complex.sin (gaugeCircleFrequency*θ)+2*Complex.cos (gaugeCircleFrequency*θ)) := rfl
  rw [he]
  unfold referenceGaugeSlope
  rw [mul_add,Complex.sin_add,Complex.cos_add]
  field_simp [hD]
  unfold referenceGaugeD
  ring

private def gaugePhase : NewtonParameterizedState →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))
private def gaugeFast : NewtonParameterizedState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))
private def gaugeNu : NewtonParameterizedState →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ))

set_option maxHeartbeats 1000000 in
private theorem gaugeSlope_eval_analyticAt (m δ : ℝ) {p : NewtonParameterizedState}
    (hD : referenceGaugeD m p.2.2≠0) :
    AnalyticAt ℂ (fun q => referenceGaugeSlope m δ q.2.2 q.1.1) p := by
  let ω := gaugeCircleFrequency
  have hθ : AnalyticAt ℂ (fun q => ω*gaugePhase q) p :=
    analyticAt_const.mul (gaugePhase.analyticAt _)
  have hν : AnalyticAt ℂ (fun q => ω*gaugeNu q) p :=
    analyticAt_const.mul (gaugeNu.analyticAt _)
  have hsθ := (Complex.analyticOnNhd_sin (s:=univ) _ (mem_univ _)).comp hθ
  have hcθ := (Complex.analyticOnNhd_cos (s:=univ) _ (mem_univ _)).comp hθ
  have hsν := (Complex.analyticOnNhd_sin (s:=univ) _ (mem_univ _)).comp hν
  have hcν := (Complex.analyticOnNhd_cos (s:=univ) _ (mem_univ _)).comp hν
  have hc : AnalyticAt ℂ (fun q => (m:ℂ)*Complex.cos (ω*gaugeNu q)-1) p :=
    (analyticAt_const.mul hcν).sub analyticAt_const
  have hd : AnalyticAt ℂ (fun q => (m:ℂ)*Complex.sin (ω*gaugeNu q)) p :=
    analyticAt_const.mul hsν
  have hDen := (hc.pow 2).add (hd.pow 2)
  exact (analyticAt_const.mul (((hc.add (analyticAt_const.mul hd)).mul hsθ).add
    (((analyticAt_const.mul hc).sub hd).mul hcθ))).div hDen hD

def gaugeFastProfile (x : ℂ) : ℂ :=
  Complex.sin (gaugeCircleFrequency*x)/gaugeCircleFrequency

private theorem gaugeCircleFrequency_ne_zero : gaugeCircleFrequency≠0 := by
  unfold gaugeCircleFrequency
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')

private theorem gaugeFastProfile_hasDerivAt_zero : HasDerivAt gaugeFastProfile 1 0 := by
  have hl : HasDerivAt (fun x : ℂ => gaugeCircleFrequency*x) gaugeCircleFrequency 0 := by
    simpa only [mul_one] using (hasDerivAt_id 0).const_mul gaugeCircleFrequency
  have hh := ((Complex.hasDerivAt_sin (gaugeCircleFrequency*0)).comp 0 hl).div_const gaugeCircleFrequency
  simpa only [gaugeFastProfile,mul_zero,Complex.cos_zero,one_mul,
    div_self gaugeCircleFrequency_ne_zero,Function.comp_apply] using hh

/-- A deck-equivariant nonlinear chart that realizes the desired
shear on the vertical line. It fixes the two parameters and the
whole zero-fast sheet. -/
def complexReferenceGauge (m δ : ℝ) (p : NewtonParameterizedState) : NewtonParameterizedState :=
  p + (referenceGaugeSlope m δ p.2.2 p.1.1*gaugeFastProfile p.1.2.1) • newtonAmbientDeck

def referenceGaugeLinear (κ : ℂ) : NewtonParameterizedState →L[ℂ] NewtonParameterizedState :=
  ContinuousLinearMap.id ℂ _ + gaugeFast.smulRight (κ • newtonAmbientDeck)

theorem complexReferenceGauge_axis (m δ : ℝ) (θ z μ ν : ℂ) :
    complexReferenceGauge m δ ((θ,0,z),μ,ν)=((θ,0,z),μ,ν) := by
  simp [complexReferenceGauge,gaugeFastProfile]

theorem complexReferenceGauge_deck (m δ : ℝ) (p : NewtonParameterizedState) :
    complexReferenceGauge m δ (p+newtonAmbientDeck) =
      complexReferenceGauge m δ p+newtonAmbientDeck := by
  unfold complexReferenceGauge
  have he : referenceGaugeSlope m δ (p+newtonAmbientDeck).2.2 (p+newtonAmbientDeck).1.1 =
      referenceGaugeSlope m δ p.2.2 p.1.1 := by
    simpa [newtonAmbientDeck,newtonTangentUnit] using referenceGaugeSlope_deck m δ p.2.2 p.1.1
  rw [he,show (p+newtonAmbientDeck).1.2.1=p.1.2.1 by simp [newtonAmbientDeck,newtonTangentUnit]]
  abel

theorem complexReferenceGauge_analyticAt (m δ : ℝ) {p : NewtonParameterizedState}
    (hD : referenceGaugeD m p.2.2≠0) :
    AnalyticAt ℂ (complexReferenceGauge m δ) p := by
  have hlin := (analyticAt_const (v:=gaugeCircleFrequency)).mul (gaugeFast.analyticAt p)
  have hsin := (Complex.analyticOnNhd_sin (s:=univ) _ (mem_univ _)).comp hlin
  have hp : AnalyticAt ℂ (fun q => gaugeFastProfile (gaugeFast q)) p :=
    hsin.div analyticAt_const gaugeCircleFrequency_ne_zero
  have hh := ((gaugeSlope_eval_analyticAt m δ hD).mul hp).smul
    (analyticAt_const (v:=newtonAmbientDeck))
  unfold complexReferenceGauge
  exact analyticAt_id.add hh

theorem complexReferenceGauge_axis_hasFDerivAt (m δ : ℝ) (θ z μ ν : ℂ)
    (hD : referenceGaugeD m ν≠0) :
    HasFDerivAt (complexReferenceGauge m δ) (referenceGaugeLinear (referenceGaugeSlope m δ ν θ))
      (((θ,0,z),μ,ν):NewtonParameterizedState) := by
  let p : NewtonParameterizedState := ((θ,0,z),μ,ν)
  let κ (q : NewtonParameterizedState) := referenceGaugeSlope m δ q.2.2 q.1.1
  have hκ : HasFDerivAt κ (fderiv ℂ κ p) p :=
    (gaugeSlope_eval_analyticAt m δ (p:=p) hD).differentiableAt.hasFDerivAt
  have hz : gaugeFast p=0 := rfl
  have hψ : HasFDerivAt (fun q => gaugeFastProfile (gaugeFast q)) gaugeFast p := by
    have h₀ : HasDerivAt gaugeFastProfile 1 (gaugeFast p) := hz.symm ▸ gaugeFastProfile_hasDerivAt_zero
    have h := h₀.hasFDerivAt.comp p gaugeFast.hasFDerivAt
    have hI : ContinuousLinearMap.toSpanSingleton ℂ (1:ℂ)=ContinuousLinearMap.id ℂ ℂ := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    simpa only [hI,ContinuousLinearMap.id_comp] using h
  have hψ₀ : gaugeFastProfile (gaugeFast p)=0 := by simp [hz,gaugeFastProfile]
  have hprod : HasFDerivAt (fun q => κ q*gaugeFastProfile (gaugeFast q))
      ((κ p) • gaugeFast) p := by
    have hh := hκ.mul hψ
    rw [hψ₀] at hh
    have hzCLM : (0:ℂ) • fderiv ℂ κ p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change 0*(fderiv ℂ κ p) v=0
      exact zero_mul _
    rw [hzCLM,add_zero] at hh
    exact hh
  have h := (hasFDerivAt_id p).add (hprod.smul_const newtonAmbientDeck)
  have he : (ContinuousLinearMap.id ℂ NewtonParameterizedState +
      (κ p • gaugeFast).smulRight newtonAmbientDeck) =
      referenceGaugeLinear (referenceGaugeSlope m δ ν θ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [referenceGaugeLinear,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply]
    change v+((κ p*gaugeFast v) • newtonAmbientDeck) =
      v+(gaugeFast v • (κ p • newtonAmbientDeck))
    rw [smul_smul,mul_comm (κ p)]
  rw [he] at h
  exact h

def complexAugmentedReference (m δ ε η : ℝ) (p : NewtonParameterizedState) :
    NewtonParameterizedState := (complexLiteralReference m δ ε η p,p.2)

def complexAugmentedAxisJet (m δ ε : ℝ) (θ z : ℂ) :
    NewtonParameterizedState →L[ℂ] NewtonParameterizedState :=
  (complexReferenceAxisJet m δ ε θ z).prod (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ))

theorem complexAugmentedReference_axis_hasFDerivAt (m δ ε η : ℝ) (θ z μ ν : ℂ) :
    HasFDerivAt (complexAugmentedReference m δ ε η) (complexAugmentedAxisJet m δ ε θ z)
      (((θ,0,z),μ,ν):NewtonParameterizedState) :=
  (complexLiteralReference_axis_deriv m δ ε η θ z μ ν).prodMk
    (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)).hasFDerivAt

theorem referenceGaugeLinear_apply (κ : ℂ) (p : NewtonParameterizedState) :
    referenceGaugeLinear κ p = ((p.1.1+κ*p.1.2.1,p.1.2.1,p.1.2.2),p.2.1,p.2.2) := by
  rcases p with ⟨⟨θ,x,z⟩,μ,ν⟩
  simp [referenceGaugeLinear,gaugeFast,newtonAmbientDeck,newtonTangentUnit,
    Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,mul_comm x]

theorem complexAugmentedAxisJet_apply (m δ ε : ℝ) (θ z : ℂ) (p : NewtonParameterizedState) :
    complexAugmentedAxisJet m δ ε θ z p =
      ((p.1.1+p.2.2+complexReferenceShear δ θ*p.1.2.1,(m:ℂ)*p.1.2.1,
        (1-(ε:ℂ)*complexReferenceRadialDerivative z)*p.1.2.2-(ε:ℂ)*p.2.1),p.2.1,p.2.2) := by
  rfl

/-- After transport by the shear chart's derivative, the entire
vertical-axis jet is the zero-shear reference jet. In particular,
the angular and radial physical parameters remain passive. -/
theorem complexReferenceGauge_axis_intertwines (m δ ε : ℝ) (ν θ z : ℂ)
    (hD : referenceGaugeD m ν≠0) :
    (complexAugmentedAxisJet m δ ε θ z).comp (referenceGaugeLinear (referenceGaugeSlope m δ ν θ)) =
      (referenceGaugeLinear (referenceGaugeSlope m δ ν (θ+ν))).comp
        (complexAugmentedAxisJet m 0 ε θ z) := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,referenceGaugeLinear_apply,complexAugmentedAxisJet_apply]
  apply Prod.ext
  · apply Prod.ext
    · have he := eq_add_of_sub_eq (referenceGaugeSlope_equation m δ ν θ hD)
      have hm' := congrArg (· * p.1.2.1) ((mul_comm (referenceGaugeSlope m δ ν (θ+ν)) (m:ℂ)).trans he)
      change referenceGaugeSlope m δ ν (θ+ν)*(m:ℂ)*p.1.2.1 =
        (complexReferenceShear δ θ+referenceGaugeSlope m δ ν θ)*p.1.2.1 at hm'
      have h0 : complexReferenceShear 0 θ=0 := by simp [complexReferenceShear]
      dsimp only
      rw [←mul_assoc,hm',h0]
      ring
    · rfl
  · rfl

#print axioms referenceGaugeD_real_ne_zero
#print axioms referenceGaugeSlope_equation
#print axioms complexReferenceGauge_axis_hasFDerivAt
#print axioms complexReferenceGauge_axis_intertwines

end
end CoupledNewtonData
end BasinCrisis
