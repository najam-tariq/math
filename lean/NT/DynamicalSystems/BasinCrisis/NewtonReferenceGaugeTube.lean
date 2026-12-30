import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticPhaseTubeInverse
import NT.DynamicalSystems.BasinCrisis.NewtonPeriodicBounds
import Mathlib.Analysis.Convex.Basic

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

def referenceGaugeSineCoeff (m δ : ℝ) (ν : ℂ) : ℂ :=
  (δ:ℂ)*(((m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1)+2*(m:ℂ)*Complex.sin (gaugeCircleFrequency*ν))/
    referenceGaugeD m ν

def referenceGaugeCosCoeff (m δ : ℝ) (ν : ℂ) : ℂ :=
  (δ:ℂ)*(2*((m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1)-(m:ℂ)*Complex.sin (gaugeCircleFrequency*ν))/
    referenceGaugeD m ν

theorem referenceGaugeSlope_split (m δ : ℝ) (ν θ : ℂ) :
    referenceGaugeSlope m δ ν θ =
      referenceGaugeSineCoeff m δ ν*Complex.sin (gaugeCircleFrequency*θ) +
        referenceGaugeCosCoeff m δ ν*Complex.cos (gaugeCircleFrequency*θ) := by
  unfold referenceGaugeSlope referenceGaugeSineCoeff referenceGaugeCosCoeff
  simp only [div_eq_mul_inv]
  ring

private theorem referenceGaugeSineCos_continuousOn (m δ : ℝ) :
    ContinuousOn (fun ν => (referenceGaugeSineCoeff m δ ν,referenceGaugeCosCoeff m δ ν))
      {ν | referenceGaugeD m ν ≠ 0} := by
  have hD : Continuous (referenceGaugeD m) := by unfold referenceGaugeD; fun_prop
  refine ContinuousOn.prodMk ?_ ?_
  · unfold referenceGaugeSineCoeff
    exact (show Continuous (fun ν : ℂ =>
      (δ:ℂ)*(((m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1)+2*(m:ℂ)*Complex.sin (gaugeCircleFrequency*ν)))
      by fun_prop).continuousOn.div hD.continuousOn (by intro ν hν; exact hν)
  · unfold referenceGaugeCosCoeff
    exact (show Continuous (fun ν : ℂ =>
      (δ:ℂ)*(2*((m:ℂ)*Complex.cos (gaugeCircleFrequency*ν)-1)-(m:ℂ)*Complex.sin (gaugeCircleFrequency*ν)))
      by fun_prop).continuousOn.div hD.continuousOn (by intro ν hν; exact hν)

private theorem referenceGauge_open_coeff_window {m : ℝ} (hm : 1 < m) (δ : ℝ)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ V : Set ℂ, ∃ C > 0,
      IsOpen V ∧ (fun t : ℝ => (t:ℂ)) '' S ⊆ V ∧ ∀ ν ∈ V,
        referenceGaugeD m ν ≠ 0 ∧
          ‖referenceGaugeSineCoeff m δ ν‖ ≤ C ∧ ‖referenceGaugeCosCoeff m δ ν‖ ≤ C := by
  let A : Set ℂ := {ν | referenceGaugeD m ν ≠ 0}
  let J : Set ℂ := (fun t : ℝ => (t:ℂ)) '' S
  let F (ν : ℂ) := (referenceGaugeSineCoeff m δ ν,referenceGaugeCosCoeff m δ ν)
  have hA : IsOpen A := isOpen_ne_fun (by unfold referenceGaugeD; fun_prop) continuous_const
  have hJ : IsCompact J := hS.image Complex.continuous_ofReal
  have hJA : J ⊆ A := by
    rintro _ ⟨t,_,rfl⟩
    exact referenceGaugeD_real_ne_zero hm t
  have hF := referenceGaugeSineCos_continuousOn m δ
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn (hF.mono hJA)
  let C' := max C 0+1
  let V := A ∩ {ν | ‖F ν‖ < C'}
  have hCC : C < C' := (le_max_left _ _).trans_lt (lt_add_one _)
  have hC' : 0 < C' := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hV : IsOpen V := hF.norm.isOpen_inter_preimage hA isOpen_Iio
  exact ⟨V,C',hC',hV,fun _ hy => ⟨hJA hy,(hC _ hy).trans_lt hCC⟩,fun ν hν =>
    ⟨hν.1,((norm_fst_le (F ν)).trans hν.2.le),((norm_snd_le (F ν)).trans hν.2.le)⟩⟩

private theorem gaugeCircleTrig_bounded (W : ℝ) :
    ∃ K > 0, ∀ θ ∈ fourierStrip W,
      ‖Complex.sin (gaugeCircleFrequency*θ)‖ ≤ K ∧ ‖Complex.cos (gaugeCircleFrequency*θ)‖ ≤ K := by
  let f (θ : ℂ) := (Complex.sin (gaugeCircleFrequency*θ),Complex.cos (gaugeCircleFrequency*θ))
  have hf : Continuous f := by unfold f; fun_prop
  have hp (θ : ℂ) (_ : θ∈fourierStrip (W+1)) : f (θ+1)=f θ := by
    unfold f
    rw [show gaugeCircleFrequency*(θ+1)=gaugeCircleFrequency*θ+2*(Real.pi:ℂ) by unfold gaugeCircleFrequency; ring,
      Complex.sin_add_two_pi,Complex.cos_add_two_pi]
  obtain ⟨K,hK,hK'⟩ := periodic_substrip_norm_bound (show W<W+1 by linarith) hf.continuousOn hp
  refine ⟨K+1,by linarith,fun θ hθ => ?_⟩
  have h := (hK' θ hθ.le).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨(norm_fst_le (f θ)).trans h,(norm_snd_le (f θ)).trans h⟩

private theorem referenceGaugeSlope_phase_hasDerivAt (m δ : ℝ) (ν θ : ℂ) :
    HasDerivAt (referenceGaugeSlope m δ ν)
      (referenceGaugeSineCoeff m δ ν*(Complex.cos (gaugeCircleFrequency*θ)*gaugeCircleFrequency) +
      referenceGaugeCosCoeff m δ ν*(-Complex.sin (gaugeCircleFrequency*θ)*gaugeCircleFrequency)) θ := by
  have ht : HasDerivAt (fun z : ℂ => gaugeCircleFrequency*z) gaugeCircleFrequency θ := by
    simpa using (hasDerivAt_id θ).const_mul gaugeCircleFrequency
  have hs := (Complex.hasDerivAt_sin _).comp θ ht
  have hc := (Complex.hasDerivAt_cos _).comp θ ht
  have h := (hs.const_mul (referenceGaugeSineCoeff m δ ν)).add
    (hc.const_mul (referenceGaugeCosCoeff m δ ν))
  have he : referenceGaugeSlope m δ ν = fun z =>
      referenceGaugeSineCoeff m δ ν*Complex.sin (gaugeCircleFrequency*z) +
        referenceGaugeCosCoeff m δ ν*Complex.cos (gaugeCircleFrequency*z) :=
    funext (referenceGaugeSlope_split m δ ν)
  rw [he]
  exact h

def referenceGaugeTube (W r : ℝ) (V : Set ℂ) : Set NewtonParameterizedState :=
  {p | p.1.1∈fourierStrip W ∧ ‖p.1.2.1‖<r ∧ p.2.2∈V}

private theorem fourierStrip_convex_real (W : ℝ) : Convex ℝ (fourierStrip W) := by
  have he : fourierStrip W=Complex.imCLM ⁻¹' Ioo (-W) W := by
    ext z
    change |z.im| < W ↔ -W < z.im ∧ z.im < W
    exact abs_lt
  rw [he]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap

/-- The phase shear has one analytic inverse on a uniform thin
tube, for all real angular parameters in the designated compact
set and for all phases in the prescribed strip. -/
theorem complexReferenceGauge_uniform_analytic_inverse {m : ℝ} (hm : 1 < m)
    (δ W : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    ∃ r > 0, ∃ V : Set ℂ, IsOpen V ∧ (fun t : ℝ => (t:ℂ)) '' S ⊆ V ∧
      let U := referenceGaugeTube W r V
      let G := complexReferenceGauge m δ
      IsOpen U ∧ AnalyticOnNhd ℂ G U ∧ IsOpen (G '' U) ∧
      ∃ inv : NewtonParameterizedState→NewtonParameterizedState,
        AnalyticOnNhd ℂ inv (G '' U) ∧ LeftInvOn inv G U ∧ RightInvOn inv G (G '' U) := by
  obtain ⟨V,C,hC,hV,hIncl,hB⟩ := referenceGauge_open_coeff_window hm δ hS
  obtain ⟨K,hK,hTrig⟩ := gaugeCircleTrig_bounded W
  let B := 2*C*K*‖gaugeCircleFrequency‖+1
  have hB₀ : 0 < B := by dsimp [B]; positivity
  let ψ := gaugeFastProfile
  have hψc : Continuous ψ := by unfold ψ gaugeFastProfile; fun_prop
  have hψ₀ : ψ 0=0 := by simp [ψ,gaugeFastProfile]
  obtain ⟨r,hr,hrB⟩ := Metric.continuousAt_iff.mp (hψc.continuousAt (x:=0)) (1/(2*B)) (by positivity)
  refine ⟨r,hr,V,hV,hIncl,?_⟩
  dsimp only
  let U := referenceGaugeTube W r V
  let f (p : NewtonParameterizedState) := referenceGaugeSlope m δ p.2.2 p.1.1*ψ p.1.2.1
  let G := complexReferenceGauge m δ
  have hU : IsOpen U := by
    have h₁ : IsOpen ((fun p : NewtonParameterizedState => p.1.1) ⁻¹' fourierStrip W) :=
      isOpen_fourierStrip W |>.preimage continuous_fst.fst
    have h₂ : IsOpen {p : NewtonParameterizedState | ‖p.1.2.1‖<r} :=
      isOpen_lt (continuous_fst.snd.fst.norm) continuous_const
    have h₃ : IsOpen ((fun p : NewtonParameterizedState => p.2.2) ⁻¹' V) := hV.preimage continuous_snd.snd
    exact h₁.inter (h₂.inter h₃)
  have hG : AnalyticOnNhd ℂ G U := fun p hp => complexReferenceGauge_analyticAt m δ (hB _ hp.2.2).1
  have hSlice (p : NewtonParameterizedState) : Convex ℝ {θ | phaseLine p θ∈U} := by
    by_cases h : ‖p.1.2.1‖<r ∧ p.2.2∈V
    · have he : {θ | phaseLine p θ∈U}=fourierStrip W := by ext θ; exact and_iff_left h
      rw [he]
      exact fourierStrip_convex_real W
    · have he : {θ | phaseLine p θ∈U}=(∅:Set ℂ) := by
        ext θ
        change (θ∈fourierStrip W ∧ (‖p.1.2.1‖<r ∧ p.2.2∈V)) ↔ θ∈(∅:Set ℂ)
        simp [h]
      rw [he]
      exact (convex_empty : Convex ℝ (∅ : Set ℂ))
  have hf : AnalyticOnNhd ℂ f U := by
    intro p hp
    have hG' := hG p hp
    let P := (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
      (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))
    have hθ : AnalyticAt ℂ (fun p : NewtonParameterizedState => p.1.1) p :=
      P.analyticAt p
    have hΘ : AnalyticAt ℂ (fun q => (G q).1.1) p := (P.analyticAt (G p)).comp hG'
    have hh : AnalyticAt ℂ (fun q => (G q).1.1-q.1.1) p := hΘ.sub hθ
    have he : (fun q => (G q).1.1-q.1.1)=f := by
      funext q
      have hGf : G q=((q.1.1+f q,q.1.2),q.2) := phaseOnlyShift_apply f q
      rw [hGf]
      change (q.1.1+f q)-q.1.1=f q
      exact add_sub_cancel_left _ _
    rwa [he] at hh
  have hPhaseDer (p : NewtonParameterizedState) (hp : p∈U) :
      ‖fderiv ℂ f p newtonAmbientDeck‖≤(1/2:ℝ) := by
    let θ := p.1.1
    let ν := p.2.2
    let d := referenceGaugeSineCoeff m δ ν*(Complex.cos (gaugeCircleFrequency*θ)*gaugeCircleFrequency) +
      referenceGaugeCosCoeff m δ ν*(-Complex.sin (gaugeCircleFrequency*θ)*gaugeCircleFrequency)
    have hline := (hf p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (phaseLine_hasDerivAt p θ)
    have hd : HasDerivAt (f ∘ phaseLine p) (d*ψ p.1.2.1) θ := by
      change HasDerivAt (fun z => referenceGaugeSlope m δ ν z*ψ p.1.2.1) (d*ψ p.1.2.1) θ
      exact (referenceGaugeSlope_phase_hasDerivAt m δ ν θ).mul_const (ψ p.1.2.1)
    rw [hline.unique hd,norm_mul]
    have hψ : ‖ψ p.1.2.1‖≤1/(2*B) := by
      have h := hrB (show dist p.1.2.1 0<r by simpa only [dist_zero_right] using hp.2.1)
      rw [hψ₀,dist_zero_right] at h
      exact h.le
    have hω : 0≤‖gaugeCircleFrequency‖ := norm_nonneg _
    have hD : ‖d‖≤B := by
      have hA := (hB ν hp.2.2).2
      have hP := hTrig θ hp.1
      dsimp only [d,B]
      calc
        _ ≤ ‖referenceGaugeSineCoeff m δ ν*(Complex.cos (gaugeCircleFrequency*θ)*gaugeCircleFrequency)‖ +
            ‖referenceGaugeCosCoeff m δ ν*(-Complex.sin (gaugeCircleFrequency*θ)*gaugeCircleFrequency)‖ := norm_add_le _ _
        _ ≤ C*(K*‖gaugeCircleFrequency‖) + C*(K*‖gaugeCircleFrequency‖) := by
          simp only [norm_mul,norm_neg]
          gcongr
          · exact hA.1
          · exact hP.2
          · exact hA.2
          · exact hP.1
        _ ≤ _ := by linarith only
    exact (mul_le_mul hD hψ (norm_nonneg _) hB₀.le).trans_eq (by field_simp [hB₀.ne'])
  exact ⟨hU,hG,phaseOnlyShift_analytic_inverse_on_tube hU hf hSlice (by norm_num) hPhaseDer⟩

#print axioms complexReferenceGauge_uniform_analytic_inverse

end
end CoupledNewtonData
end BasinCrisis
