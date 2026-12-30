import NT.DynamicalSystems.BasinCrisis.NewtonGaugeRestoredAnalyticRead
import NT.DynamicalSystems.BasinCrisis.NewtonUniformSeedJets
import NT.DynamicalSystems.BasinCrisis.CommonCriticalParameterWindow

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric Function Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem uniform_reference_slope_on_real_parameters {m : ℝ} (hm : 1 < m)
    (δ W : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν∈S, ∀ θ : ℂ, |θ.im| ≤ W →
      ‖referenceGaugeSlope m δ (ν:ℂ) θ‖ ≤ M := by
  let f (p : ℂ×ℝ) := referenceGaugeSlope m δ (p.2:ℂ) p.1
  have hd : Continuous (fun p : ℂ×ℝ => referenceGaugeD m (p.2:ℂ)) := by
    unfold referenceGaugeD
    fun_prop
  have ht : ContinuousOn f (fourierStrip (W+1) ×ˢ S) := by
    unfold f referenceGaugeSlope
    refine (show Continuous (fun p : ℂ×ℝ =>
      (δ:ℂ)*((((m:ℂ)*Complex.cos (gaugeCircleFrequency*(p.2:ℂ))-1)+
        2*((m:ℂ)*Complex.sin (gaugeCircleFrequency*(p.2:ℂ))))*Complex.sin (gaugeCircleFrequency*p.1) +
        (2*((m:ℂ)*Complex.cos (gaugeCircleFrequency*(p.2:ℂ))-1)-
        (m:ℂ)*Complex.sin (gaugeCircleFrequency*(p.2:ℂ)))*Complex.cos (gaugeCircleFrequency*p.1)))
      by fun_prop).continuousOn.div hd.continuousOn ?_
    intro p _
    exact referenceGaugeD_real_ne_zero hm p.2
  have hp : ∀ z∈fourierStrip (W+1), ∀ p∈S, f (z+1,p)=f (z,p) :=
    fun z _ p _ => referenceGaugeSlope_deck m δ p z
  obtain ⟨M,hM,hBound⟩ := periodic_parameter_substrip_norm_bound
    (show W < W+1 by linarith) hS ht hp
  exact ⟨M,hM,fun ν hν θ hθ => hBound θ hθ ν hν⟩

private theorem gaugeFastProfile_uniform_linear_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖x‖ ≤ 1 → ‖gaugeFastProfile x‖ ≤ C*‖x‖ := by
  let ω := gaugeCircleFrequency
  have hω : ω ≠ 0 := by
    unfold ω gaugeCircleFrequency
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
  let f (x : ℂ) := Complex.cos (ω*x)
  have hF : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  let C' := max C 0
  refine ⟨C',le_max_right _ _,fun x hx => ?_⟩
  have hd (z : ℂ) : HasDerivAt gaugeFastProfile (f z) z := by
    have hl : HasDerivAt (fun x : ℂ => ω*x) ω z := by
      simpa using (hasDerivAt_id z).const_mul ω
    have hh := ((Complex.hasDerivAt_sin (ω*z)).comp z hl).div_const ω
    simpa only [f,ω,gaugeFastProfile,Function.comp_apply,mul_div_cancel_right₀ _ hω] using hh
  have hBall : x∈closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hL : ‖gaugeFastProfile x-gaugeFastProfile 0‖ ≤ C'*‖x-0‖ :=
    (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact (hC z hz).trans (show C ≤ C' from le_max_left _ _))
    (mem_closedBall_self (by norm_num)) hBall
  have h0 : gaugeFastProfile 0=0 := by simp [gaugeFastProfile]
  rwa [h0,sub_zero,sub_zero] at hL

/-- A single phase-chart displacement constant for all real
physical angles in a fixed compact set. On the saved trace
the fast input of the phase chart is already bounded by the
Newton movement allowance. -/
theorem uniform_gauge_trace_shift {m : ℝ} (hm : 1 < m) (δ s : ℝ)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {α D : ℝ} {x : NewtonLimitState s}, ∀ Y : x.AnalyticRead,
      x.Real → Y.criticalAngleParameter∈S →
      dist x (newtonActiveSeed s α) ≤ D → D ≤ 1 →
      ∀ z∈fourierStrip s, ‖complexReferenceGauge m δ (x.tracePath z)-x.tracePath z‖ ≤ J*D := by
  obtain ⟨M,hM,hSlope⟩ := uniform_reference_slope_on_real_parameters hm δ (s+1) hS
  obtain ⟨C,hC,hProf⟩ := gaugeFastProfile_uniform_linear_bound
  refine ⟨M*C,mul_nonneg hM hC,fun {α D x} Y hx hν hRoom hD z hz => ?_⟩
  let p := x.tracePath z
  have hp : ‖p-newtonSeedInput α z‖ ≤ D := by
    have hh := x.tracePath_seed_dist hRoom (⟨z,hz⟩ : fourierStrip s)
    simpa only [dist_eq_norm] using hh
  have hAngle : ‖p.1.1-z‖ ≤ D :=
    ((norm_fst_le (p.1-(newtonSeedInput α z).1)).trans
      (norm_fst_le (p-newtonSeedInput α z))).trans hp
  have hFast : ‖p.1.2.1‖ ≤ D := by
    have hh := ((norm_fst_le (p.1.2-(newtonSeedInput α z).1.2)).trans
      (norm_snd_le (p.1-(newtonSeedInput α z).1))).trans
      ((norm_fst_le (p-newtonSeedInput α z)).trans hp)
    change ‖(p.1.2-(0:ℂ × ℂ)).1‖ ≤ D at hh
    simpa only [sub_zero] using hh
  have hIm : |p.1.1.im| ≤ s+1 := by
    have h := Complex.abs_im_le_norm (p.1.1-z)
    rw [Complex.sub_im] at h
    have h' := (abs_sub_abs_le_abs_sub p.1.1.im z.im).trans (h.trans hAngle)
    have hzI : |z.im| ≤ s := hz.le
    linarith only [h',hzI,hD]
  have hRealν : (Y.criticalAngleParameter:ℂ)=p.2.2 := by
    have hi := Complex.conj_eq_iff_im.mp hx.2.2.2.2
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi.symm)
  have hS' : ‖referenceGaugeSlope m δ p.2.2 p.1.1‖ ≤ M := hRealν ▸ hSlope _ hν _ hIm
  have hP' : ‖gaugeFastProfile p.1.2.1‖ ≤ C*D :=
    (hProf _ (hFast.trans hD)).trans (mul_le_mul_of_nonneg_left hFast hC)
  have hDeck : ‖newtonAmbientDeck‖=1 := by norm_num [newtonAmbientDeck,newtonTangentUnit,Prod.norm_def]
  change ‖complexReferenceGauge m δ p-p‖ ≤ M*C*D
  rw [complexReferenceGauge,add_sub_cancel_left,norm_smul,norm_mul,hDeck,mul_one,mul_assoc]
  exact mul_le_mul hS' hP' (norm_nonneg _) hM

#print axioms uniform_gauge_trace_shift

end
end CoupledNewtonData
end BasinCrisis
