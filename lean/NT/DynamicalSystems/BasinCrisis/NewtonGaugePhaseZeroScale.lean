import NT.DynamicalSystems.BasinCrisis.NewtonGaugePhysicalNeutral
import NT.DynamicalSystems.BasinCrisis.PhysicalNeutralRepresentative
import NT.DynamicalSystems.BasinCrisis.NewtonPhysicalPhaseHeightChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Function Set
open scoped Topology ComplexConjugate BoundedContinuousFunction
noncomputable section

private theorem gaugeFastProfile_derivative (x : ℂ) :
    HasDerivAt gaugeFastProfile (Complex.cos (gaugeCircleFrequency*x)) x := by
  have hω : gaugeCircleFrequency ≠ 0 := by
    unfold gaugeCircleFrequency
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
  have hl : HasDerivAt (fun z : ℂ => gaugeCircleFrequency*z) gaugeCircleFrequency x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul gaugeCircleFrequency
  have hh := ((Complex.hasDerivAt_sin (gaugeCircleFrequency*x)).comp x hl).div_const gaugeCircleFrequency
  simpa only [gaugeFastProfile,Function.comp_apply,mul_div_cancel_right₀ _ hω] using hh

/-- In a zero-phase, zero-parameter direction, the only added
component is the fast slope of the gauge times the fast input. -/
theorem gaugeDerivativeState_phase_of_zero {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)
    {p : NewtonParameterizedState} (hp : p∈C.source)
    {v : NewtonFrameVec} (hv : v.1=0) :
    (gaugeDerivativeState (m:=m) (δ:=δ) p v).1=
      referenceGaugeSlope m δ p.2.2 p.1.1 * Complex.cos (gaugeCircleFrequency*p.1.2.1) * v.2.1 := by
  let d : NewtonParameterizedState := (v,0,0)
  let ℓ (z : ℂ) := p+z • d
  have hℓ : HasDerivAt ℓ d 0 := by
    let Q := ContinuousLinearMap.toSpanSingleton ℂ d
    simpa only [Q,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using
      (Q.hasFDerivAt.hasDerivAt.const_add p : HasDerivAt (fun z => p+Q z) (Q 1) 0)
  have hF : HasFDerivAt (complexReferenceGauge m δ)
      (fderiv ℂ (complexReferenceGauge m δ) p) (ℓ 0) := by
    simpa only [ℓ,zero_smul,add_zero] using (C.phase_analytic p hp).differentiableAt.hasFDerivAt
  have hG := hF.comp_hasDerivAt 0 hℓ
  let P := (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))
  have hG' := P.hasFDerivAt.comp_hasDerivAt 0 hG
  let f (z : ℂ) := p.1.2.1+z*v.2.1
  have hlin : HasDerivAt f v.2.1 0 := by
    simpa only [f,one_mul] using ((hasDerivAt_id (0:ℂ)).mul_const v.2.1).const_add p.1.2.1
  have hf' := ((gaugeFastProfile_derivative (f 0)).comp 0 hlin).const_mul
    (referenceGaugeSlope m δ p.2.2 p.1.1)
  have hRight := hf'.const_add p.1.1
  have he (z : ℂ) : P (complexReferenceGauge m δ (ℓ z))=
      p.1.1+referenceGaugeSlope m δ p.2.2 p.1.1*gaugeFastProfile (f z) := by
    have h₁ : (ℓ z).1.1=p.1.1 := by
      change p.1.1+z*v.1=_
      rw [hv,mul_zero,add_zero]
    have h₂ : (ℓ z).2.2=p.2.2 := by
      change p.2.2+z*0=_
      rw [mul_zero,add_zero]
    have h₃ : (ℓ z).1.2.1=f z := rfl
    change (ℓ z).1.1 + (referenceGaugeSlope m δ (ℓ z).2.2 (ℓ z).1.1*gaugeFastProfile (ℓ z).1.2.1)*1=_
    rw [h₁,h₂,h₃,mul_one]
  have hEq : HasDerivAt (fun z => P (complexReferenceGauge m δ (ℓ z)))
      (referenceGaugeSlope m δ p.2.2 p.1.1*Complex.cos (gaugeCircleFrequency*p.1.2.1)*v.2.1) 0 := by
    have hh := hRight.congr_of_eventuallyEq (Eventually.of_forall he)
    simpa only [f,zero_mul,add_zero,mul_assoc] using hh
  exact hG'.unique hEq

/-- Replace only the log scale of an analytic state. The actual
embedding, tangent and physical parameters do not change. -/
def NewtonLimitState.withLogScale {s : ℝ} (x : NewtonLimitState s) (u : NewtonAnalytic s) :
    NewtonLimitState s := (x.1,x.2.1,u.val,x.2.2.2)

def NewtonLimitState.AnalyticRead.withLogScale {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (u : NewtonAnalytic s) : (x.withLogScale u).AnalyticRead where
  k := Y.k
  logScale := u
  displacement := Y.displacement
  scale := rfl
  lift := Y.lift
  tangent := Y.tangent

theorem NewtonLimitState.withLogScale_real {s : ℝ} {x : NewtonLimitState s}
    {u : NewtonAnalytic s} (hR : x.Real) (hu : NewtonStripReal u) :
    (x.withLogScale u).Real :=
  ⟨hR.1,hR.2.1,fun z => by
    have h := congrArg (fun v : NewtonAnalytic s => conj (v.val z)) hu
    change conj (conj (u.val (newtonConjPoint s z)))=conj (u.val z) at h
    rwa [Complex.conj_conj] at h,
    hR.2.2.2.1,hR.2.2.2.2⟩

theorem NewtonLimitState.withLogScale_tracePath {s : ℝ} (x : NewtonLimitState s)
    (u : NewtonAnalytic s) (z : ℂ) : (x.withLogScale u).tracePath z=x.tracePath z := rfl

theorem NewtonLimitState.withLogScale_dist_seed {s α d e : ℝ} {x : NewtonLimitState s}
    {u : NewtonAnalytic s} (h : dist x (newtonActiveSeed s α)≤d) (hu : ‖u.val‖≤e) :
    dist (x.withLogScale u) (newtonActiveSeed s α) ≤ max d e := by
  obtain ⟨hK,hT,_,hμ,hν⟩ := newtonActive_dist_components h
  rw [dist_eq_norm]
  change max ‖x.1-(newtonActiveSeed s α).1‖
    (max ‖x.2.1-(newtonActiveSeed s α).2.1‖ (max ‖u.val-0‖
      (max ‖x.2.2.2.1-(newtonActiveSeed s α).2.2.2.1‖
        ‖x.2.2.2.2-(newtonActiveSeed s α).2.2.2.2‖))) ≤ max d e
  simp only [max_le_iff,sub_zero]
  exact ⟨hK.trans (le_max_left _ _),hT.trans (le_max_left _ _),hu.trans (le_max_right _ _),
    hμ.trans (le_max_left _ _),hν.trans (le_max_left _ _)⟩

/-- On the same strip, store a multiplicative correction to the
height scale by adding the analytic principal log. A bound by a half
keeps the image in the log domain and controls this new state entry. -/
theorem exists_analytic_corrected_log_scale {s e : ℝ} {f : ℂ→ℂ}
    (hs : 0 < s) (u : NewtonAnalytic s) (hu : NewtonStripReal u)
    (h : NewtonStripSample s f e) (he0 : 0 ≤ e) (he : e ≤ 1/2)
    (hReal : ∀ z∈fourierStrip s, f (conj z)=conj (f z)) :
    ∃ u' : NewtonAnalytic s, NewtonStripReal u' ∧
      ‖u'.val‖ ≤ ‖u.val‖+ (3/2)*e ∧
      (∀ z : fourierStrip s, Complex.exp (u'.val z)=Complex.exp (u.val z)*(1+f z)) ∧
      ∀ θ : ℝ, Real.exp (newtonRealAxis u' θ) =
        Real.exp (newtonRealAxis u θ)*(1+(f (θ:ℂ)).re) := by
  have hmem (z : ℂ) (hz : z∈fourierStrip s) : 1+f z∈Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((h.bound z hz).trans_lt (he.trans_lt (by norm_num)))
  let g (z : ℂ) := Complex.log (1+f z)
  have hLog : NewtonStripSample s g ((3/2)*e) := by
    refine ⟨?_,fun z hz => by unfold g; rw [h.periodic z hz],?_⟩
    · intro z hz
      exact (Complex.differentiableAt_log (hmem z hz)).comp_differentiableWithinAt z
        ((differentiableWithinAt_const _).add (h.analytic z hz))
    · intro z hz
      exact (Complex.norm_log_one_add_half_le_self ((h.bound z hz).trans he)).trans
        (mul_le_mul_of_nonneg_left (h.bound z hz) (by norm_num))
  let v := newtonSampleScalar hLog
  have hvR : NewtonStripReal v := by
    apply newtonSampleScalar_real
    intro z hz
    unfold g
    have eqn : 1+f (conj z)=conj (1+f z) := by rw [hReal z hz,map_add,map_one]
    rw [eqn,Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (hmem z hz))]
  let q := u+v
  have hqR : NewtonStripReal q := newtonStripReal_add hu hvR
  have hqN : ‖q.val‖ ≤ ‖u.val‖+(3/2)*e :=
    (norm_add_le _ _).trans (add_le_add_right (newtonSampleScalar_norm hLog (by positivity)) _)
  have h_exp (z : fourierStrip s) : Complex.exp (q.val z)=Complex.exp (u.val z)*(1+f z) := by
    change Complex.exp (u.val z+Complex.log (1+f z))=_
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hmem z z.property))]
  refine ⟨q,hqR,hqN,h_exp,fun θ => ?_⟩
  let z := stripRealPoint hs θ
  have H := congrArg Complex.re (h_exp z)
  change (Complex.exp (q.val (stripRealPoint hs θ))).re=
    (Complex.exp (u.val (stripRealPoint hs θ))*(1+f (θ:ℂ))).re at H
  rw [newtonRealAxis_apply hs,newtonRealAxis_apply hs]
  simp only [Complex.exp_re,Complex.mul_re,Complex.add_re,Complex.one_re,
    newtonStripReal_value hs hu θ,newtonStripReal_value hs hqR θ,Real.cos_zero,mul_one,
    Complex.exp_im,Real.sin_zero,mul_zero,zero_mul,sub_zero] at H
  exact H

#print axioms gaugeDerivativeState_phase_of_zero
#print axioms NewtonLimitState.withLogScale_real
#print axioms NewtonLimitState.withLogScale_dist_seed
#print axioms exists_analytic_corrected_log_scale

end
end CoupledNewtonData
end BasinCrisis
