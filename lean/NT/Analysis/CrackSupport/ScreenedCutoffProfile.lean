import NT.Analysis.CrackSupport.Datum
import NT.Analysis.CrackSupport.ScreenedCutoffAlgebra

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace MumfordShah
noncomputable section

/-- Smooth odd speed, zero on a neighborhood of the seam and equal to
the sign outside half a unit. The integrated ramp is a smooth replacement
for the distance to the seam. -/
def collarRampSlope (t : ℝ) : ℝ :=
  smoothTransition (4*t-1)-smoothTransition (-4*t-1)

def collarRamp (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, collarRampSlope x

theorem collarRampSlope_continuous : Continuous collarRampSlope := by
  unfold collarRampSlope
  exact ((smoothTransition.contDiff (n := 0)).continuous.comp
    ((continuous_const.mul continuous_id).sub continuous_const)).sub
      ((smoothTransition.contDiff (n := 0)).continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const))

theorem collarRampSlope_bound (t : ℝ) : |collarRampSlope t|≤1 := by
  unfold collarRampSlope
  exact abs_le.mpr ⟨by linarith only [smoothTransition.nonneg (4*t-1),smoothTransition.le_one (-4*t-1)],
    by linarith only [smoothTransition.le_one (4*t-1),smoothTransition.nonneg (-4*t-1)]⟩

theorem collarRampSlope_odd (t : ℝ) : collarRampSlope (-t) = -collarRampSlope t := by
  unfold collarRampSlope
  rw [show 4*(-t)-1 = -4*t-1 by ring,show -4*(-t)-1=4*t-1 by ring]
  ring

theorem collarRampSlope_nonneg {t : ℝ} (ht : 0≤t) : 0≤collarRampSlope t := by
  unfold collarRampSlope
  rw [smoothTransition.zero_of_nonpos (by linarith only [ht] : -4*t-1≤0),sub_zero]
  exact smoothTransition.nonneg _

theorem collarRampSlope_one {t : ℝ} (ht : (1:ℝ)/2≤t) : collarRampSlope t=1 := by
  unfold collarRampSlope
  rw [smoothTransition.zero_of_nonpos (by linarith only [ht] : -4*t-1≤0),
    smoothTransition.one_of_one_le (by linarith only [ht] : 1≤4*t-1),sub_zero]

theorem collarRampSlope_zero {t : ℝ} (ht : |t|≤1/4) : collarRampSlope t=0 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  unfold collarRampSlope
  rw [smoothTransition.zero_of_nonpos (by linarith only [h₁] : -4*t-1≤0),
    smoothTransition.zero_of_nonpos (by linarith only [h₂] : 4*t-1≤0),zero_sub,neg_zero]

theorem collarRamp_derivative (x : ℝ) : HasDerivAt collarRamp (collarRampSlope x) x :=
  intervalIntegral.integral_hasDerivAt_right (collarRampSlope_continuous.intervalIntegrable _ _)
    collarRampSlope_continuous.stronglyMeasurable.stronglyMeasurableAtFilter collarRampSlope_continuous.continuousAt

theorem collarRamp_even (t : ℝ) : collarRamp (-t)=collarRamp t := by
  unfold collarRamp
  have he := intervalIntegral.integral_comp_neg (f := collarRampSlope) (a := 0) (b := t)
  rw [neg_zero,intervalIntegral.integral_symm 0 (-t)] at he
  simp_rw [collarRampSlope_odd,intervalIntegral.integral_neg] at he
  linarith only [he]

theorem collarRamp_nonneg (t : ℝ) : 0≤collarRamp t := by
  by_cases h : 0≤t
  · exact intervalIntegral.integral_nonneg h (fun x hx => collarRampSlope_nonneg hx.1)
  · rw [← collarRamp_even]
    exact intervalIntegral.integral_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (fun x hx => collarRampSlope_nonneg hx.1)

theorem collarRamp_zero {t : ℝ} (ht : |t|≤1/4) : collarRamp t=0 := by
  have hSub : uIcc 0 t ⊆ Icc (-(1/4:ℝ)) (1/4) := uIcc_subset_Icc
    (by norm_num : (0:ℝ) ∈ Icc (-(1/4:ℝ)) (1/4)) (abs_le.mp ht)
  have he : EqOn collarRampSlope (fun _ => (0:ℝ)) (uIcc 0 t) :=
    fun _ hx => collarRampSlope_zero (abs_le.mpr (hSub hx))
  rw [collarRamp,intervalIntegral.integral_congr he,intervalIntegral.integral_zero]

theorem collarRamp_tail {t : ℝ} (ht : (1:ℝ)/2≤|t|) :
    |t|-1/2 ≤ collarRamp t := by
  suffices h : ∀ x : ℝ, (1:ℝ)/2≤x → x-1/2≤collarRamp x by
    by_cases hp : 0≤t
    · rw [abs_of_nonneg hp] at ht ⊢
      exact h t ht
    · have hn : t≤0 := le_of_not_ge hp
      rw [abs_of_nonpos hn] at ht ⊢
      rw [← collarRamp_even]
      exact h (-t) ht
  intro x hx
  have he : EqOn collarRampSlope (fun _ => (1:ℝ)) (uIcc (1/2) x) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => collarRampSlope_one ht.1
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (collarRampSlope_continuous.intervalIntegrable 0 (1/2)) (collarRampSlope_continuous.intervalIntegrable (1/2) x)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  change collarRamp (1/2)+(x-1/2)=collarRamp x at hs
  linarith only [hs,collarRamp_nonneg (1/2)]

theorem exists_uniform_collarCutoff_derivative :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, |deriv yPatch.f t|≤C := by
  have hc := (yPatch.smooth.continuous_deriv (by simp)).abs
  obtain ⟨t,_,ht⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_isMaxOn
    ⟨0,by norm_num⟩ hc.continuousOn
  refine ⟨|deriv yPatch.f t|,abs_nonneg _,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-2:ℝ) 2
  · exact ht hx
  · have hn : ∀ᶠ y in 𝓝 x, y ∈ (Icc (-2:ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hx
    have hEq : yPatch.f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := hn.mono fun y hy =>
      yPatch.zero y (le_of_not_gt fun h => hy ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)
    rw [hEq.deriv_eq,deriv_const,abs_zero]
    exact abs_nonneg _

def collarExp (k t : ℝ) : ℝ := exp (-k*collarRamp t)

def screenedMultiplier (μ r seam x : ℝ) : ℝ :=
  let t := (x-seam)/r
  1-(yPatch.f t)^2*collarExp (μ*r) t

def screenedMultiplierSlope (μ r seam x : ℝ) : ℝ :=
  let t := (x-seam)/r
  (yPatch.f t)*collarExp (μ*r) t *
    ((yPatch.f t)*(μ*collarRampSlope t)-2*(deriv yPatch.f t/r))

theorem screenedMultiplier_hasDerivAt {r : ℝ} (hr : 0<r) (μ seam x : ℝ) :
    HasDerivAt (screenedMultiplier μ r seam) (screenedMultiplierSlope μ r seam x) x := by
  let t := (x-seam)/r
  have hlin : HasDerivAt (fun y : ℝ => (y-seam)/r) (1/r) x :=
    ((hasDerivAt_id x).sub_const seam).div_const r
  have hz := ((yPatch.smooth.differentiable (by simp) t).hasDerivAt).comp x hlin
  have he := (((collarRamp_derivative t).const_mul (-(μ*r))).exp).comp x hlin
  have h := ((hz.pow 2).mul he).const_sub 1
  convert h using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply]
  dsimp only [screenedMultiplierSlope,collarExp]
  change _ = -((2*yPatch.f t*(deriv yPatch.f t*(1/r)))*exp (-(μ*r)*collarRamp t) +
    (yPatch.f t)^2*(exp (-(μ*r)*collarRamp t)*(-(μ*r)*collarRampSlope t)*(1/r)))
  field_simp [hr.ne']
  ring

theorem screenedMultiplier_bounds {μ r : ℝ} (hμ : 0≤μ) (hr : 0≤r) (seam x : ℝ) :
    0 ≤ screenedMultiplier μ r seam x ∧ screenedMultiplier μ r seam x≤1 := by
  let t := (x-seam)/r
  have hE : collarExp (μ*r) t≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hμ hr)) (collarRamp_nonneg t))
  have hZ : (yPatch.f t)^2≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (yPatch.nonneg t) (yPatch.leOne t) 2
  have hP := mul_le_one₀ hZ (exp_pos _).le hE
  exact ⟨sub_nonneg.mpr hP,sub_le_self _ (mul_nonneg (sq_nonneg _) (exp_pos _).le)⟩

theorem screenedMultiplier_zero_near_seam (μ r seam x : ℝ)
    (hx : |(x-seam)/r|≤1/4) : screenedMultiplier μ r seam x=0 := by
  dsimp only [screenedMultiplier,collarExp]
  rw [yPatch.one _ (hx.trans (by norm_num)),collarRamp_zero hx,mul_zero,exp_zero]
  norm_num

theorem screenedMultiplier_one_off_collar (μ r seam x : ℝ)
    (hx : 2≤|(x-seam)/r|) : screenedMultiplier μ r seam x=1 := by
  dsimp only [screenedMultiplier]
  rw [yPatch.zero _ hx]
  simp

/-- The actual smooth collar multiplier has no positive core error.
In the tail its pointwise screened energy error is exponentially small. -/
theorem screenedMultiplier_local_energy {μ r C : ℝ} (hμ : 0<μ) (hr : 0<r) (hC : 0≤C)
    (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    (seam x p s u : ℝ) :
    let χ := screenedMultiplier μ r seam x
    let q := screenedMultiplierSlope μ r seam x
    let η := exp (-(μ*r/2))*(μ+2*(C/r))^2
    (χ*p+q*u)^2+(χ*s)^2+μ^2*(χ*u)^2 ≤ p^2+s^2+μ^2*u^2+η*u^2 := by
  dsimp only
  let t := (x-seam)/r
  let χ := screenedMultiplier μ r seam x
  let q := screenedMultiplierSlope μ r seam x
  let η := exp (-(μ*r/2))*(μ+2*(C/r))^2
  let E := collarExp (μ*r) t
  have hE₀ : 0≤E := (exp_pos _).le
  have hE₁ : E≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hμ.le hr.le)) (collarRamp_nonneg t))
  have hη : 0≤η := by dsimp [η]; positivity
  change (χ*p+q*u)^2+(χ*s)^2+μ^2*(χ*u)^2 ≤ p^2+s^2+μ^2*u^2+η*u^2
  have ha : |μ*collarRampSlope t|≤μ := by
    rw [abs_mul,abs_of_pos hμ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (collarRampSlope_bound t) hμ.le
  have hb : |deriv yPatch.f t/r|≤C/r := by
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hC' t) hr.le
  by_cases ht : |t|<1
  · have hz : yPatch.f t=1 := yPatch.one t ht.le
    have hn : ∀ᶠ y in 𝓝 t, y ∈ Ioo (-1:ℝ) 1 :=
      isOpen_Ioo.mem_nhds (abs_lt.mp ht)
    have hEq : yPatch.f =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
      hn.mono fun y hy => yPatch.one y (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    have hd : deriv yPatch.f t=0 := by rw [hEq.deriv_eq,deriv_const]
    have hχ : χ=1-E := by change 1-(yPatch.f t)^2*E=_; rw [hz]; ring
    have hq : q=E*(μ*collarRampSlope t) := by
      change (yPatch.f t)*E*((yPatch.f t)*(μ*collarRampSlope t)-2*(deriv yPatch.f t/r))=_
      rw [hz,hd]; ring
    have hB := screenedMultiplier_bounds hμ.le hr.le seam x
    have hD : |q|≤μ*(1-χ) := by
      rw [hq,abs_mul,abs_of_nonneg hE₀,hχ]
      have h := mul_le_mul_of_nonneg_left ha hE₀
      convert h using 1; ring
    exact (screened_cutoff_core hB.1 hB.2 hμ.le hD p s u).trans
      (le_add_of_nonneg_right (mul_nonneg hη (sq_nonneg u)))
  · have hR := collarRamp_tail (by have h := le_of_not_gt ht; linarith only [h] : (1:ℝ)/2≤|t|)
    have hExp : E≤exp (-(μ*r/2)) := by
      apply Real.exp_le_exp.mpr
      have hh : 1/2≤collarRamp t := by linarith only [hR,le_of_not_gt ht]
      have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg hμ.le hr.le)
      change -(μ*r)*collarRamp t ≤ -(μ*r/2)
      linarith only [hm]
    exact screened_cutoff_tail (yPatch.nonneg t) (yPatch.leOne t) hE₀ hE₁ hExp ha hb p s u

/-- Error coefficient on the literal scale μ=t² and r=1/t, before
multiplication by a fixed bound on the residual squared or patch area. -/
def directCollarError (C t : ℝ) : ℝ := exp (-(t/2))*(t^2+2*C*t)^2

theorem directCollarError_scale (C : ℝ) {t : ℝ} (ht : 0<t) :
    exp (-(fidelity t*t⁻¹/2))*(fidelity t+2*(C/t⁻¹))^2 = directCollarError C t := by
  have he : fidelity t*t⁻¹=t := by unfold fidelity; field_simp
  rw [he,div_inv_eq_mul]
  unfold directCollarError fidelity
  ring

theorem directCollar_error_small (C : ℝ) :
    Tendsto (fun t : ℝ => directCollarError C t/gap t) atTop (𝓝 0) := by
  have h4 := (power_exp_decays 4 (a := 1/4) (by norm_num)).const_mul (4*C^2)
  have h5 := (power_exp_decays 5 (a := 1/4) (by norm_num)).const_mul (4*C)
  have h6 := power_exp_decays 6 (a := 1/4) (by norm_num)
  have h := ((h6.add h5).add h4).const_mul (100:ℝ)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold directCollarError gap fidelity contrast
  have he : -(t/2) = -(1/4)*t + -t/4 := by ring
  rw [he,exp_add]
  change 100*(t^6*exp (-(1/4)*t)+4*C*(t^5*exp (-(1/4)*t))+
    4*C^2*(t^4*exp (-(1/4)*t))) = _
  field_simp [ht.ne', (exp_pos (-t/4)).ne']
  ring

#print axioms directCollar_error_small
#print axioms collarRamp_tail
#print axioms exists_uniform_collarCutoff_derivative
#print axioms screenedMultiplier_hasDerivAt
#print axioms screenedMultiplier_local_energy

end
end MumfordShah
