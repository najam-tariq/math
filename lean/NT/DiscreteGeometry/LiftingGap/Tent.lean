import NT.DiscreteGeometry.LiftingGap.RealFourier

namespace CohnElkies
open MeasureTheory Set Filter Asymptotics
open scoped Topology
noncomputable section

def tent (x : ℝ) : ℝ := max (1-|x|) 0
def squaredSinc (x : ℝ) : ℝ := Real.sinc (Real.pi*x)^2

theorem tent_even : Function.Even tent := fun x => by simp [tent]
theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_support : Function.support tent ⊆ Ioc (-1:ℝ) 1 := by
  intro x hx
  have h : 0<1-|x| := by
    apply lt_of_not_ge
    intro hn
    exact hx (by simp [tent,max_eq_right hn])
  have hh := abs_lt.mp (show |x|<1 by linarith)
  exact ⟨hh.1,hh.2.le⟩

theorem tent_integrable : Integrable tent := by
  apply tent_cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  exact tent_support.trans Ioc_subset_Icc_self

theorem squaredSinc_cont : Continuous squaredSinc := by
  unfold squaredSinc
  exact (Real.continuous_sinc.comp (by fun_prop)).pow _

theorem squaredSinc_even : Function.Even squaredSinc := fun x => by simp [squaredSinc,Real.sinc_neg]

theorem squaredSinc_nonneg (x : ℝ) : 0 ≤ squaredSinc x := sq_nonneg _

theorem window_integral (a : ℝ) (ha : a≠0) :
    ∫ x in (0:ℝ)..1, (1-x)*Real.cos (a*x) = (1-Real.cos a)/a^2 := by
  let P (x : ℝ) := (1-x)*Real.sin (a*x)/a - Real.cos (a*x)/a^2
  have hD (x : ℝ) (_ : x∈uIcc (0:ℝ) 1) :
      HasDerivAt P ((1-x)*Real.cos (a*x)) x := by
    have hA := (hasDerivAt_id x).const_mul a
    have h₁ := ((hasDerivAt_id x).const_sub 1).mul hA.sin
    have h₂ := ((h₁.div_const a).sub (hA.cos.div_const (a^2)))
    convert h₂ using 1
    simp [P]
    field_simp [ha]
    ring
  have hI : IntervalIntegrable (fun x : ℝ => (1-x)*Real.cos (a*x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => (1-x)*Real.cos (a*x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
  simp [P]
  ring

theorem tent_cos_half (r : ℝ) :
    (∫ x in (0:ℝ)..1, tent x*cosine r x) = (∫ x in (0:ℝ)..1, (1-x)*cosine r x) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  simp [tent,abs_of_nonneg hx.1,max_eq_left (sub_nonneg.2 hx.2)]

theorem tent_transform_formula (r : ℝ) :
    realTransform tent r = squaredSinc r := by
  let F (x : ℝ) := tent x*cosine r x
  have he (x : ℝ) : F (-x)=F x := by unfold F; rw [tent_even x,cosine_neg_right]
  have hC : Continuous F := tent_cont.mul (by unfold cosine; fun_prop)
  have hS : Function.support F⊆Ioc (-1:ℝ) 1 := by
    intro x hx
    exact tent_support (show tent x ≠ 0 from fun hh => hx (by simp [F,hh]))
  have h1 : (∫ x in (0:ℝ)..1, F x) = ∫ x in (-1:ℝ)..0, F x := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := F)
    simpa only [he,neg_zero] using h
  have hAll : realTransform tent r = 2*(∫ x in (0:ℝ)..1, F x) := by
    change (∫ x, F x)=_
    rw [←intervalIntegral.integral_eq_integral_of_support_subset hS,
      ←intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (-1) 0)
        (hC.intervalIntegrable 0 1),←h1]
    ring
  rw [hAll]
  change 2*(∫ x in (0:ℝ)..1, tent x*cosine r x) = _
  rw [tent_cos_half]
  by_cases hr : r=0
  · subst r
    simp only [cosine,mul_zero,zero_mul,Real.cos_zero,mul_one,squaredSinc,Real.sinc_zero,one_pow]
    rw [intervalIntegral.integral_sub
      ((continuous_const (y := (1:ℝ))).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,
      integral_id]
    norm_num
  · have hP : Real.pi≠0 := Real.pi_pos.ne'
    unfold cosine
    rw [window_integral (2*Real.pi*r) (by positivity : 2*Real.pi*r ≠ 0)]
    unfold squaredSinc
    rw [Real.sinc_of_ne_zero (mul_ne_zero hP hr),show 2*Real.pi*r=2*(Real.pi*r) by ring,
      Real.cos_two_mul,←Real.sin_sq_add_cos_sq (Real.pi*r)]
    field_simp [hP,hr]
    ring

theorem squaredSinc_integrable : Integrable squaredSinc := by
  apply squaredSinc_cont.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (g := fun x : ℝ => x^(-2:ℝ))
  · exact Eventually.of_forall (fun x => by simp only [Function.comp_def]; rw [squaredSinc_even x])
  · apply Asymptotics.IsBigO.of_bound (Real.pi ^ 2)⁻¹
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx₀ : 0<x := by linarith
    have hp := mul_pos Real.pi_pos hx₀
    rw [Real.norm_of_nonneg (squaredSinc_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
    rw [Real.rpow_neg hx₀.le,Real.rpow_two]
    unfold squaredSinc
    rw [Real.sinc_of_ne_zero hp.ne']
    have hS := sq_le_sq.mpr (show |Real.sin (Real.pi*x)| ≤ |(1:ℝ)| by
      simpa using Real.abs_sin_le_one (Real.pi*x))
    have hD : 0 < (Real.pi*x)^2 := sq_pos_of_pos hp
    calc
      _ = Real.sin (Real.pi*x)^2 / (Real.pi*x)^2 := by rw [div_pow]
      _  ≤  1 / (Real.pi*x)^2 := div_le_div_of_nonneg_right (by simpa using hS) hD.le
      _ = _ := by field_simp [Real.pi_pos.ne',hx₀.ne']
  · exact integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)

theorem squaredSinc_transform (x : ℝ) : realTransform squaredSinc x = tent x := by
  have hfun : realTransform tent = squaredSinc := funext tent_transform_formula
  rw [←hfun]
  exact realTransform_inv tent_integrable (by rw [hfun]; exact squaredSinc_integrable) tent_cont tent_even x

#print axioms squaredSinc_transform
end
end CohnElkies
