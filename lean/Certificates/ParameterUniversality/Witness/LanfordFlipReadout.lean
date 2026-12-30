import Witness.LanfordRealTangentBridge

namespace FeigenbaumTangency

open Filter Set Function
open scoped Topology
noncomputable section

private theorem squared_le {x : ℝ} (hx : |x|≤1) :
    |(x^2-1)/(5/2)|≤(2:ℝ)/5 := by
  have h : x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [abs_le]
  exact ⟨by linarith only [sq_nonneg x],by linarith only [h]⟩

set_option maxHeartbeats 1600000 in
private theorem series_value_and_slope (a : WienerCoeffs) {z : ℝ} (hz : |z|≤(2:ℝ)/5) :
    |lanfordSeries (a 0) (fun n => a (n+1)) z|≤(2:ℝ)/5*‖a‖ ∧
    |deriv (lanfordSeries (a 0) (fun n => a (n+1))) z|≤‖a‖ := by
  have hs := wiener_abs_tail_summable a
  have hMass : ‖a‖=|a 0|+∑' n, |a (n+1)| :=
    (wiener_norm_eq a).trans (wiener_abs_summable a).tsum_eq_zero_add
  have hv := lanfordSeries_value_bound (u:=a 0) hs hz
  have hh := abs_add_le (lanfordSeries (a 0) (fun n => a (n+1)) z-a 0/10) (a 0/10)
  rw [sub_add_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)] at hh
  have h0 := abs_nonneg (a 0)
  refine ⟨?_,(lanfordSeries_derivative_bound hs hz).trans ?_⟩
  · rw [hMass]
    linarith only [hh,hv,h0]
  · rw [hMass]
    linarith only [h0]

private theorem map_diff_at (p q : WienerCoeffs) {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffMap p x-lanfordRealCoeffMap q x =
      -x^2*lanfordSeries ((p-q) 0) (fun n => (p-q) (n+1)) ((x^2-1)/(5/2)) := by
  have he : lanfordRealCoeffMap p x-lanfordRealCoeffMap q x=lanfordRealCoeffMap (p-q) x-1 := by
    rw [lanfordRealCoeffMap_eq_affine p hx,lanfordRealCoeffMap_eq_affine q hx,
      lanfordRealCoeffMap_eq_affine (p-q) hx,map_sub]
    ring
  rw [he]
  change lanfordWienerRealMap (lanfordUnweight (p-q)) x-1=_
  rw [lanfordUnweight_real_old (p:=p-q) hx,lanfordRawMap]
  ring

/-- A weighted coefficient enclosure controls the value and the
spatial derivative at the same interior point. The derivative error
shrinks at the critical point; it is not estimated by a global coarse
norm on the return. -/
theorem lanford_coeff_value_slope_errors (p q : WienerCoeffs) {x : ℝ} (hx : |x|<1) :
    |lanfordRealCoeffMap p x-lanfordRealCoeffMap q x| ≤ ((2:ℝ)/5*x^2)*‖p-q‖ ∧
    |deriv (lanfordRealCoeffMap p) x-deriv (lanfordRealCoeffMap q) x| ≤
      (((4:ℝ)/5)*|x|+((4:ℝ)/5)*|x|^3)*‖p-q‖ := by
  let F := fun y : ℝ => (y^2-1)/(5/2)
  let S := lanfordSeries ((p-q) 0) fun n => (p-q) (n+1)
  have hF : HasDerivAt F ((4:ℝ)/5*x) x := by
    convert (((hasDerivAt_id x).pow 2).sub_const 1).div_const ((5:ℝ)/2) using 1 <;> simp <;> ring
  have hS : HasDerivAt S (deriv S (F x)) (F x) :=
    (lanfordSeries_analyticAt (u:=(p-q) 0) (wiener_abs_tail_summable (p-q))
      ((squared_le hx.le).trans_lt (by norm_num))).differentiableAt.hasDerivAt
  have hg := (((hasDerivAt_id x).pow 2).neg).mul (hS.comp x hF)
  have hEq : (fun y => lanfordRealCoeffMap p y-lanfordRealCoeffMap q y) =ᶠ[𝓝 x]
      (fun y => -y^2*S (F y)) :=
    (continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)).mono
      fun y hy => map_diff_at p q hy.le
  have hD := (hg.congr_of_eventuallyEq hEq).deriv
  change deriv (lanfordRealCoeffMap p - lanfordRealCoeffMap q) x=_ at hD
  rw [deriv_sub
    (lanfordRealCoeffMap_analyticAt p hx.le).differentiableAt
    (lanfordRealCoeffMap_analyticAt q hx.le).differentiableAt] at hD
  have hFormula : deriv (lanfordRealCoeffMap p) x-deriv (lanfordRealCoeffMap q) x =
      -(2*x)*S (F x) - ((4:ℝ)/5*x^3)*deriv S (F x) := by
    rw [hD]
    simp
    ring
  obtain ⟨hval,hslope⟩ := series_value_and_slope (p-q) (squared_le hx.le)
  refine ⟨?_,?_⟩
  · rw [map_diff_at p q hx.le,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg x)]
    change x^2*|S (F x)|≤_
    exact (mul_le_mul_of_nonneg_left hval (sq_nonneg x)).trans_eq (by ring)
  · rw [hFormula]
    calc
      _ ≤ |-(2*x)*S (F x)| + |((4:ℝ)/5*x^3)*deriv S (F x)| := abs_sub _ _
      _ = (2*|x|)*|S (F x)| + (((4:ℝ)/5)*|x|^3)*|deriv S (F x)| := by
        rw [abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
          abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/5),abs_pow]
      _ ≤ (2*|x|)*((2:ℝ)/5*‖p-q‖) + (((4:ℝ)/5)*|x|^3)*‖p-q‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hval (by positivity))
          (mul_le_mul_of_nonneg_left hslope (by positivity))
      _ = _ := by ring

#print axioms lanford_coeff_value_slope_errors
end
end FeigenbaumTangency
