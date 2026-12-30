import Witness.LanfordThirdSlope
import Witness.LanfordFlipFiniteReadout

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter HigherSeries
open scoped Topology
noncomputable section

private theorem series_mass (p : WienerCoeffs) {z : ℝ} (hz : |z|≤(2:ℝ)/5) :
    let S := lanfordSeries (p 0) (fun n => p (n+1))
    |S z|≤ max (1/10:ℝ) |z| * ‖p‖ ∧ |deriv S z|≤‖p‖ ∧ |deriv (deriv S) z|≤3*‖p‖ := by
  intro S
  have hn := wiener_norm_tail_eq p
  have hs := wiener_abs_tail_summable p
  have hu : (∑' n, |p (n+1)|)≤‖p‖ := by rw [hn]; exact le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨?_,(lanfordSeries_derivative_bound hs hz).trans hu,
    (second_mass_bound hs hz).trans (by linarith only [hu])⟩
  have hz1 := hz.trans (by norm_num : (2:ℝ)/5≤1)
  have hT (n : ℕ) : ‖p (n+1)*z^(n+1)‖≤|z| * |p (n+1)| := by
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,pow_succ,mul_comm |z|]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz1))
      (abs_nonneg _)
  have hm := hs.mul_left |z|
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hT hm
  have hb := (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum hT hm)
  rw [Real.norm_eq_abs,tsum_mul_left] at hb
  unfold S lanfordSeries
  refine (abs_add_le _ _).trans ?_
  rw [hn,mul_add,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)]
  apply add_le_add
  · rw [div_eq_inv_mul,←one_div]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (tsum_nonneg fun _ => abs_nonneg _))

private theorem near_difference (p q : WienerCoeffs) {x : ℝ} (hx : |x|<1) :
    (fun t => lanfordRealCoeffMap p t-lanfordRealCoeffMap q t) =ᶠ[𝓝 x]
      fun t => lanfordRawMap ((p-q) 0) (fun j => (p-q) (j+1)) t-1 := by
  filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)] with y hy
  have hy' : |y|≤1 := le_of_lt hy
  rw [←lanfordUnweight_real_old (p:=p-q) hy']
  change _=lanfordRealCoeffMap (p-q) y-1
  rw [lanfordRealCoeffMap_eq_affine _ hy',lanfordRealCoeffMap_eq_affine q hy',
    lanfordRealCoeffMap_eq_affine (p-q) hy',map_sub]
  ring
/-- Spatial value, first and second derivative errors, with a separate
weight for the constant coefficient near the far end of the interval. -/
theorem chord_jet_bounds (p q : WienerCoeffs) {x m v E : ℝ}
    (hx : |x|<1) (hm : |x|≤ m) (hv : max (1/10:ℝ) |coord x|≤v) (he : ‖p-q‖≤E) :
    let F := lanfordRealCoeffMap p
    let G := lanfordRealCoeffMap q
    |F x-G x|≤ m^2*v*E ∧
    |deriv F x-deriv G x|≤(2*m*v+(4/5)*m^3)*E ∧
    |deriv (deriv F) x-deriv (deriv G) x|≤(4/5+4*m^2+48/25*m^4)*E := by
  intro F G
  let S := lanfordSeries ((p-q) 0) (fun n => (p-q) (n+1))
  let R := lanfordRawMap ((p-q) 0) (fun n => (p-q) (n+1))
  let z := coord x
  have h0 := (abs_nonneg _).trans hm
  have h1 := (norm_nonneg _).trans he
  have hx2 : x^2≤1 := by simpa using pow_le_one₀ (n:=2) (abs_nonneg x) hx.le
  have hz : |z|≤(2:ℝ)/5 := by
    unfold z coord
    rw [abs_le]
    constructor <;> linarith only [hx2,sq_nonneg x]
  have hs := wiener_abs_tail_summable (p-q)
  obtain ⟨hs0,hs1,hs2⟩ := series_mass (p-q) hz
  have hv0 : 0≤v := (abs_nonneg _).trans ((le_max_right _ _).trans hv)
  have hb0 : |S z|≤v*E := hs0.trans (mul_le_mul hv he (norm_nonneg _) hv0)
  have hb0' : |S z|≤2/5*E := hs0.trans (mul_le_mul (max_le (by norm_num) hz) he
    (norm_nonneg _) (by norm_num))
  have hb1 : |deriv S z|≤E := hs1.trans he
  have hb2 : |deriv (deriv S) z|≤3*E := hs2.trans (by linarith only [he])
  have hp := lanfordRealCoeffMap_analyticAt p hx.le
  have hq := lanfordRealCoeffMap_analyticAt q hx.le
  have hEq := near_difference p q hx
  have hd : deriv F x-deriv G x=deriv R x := by
    rw [←deriv_fun_sub hp.differentiableAt hq.differentiableAt,hEq.deriv_eq,deriv_sub_const]
  have hD : (fun t => deriv F t-deriv G t) =ᶠ[𝓝 x] deriv R := by
    filter_upwards [hEq.deriv,continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)]
      with t ht hti
    rw [deriv_fun_sub (lanfordRealCoeffMap_analyticAt p (le_of_lt hti)).differentiableAt
      (lanfordRealCoeffMap_analyticAt q (le_of_lt hti)).differentiableAt,deriv_sub_const] at ht
    exact ht
  have hd2 : deriv (deriv F) x-deriv (deriv G) x=deriv (deriv R) x := by
    rw [←deriv_fun_sub hp.deriv.differentiableAt hq.deriv.differentiableAt,hD.deriv_eq]
  have hxpow (n : ℕ) : |x^n|≤ m^n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hm _
  have hvEq : F x-G x= -(x^2*S z) := hEq.eq_of_nhds.trans (by unfold lanfordRawMap; unfold S z coord; ring)
  have hdEq : deriv R x= -(2*x*S z+(4/5)*x^3*deriv S z) := by
    refine (lanfordRawMap_hasDerivAt (u:=(p-q) 0) hs (hz.trans_lt (by norm_num))).deriv.trans ?_
    unfold S z coord
    ring
  have hdEq2 : deriv (deriv R) x= -(2*S z+4*x^2*deriv S z+(16/25)*x^4*deriv (deriv S) z) :=
    raw_second hs (hz.trans_lt (by norm_num))
  rw [hvEq,hd,hdEq,hd2,hdEq2,abs_neg,abs_neg,abs_neg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul (hxpow 2) hb0 (abs_nonneg _) (by positivity)
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4/5)]
    rw [add_mul,mul_assoc (2*m)]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hb0 (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (hxpow 3) (by norm_num)) hb1 (abs_nonneg _) (by positivity))
  · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_pos (by norm_num : (0:ℝ)<16/25)]
    rw [add_mul,add_mul]
    refine add_le_add (add_le_add (by linarith only [hb0']) ?_) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hxpow 2) (by norm_num)) hb1
        (abs_nonneg _) (by positivity)
    · refine (mul_le_mul (mul_le_mul_of_nonneg_left (hxpow 4) (by norm_num : (0:ℝ)≤16/25))
        hb2 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring

#print axioms chord_jet_bounds
end
end FeigenbaumTangency.LanfordFlipBox
