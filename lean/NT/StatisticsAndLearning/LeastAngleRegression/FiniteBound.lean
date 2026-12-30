import NT.StatisticsAndLearning.LeastAngleRegression.SelectExact
import NT.StatisticsAndLearning.LeastAngleRegression.ResponseNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace LastLasso

open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

private def smallSigma : ℝ := 1/1000000

private theorem smallSigma_pos : 0<smallSigma := by norm_num [smallSigma]

private theorem noise_radius_sq_integral : (∫ z, radius z^2 ∂gaussianNoise)=5 := by
  have hs (i : Fin 5) : (∫ z : Five, z i^2 ∂gaussianNoise)=1 := by
    have hm : gaussianNoise.map (fun z : Five => z i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin 5 => gaussianReal 0 1) i).map_eq
    have hvar : Var[(fun z : Five => z i); gaussianNoise]=1 := calc
      _ = Var[id; gaussianNoise.map (fun z : Five => z i)] := by
        rw [variance_map measurable_id.aemeasurable (measurable_pi_apply i).aemeasurable]
        rfl
      _ = _ := by rw [hm,variance_id_gaussianReal]; norm_num
    rw [variance_of_integral_eq_zero (measurable_pi_apply i).aemeasurable (noise_mean i)] at hvar
    exact hvar
  simp_rw [radius_sq]
  unfold sqNorm5
  rw [integral_finset_sum _ (fun i _ =>
    (memLp_two_iff_integrable_sq (noise_memLp i).aestronglyMeasurable).mp (noise_memLp i))]
  simp [hs]

private theorem integrable_radius_sq : Integrable (fun z => radius z^2) gaussianNoise := by
  simp_rw [radius_sq]
  exact integrable_noise_sq

private theorem radius_pointwise (z : Five) : radius z≤1+radius z^2 := by
  nlinarith only [sq_nonneg (radius z-1)]

private theorem integrable_radius : Integrable radius gaussianNoise := by
  apply ((integrable_const (1:ℝ)).add integrable_radius_sq).mono radius_continuous.measurable.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖radius z‖ ≤ ‖1+radius z^2‖
  simpa only [Real.norm_eq_abs,abs_of_nonneg (radius_nonneg z),
    abs_of_nonneg (by positivity : 0≤1+radius z^2)] using radius_pointwise z

private theorem noise_radius_integral_le : (∫ z, radius z ∂gaussianNoise)≤6 := by
  have h := integral_mono integrable_radius ((integrable_const (1:ℝ)).add integrable_radius_sq) radius_pointwise
  change (∫ z, radius z ∂gaussianNoise) ≤ ∫ z, 1+radius z^2 ∂gaussianNoise at h
  rw [integral_add (integrable_const (1:ℝ)) integrable_radius_sq,
    noise_radius_sq_integral,integral_const] at h
  norm_num at h
  exact h

private theorem radius_selected_growth (y : Five) :
    radius (globallySelectedFit y)≤2*radius y := by
  have h := globallySelectedFit_compatible.growth y
  rw [← radius_sq,← radius_sq] at h
  have he : radius (globallySelectedFit y)^2≤(2*radius y)^2 := by linarith only [h]
  simpa [abs_of_nonneg (radius_nonneg _)] using
    abs_le_of_sq_le_sq he (mul_nonneg (by norm_num) (radius_nonneg y))

private theorem shifted_delta_radius (z : Five) :
    radius (shifted smallSigma z-mean0)≤smallSigma*(1+radius z) := by
  have he : shifted smallSigma z-mean0=smallSigma•(unitNormal+z) := by
    unfold shifted
    abel
  rw [he,radius_scale,abs_of_pos smallSigma_pos]
  apply mul_le_mul_of_nonneg_left _ smallSigma_pos.le
  simpa [unitNormal_radius] using radius_triangle unitNormal z

private theorem shifted_radius (z : Five) :
    radius (shifted smallSigma z)≤4+smallSigma*(1+radius z) := by
  have h := radius_triangle mean0 (smallSigma•(unitNormal+z))
  have hg := mul_le_mul_of_nonneg_left (radius_triangle unitNormal z) smallSigma_pos.le
  rw [unitNormal_radius] at hg
  rw [radius_scale,abs_of_pos smallSigma_pos] at h
  change radius (shifted smallSigma z)≤radius mean0+smallSigma*radius (unitNormal+z) at h
  linarith only [h,hg,center_radius_le]

private theorem limit_radius (z : Five) : radius (limitFit z)≤3 := by
  unfold limitFit
  split
  · exact upper_radius_at_center
  · exact lower_radius_at_center

private def scaledObserved (z : Five) : ℝ := dot5 (globallySelectedFit (shifted smallSigma z)) z
private def scaledLimit (z : Five) : ℝ := dot5 (limitFit z) z

private theorem scaledObserved_integrable : Integrable scaledObserved gaussianNoise := by
  unfold scaledObserved dot5
  apply integrable_finset_sum
  intro j _
  exact (selection_memLp _ globallySelectedFit_compatible smallSigma j).integrable_mul (noise_memLp j)

private theorem scaledLimit_integrable : Integrable scaledLimit gaussianNoise := by
  have hsignal : Continuous (fun z : Five => 1+dot5 unitNormal z) := by unfold dot5; fun_prop
  have hset : MeasurableSet {z : Five | 0<1+dot5 unitNormal z} :=
    measurableSet_lt measurable_const hsignal.measurable
  have hm : Measurable limitFit := Measurable.ite hset measurable_const measurable_const
  have hd : Measurable scaledLimit := by
    unfold scaledLimit dot5
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hm).mul (measurable_pi_apply j))
  apply (integrable_radius.const_mul 3).mono hd.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have hh := (absolute_dot_le (limitFit z) z).trans
    (mul_le_mul_of_nonneg_right (limit_radius z) (radius_nonneg z))
  change ‖scaledLimit z‖≤‖3*radius z‖
  simpa only [scaledLimit,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (radius_nonneg z) : 0≤3*radius z)] using hh

private theorem dot_diff (u v z : Five) :
    dot5 u z-dot5 v z=dot5 (u-v) z := by
  simp [dot5,sub_mul,Finset.sum_sub_distrib]

private def errorEnvelope (z : Five) : ℝ :=
  10*smallSigma*(radius z+radius z^2)+(12/9000+2*smallSigma)*radius z^2

private theorem error_bound_ae :
    ∀ᵐ z ∂gaussianNoise, |scaledObserved z-scaledLimit z|≤errorEnvelope z := by
  filter_upwards [no_switch_ties] with z hz
  set r := radius z
  have hr : 0≤r := radius_nonneg z
  by_cases hc : r≤9000
  · have hrad : radius (shifted smallSigma z-mean0)<1/100 := by
      have he := shifted_delta_radius z
      unfold smallSigma at he ⊢
      change radius z≤9000 at hc
      linarith only [he,hc]
    have hball : sqNorm5 (shifted smallSigma z-mean0)<1/10000 := by
      rw [← radius_sq]
      have hp := sq_lt_sq' (show -(1/100:ℝ)<radius (shifted smallSigma z-mean0) by
        linarith only [radius_nonneg (shifted smallSigma z-mean0)]) hrad
      norm_num at hp ⊢
      exact hp
    have hlocal : radius (globallySelectedFit (shifted smallSigma z)-limitFit z)≤
        10*radius (shifted smallSigma z-mean0) := by
      by_cases hp : 0<1+dot5 unitNormal z
      · have hside : 0<dot5 unitNormal (shifted smallSigma z) := by
          rw [shifted_signal]
          exact mul_pos smallSigma_pos hp
        rw [globallySelectedFit_compatible.upper _ hball hside]
        simpa [limitFit,hp] using upper_radius_lipschitz mean0 (shifted smallSigma z)
      · have hn : 1+dot5 unitNormal z<0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        have hside : dot5 unitNormal (shifted smallSigma z)<0 := by
          rw [shifted_signal]
          exact mul_neg_of_pos_of_neg smallSigma_pos hn
        rw [globallySelectedFit_compatible.lower _ hball hside]
        simpa [limitFit,hp] using lower_radius_lipschitz mean0 (shifted smallSigma z)
    have hb := (absolute_dot_le (globallySelectedFit (shifted smallSigma z)-limitFit z) z).trans
      (mul_le_mul_of_nonneg_right hlocal hr)
    have hh := mul_le_mul_of_nonneg_right (shifted_delta_radius z) (show 0≤10*r by positivity)
    unfold scaledObserved scaledLimit errorEnvelope
    rw [dot_diff]
    have htail : 0≤(12/9000+2*smallSigma)*r^2 :=
      mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) smallSigma_pos.le)) (sq_nonneg r)
    simp only [r] at hh htail
    nlinarith only [hb,hh,htail]
  · have ht : 9000<r := lt_of_not_ge hc
    have ho := (absolute_dot_le (globallySelectedFit (shifted smallSigma z)) z).trans
      (mul_le_mul_of_nonneg_right (radius_selected_growth _) hr)
    have hl := (absolute_dot_le (limitFit z) z).trans
      (mul_le_mul_of_nonneg_right (limit_radius z) hr)
    have ha := abs_sub (scaledObserved z) (scaledLimit z)
    have hu := mul_le_mul_of_nonneg_right (shifted_radius z) (show 0≤2*r by positivity)
    have hmark := mul_le_mul_of_nonneg_left ht.le (show 0≤(12/9000:ℝ)*r by positivity)
    have hw : 0≤10*smallSigma*(r+r^2) :=
      mul_nonneg (mul_nonneg (by norm_num) smallSigma_pos.le) (add_nonneg hr (sq_nonneg r))
    unfold scaledObserved scaledLimit at ha ⊢
    unfold errorEnvelope
    simp only [r] at hu hmark hw hr
    unfold smallSigma at hu hw ho ha ⊢
    nlinarith only [ho,hl,ha,hu,hmark,hw,hr]

private theorem envelope_integral :
    (∫ z, errorEnvelope z ∂gaussianNoise) ≤ (7:ℝ)/1000 := by
  unfold errorEnvelope
  have hA : Integrable (fun z => 10*smallSigma*(radius z+radius z^2)) gaussianNoise :=
    (integrable_radius.add integrable_radius_sq).const_mul _
  have hB : Integrable (fun z => (12/9000+2*smallSigma)*radius z^2) gaussianNoise :=
    integrable_radius_sq.const_mul _
  rw [integral_add hA hB,integral_const_mul,integral_const_mul,
      integral_add integrable_radius integrable_radius_sq,noise_radius_sq_integral]
  have h := mul_le_mul_of_nonneg_left noise_radius_integral_le
    (mul_nonneg (by norm_num : (0:ℝ)≤10) smallSigma_pos.le)
  unfold smallSigma at h ⊢
  linarith only [h]

private theorem scaled_error :
    |(∫ z, scaledObserved z ∂gaussianNoise)-(∫ z, scaledLimit z ∂gaussianNoise)| ≤ (7:ℝ)/1000 := by
  have hh : Integrable errorEnvelope gaussianNoise :=
    ((integrable_radius.add integrable_radius_sq).const_mul _).add (integrable_radius_sq.const_mul _)
  rw [← integral_sub scaledObserved_integrable scaledLimit_integrable]
  exact abs_integral_le_integral_abs.trans ((integral_mono_ae
    (scaledObserved_integrable.sub scaledLimit_integrable).abs hh error_bound_ae).trans envelope_integral)

private theorem density_lower :
    (1:ℝ)/30 < (4/(5*Real.sqrt 10))*gaussianPDFReal 0 1 (-1) := by
  have hπ : Real.sqrt (2*Real.pi) < 3 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<3)).2
    linarith only [Real.pi_lt_four]
  have h10 : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<4)).2 (by norm_num)
  have he : (1:ℝ)/2<Real.exp (-(1/2:ℝ)) := by
    have hsq : Real.exp (1/2:ℝ)^2=Real.exp 1 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    have hh : Real.exp (1/2:ℝ)<2 := by
      nlinarith only [hsq,Real.exp_one_lt_three,Real.exp_pos (1/2:ℝ),sq_nonneg (Real.exp (1/2:ℝ)-2)]
    rw [Real.exp_neg]
    rw [← one_div (Real.exp (1/2:ℝ))]
    apply (lt_div_iff₀ (Real.exp_pos _)).2
    linarith only [hh]
  have hcoef : (1:ℝ)/5<4/(5*Real.sqrt 10) :=
    (lt_div_iff₀ (by positivity)).2 (by linarith only [h10])
  have hd : (1:ℝ)/6<gaussianPDFReal 0 1 (-1) := by
    have hf : gaussianPDFReal 0 1 (-1)=Real.exp (-(1/2:ℝ))/Real.sqrt (2*Real.pi) := by
      unfold gaussianPDFReal
      norm_num [div_eq_mul_inv,mul_comm]
    rw [hf,lt_div_iff₀ (by positivity)]
    linarith only [he,hπ]
  have hp := mul_lt_mul'' hcoef hd (by norm_num : (0:ℝ)≤1/5)
    (by norm_num : (0:ℝ)≤1/6)
  norm_num at hp
  exact hp

/-- The manuscript's specific experiment at `σ=10⁻⁶` has more than
25,000 covariance degrees of freedom, with the global exact-size
selection verified separately by `globallySelected_exact_ae`. -/
theorem lastTwo_covariance_gt_25000 :
    25000 < covarianceDegrees globallySelectedFit (1/1000000) := by
  change 25000 < covarianceDegrees globallySelectedFit smallSigma
  rw [covariance_eq_noise_moment _ globallySelectedFit_compatible smallSigma_pos,lt_div_iff₀ smallSigma_pos]
  change 25000*smallSigma < ∫ z, scaledObserved z ∂gaussianNoise
  have hh := (abs_le.mp scaled_error).1
  change -((7:ℝ)/1000) ≤ (∫ z, scaledObserved z ∂gaussianNoise)-
    (∫ z, dot5 (limitFit z) z ∂gaussianNoise) at hh
  rw [exact_limit_expectation] at hh
  unfold smallSigma
  linarith only [hh,density_lower]

#print axioms lastTwo_covariance_gt_25000

end
end LastLasso
