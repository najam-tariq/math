import Witness.LanfordFlipReadout

namespace FeigenbaumTangency

open Filter
open scoped Topology
noncomputable section

private theorem joint_continuous_from_coefficient_bound (F : WienerCoeffs→ℝ→ℝ)
    (p : WienerCoeffs) {x : ℝ} (hx : |x|<1)
    (hc : ContinuousAt (F p) x)
    (hLip : ∀ (q : WienerCoeffs) (y : ℝ), |y|<1 → |F q y-F p y|≤2*‖q-p‖) :
    ContinuousAt (fun z : WienerCoeffs×ℝ => F z.1 z.2) (p,x) := by
  change Tendsto (fun z : WienerCoeffs×ℝ => F z.1 z.2) (𝓝 (p,x)) (𝓝 (F p x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpc : Tendsto (Prod.fst : WienerCoeffs×ℝ→WienerCoeffs) (𝓝 (p,x)) (𝓝 p) :=
    continuous_fst.continuousAt
  have hyc : Tendsto (Prod.snd : WienerCoeffs×ℝ→ℝ) (𝓝 (p,x)) (𝓝 x) :=
    continuous_snd.continuousAt
  have hpc' := Metric.tendsto_nhds.mp hpc (ε/4) (by positivity)
  have hyc' := Metric.tendsto_nhds.mp (hc.tendsto.comp hyc) (ε/2) (by positivity)
  have hbox := hyc.eventually (continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx))
  filter_upwards [hpc',hyc',hbox] with z hq hy hI
  change dist (F p z.2) (F p x) < ε/2 at hy
  change |z.2|<1 at hI
  rw [dist_eq_norm] at hq
  rw [Real.dist_eq] at hy ⊢
  have h := hLip z.1 z.2 hI
  apply (abs_sub_le _ (F p z.2) _).trans_lt
  linarith only [h,hy,hq]

theorem lanford_coefficient_map_joint_continuousAt (p : WienerCoeffs) {x : ℝ}
    (hx : |x|<1) :
    ContinuousAt (fun z : WienerCoeffs×ℝ => lanfordRealCoeffMap z.1 z.2) (p,x) := by
  refine joint_continuous_from_coefficient_bound lanfordRealCoeffMap p hx
    (lanfordRealCoeffMap_analyticAt p hx.le).continuousAt ?_
  intro q y hy
  have hy2 : y^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  have h := (lanford_coeff_value_slope_errors q p hy).1
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hy2] : (2:ℝ)/5*y^2≤2) (norm_nonneg _))

theorem lanford_coefficient_slope_joint_continuousAt (p : WienerCoeffs) {x : ℝ}
    (hx : |x|<1) :
    ContinuousAt (fun z : WienerCoeffs×ℝ => deriv (lanfordRealCoeffMap z.1) z.2) (p,x) := by
  refine joint_continuous_from_coefficient_bound (fun p => deriv (lanfordRealCoeffMap p)) p hx
    (lanfordRealCoeffMap_analyticAt p hx.le).deriv.continuousAt ?_
  intro q y hy
  have hy3 : |y|^3≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy.le 3
  have h := (lanford_coeff_value_slope_errors q p hy).2
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hy.le,hy3] :
    (4:ℝ)/5*|y|+(4:ℝ)/5*|y|^3≤2) (norm_nonneg _))

#print axioms lanford_coefficient_map_joint_continuousAt
#print axioms lanford_coefficient_slope_joint_continuousAt
end
end FeigenbaumTangency
