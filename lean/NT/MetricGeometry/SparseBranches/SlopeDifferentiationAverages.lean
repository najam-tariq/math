import NT.MetricGeometry.SparseBranches.ResidualHorizontalControl
import NT.MetricGeometry.SparseBranches.LocalPoincare
import Mathlib.MeasureTheory.Covering.DensityTheorem

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace SparseBranching
noncomputable section

lemma baseSlopeField_integrable {f : TowerLimit→ℝ} (hf : Continuous f) (K : ℝ≥0) :
    Integrable (baseSlopeField f K) limitLaw :=
  Integrable.of_bound (baseSlopeField_measurable hf K).aestronglyMeasurable K
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact baseSlopeField_abs_le f K p)

theorem slope_closedAverage_tendsto_zero {D : TowerLimit→ℝ}
    (hD : Integrable D limitLaw) : ∀ᵐ p ∂limitLaw,
      Tendsto (fun r : ℝ =>
        (∫⁻ y in Metric.closedBall p r, ‖D y-D p‖ₑ ∂limitLaw)/
        limitLaw (Metric.closedBall p r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let V := IsUnifLocDoublingMeasure.vitaliFamily limitLaw (1:ℝ)
  filter_upwards [V.ae_tendsto_lintegral_enorm_sub_div hD.locallyIntegrable] with p hp
  have ht : Tendsto (fun r : ℝ => Metric.closedBall p r) (𝓝[>] (0:ℝ)) (V.filterAt p) := by
    apply IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt limitLaw
      (K:=(1:ℝ)) (fun _ : ℝ => p) id tendsto_id
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
    exact Metric.mem_closedBall_self (by simpa only [one_mul,id_eq] using (mem_Ioi.mp hr).le)
  exact hp.comp ht

def averagedSlopeDeviation (D : TowerLimit→ℝ) (p : TowerLimit) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |D y-D p| ∂ballAverageMeasure p r

lemma averagedSlopeDeviation_le_closed (D : TowerLimit→ℝ) (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    averagedSlopeDeviation D p r≤128*
      ((∫⁻ y in Metric.closedBall p r, ‖D y-D p‖ₑ ∂limitLaw)/limitLaw (Metric.closedBall p r)) := by
  let B := Metric.ball p r
  let S := Metric.closedBall p r
  let a := limitLaw B
  let b := limitLaw S
  let g (y : TowerLimit) := ‖D y-D p‖ₑ
  have ha0 : a≠0 := originalBallMass_ne_zero p hr
  have hat : a≠∞ := measure_ne_top _ _
  have hb0 : b≠0 := ((limitLaw_open_ball_pos p hr).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'
  have hbt : b≠∞ := measure_ne_top _ _
  have hc : b≤128*a := (measure_mono (Metric.closedBall_subset_ball (by linarith only [hr] :
    r<2*r) : S⊆Metric.ball p (2*r))).trans (limitLaw_openBall_doubling p hr)
  have hmul : a⁻¹*b≤128 := by
    refine (mul_le_mul_right hc a⁻¹).trans_eq ?_
    rw [mul_left_comm,ENNReal.inv_mul_cancel ha0 hat,mul_one]
  have he (y : TowerLimit) : ENNReal.ofReal |D y-D p|=g y := by
    rw [← Real.norm_eq_abs,ofReal_norm_eq_enorm]
  unfold averagedSlopeDeviation
  simp_rw [he,ballAverageMeasure_eq,lintegral_smul_measure,smul_eq_mul]
  change a⁻¹*(∫⁻ y in B,g y ∂limitLaw)≤128*((∫⁻ y in S,g y ∂limitLaw)/b)
  rw [div_eq_mul_inv]
  calc
    _ ≤ a⁻¹*(∫⁻ y in S,g y ∂limitLaw) :=
      mul_le_mul_right (lintegral_mono_set Metric.ball_subset_closedBall) _
    _ = (a⁻¹*b)*((∫⁻ y in S,g y ∂limitLaw)*b⁻¹) := by
      rw [show (a⁻¹*b)*((∫⁻ y in S,g y ∂limitLaw)*b⁻¹)=
          (b*b⁻¹)*(a⁻¹*(∫⁻ y in S,g y ∂limitLaw)) by ac_rfl,
        ENNReal.mul_inv_cancel hb0 hbt,one_mul]
    _ ≤ _ := mul_le_mul_left hmul _

theorem slope_openAverage_tendsto_zero {D : TowerLimit→ℝ}
    (hD : Integrable D limitLaw) : ∀ᵐ p ∂limitLaw,
      Tendsto (averagedSlopeDeviation D p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [slope_closedAverage_tendsto_zero hD] with p hp
  have ht := ENNReal.Tendsto.const_mul (a:=(128:ℝ≥0∞)) hp (Or.inr (by simp))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ≥0∞))) ht (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  exact averagedSlopeDeviation_le_closed D p hr

def scaledMeanOscillation (F : TowerLimit→ℝ) (p : TowerLimit) (r : ℝ) : ℝ≥0∞ :=
  meanOscillation p r F/ENNReal.ofReal r

lemma positiveRadius_dilate_tendsto {c : ℝ} (hc : 0<c) :
    Tendsto (fun r : ℝ => c*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have ht : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_id
  refine ⟨?_,?_⟩
  · simpa only [Function.id_def,mul_zero] using (tendsto_const_nhds (x:=c)).mul ht
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
    exact mul_pos hc hr

/-- At almost every centre the mean oscillation of the residual
after subtracting the horizontal slope is little-o of the radius. -/
theorem residual_scaledMeanOscillation_zero_ae {f : TowerLimit→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∀ᵐ p ∂limitLaw,
      Tendsto (scaledMeanOscillation (slopeResidual f (baseSlopeField f K p)) p)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let D := baseSlopeField f K
  filter_upwards [slope_openAverage_tendsto_zero (baseSlopeField_integrable hf.continuous K)] with p hp
  let A : ℝ≥0∞ := (3604480:ℝ≥0∞)*128^6
  have hA : A≠∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have hdil := positiveRadius_dilate_tendsto (c:=64) (by norm_num)
  have ht := ENNReal.Tendsto.const_mul (a:=A) (hp.comp hdil) (Or.inr hA)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ≥0∞))) ht (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  have hpos : 0<r := hr
  have hR0 : ENNReal.ofReal r≠0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hRtop : ENNReal.ofReal r≠∞ := ENNReal.ofReal_ne_top
  have hb := horizontal_meanOscillation_bound
    (slopeResidual_lipschitz hf (D p)).continuous (residual_horizontalControl hf (D p)) p hpos
  change meanOscillation p r (slopeResidual f (D p))≤
    A*ENNReal.ofReal r*averagedSlopeDeviation D p (64*r) at hb
  unfold scaledMeanOscillation
  rw [div_eq_mul_inv]
  refine (mul_le_mul_left hb _).trans_eq ?_
  calc
    _ = (ENNReal.ofReal r*(ENNReal.ofReal r)⁻¹)*(A*averagedSlopeDeviation D p (64*r)) := by ac_rfl
    _ = _ := by
      rw [ENNReal.mul_inv_cancel hR0 hRtop,one_mul]
      rfl

#print axioms slope_openAverage_tendsto_zero
#print axioms residual_scaledMeanOscillation_zero_ae

end
end SparseBranching
