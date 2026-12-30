import NT.StatisticsAndLearning.LeastAngleRegression.StrictExit
import NT.StatisticsAndLearning.LeastAngleRegression.FiniteBound
import NT.StatisticsAndLearning.LeastAngleRegression.GaussianCovariance

namespace LastLasso

open Set Filter Finset MeasureTheory
open scoped Topology BigOperators

noncomputable section

def noisyAt (σ : ℝ) (z : Five) (x : FamilyPoint) : FamilyPoint :=
  (x.1,x.2+σ•z)

def familyPrediction (x : FamilyPoint) : Five := fit x.1.1 (familySelected x)

theorem familyPrediction_measurable : Measurable familyPrediction :=
  continuous_fitFor.measurable.comp
    (((continuous_subtype_val.comp continuous_fst).measurable : Measurable
      (fun x : FamilyPoint => x.1.1)).prodMk familySelected_measurable)

theorem familyPrediction_growth (x : FamilyPoint) :
    sqNorm5 (familyPrediction x)≤4*sqNorm5 x.2 := by
  have hR := residual_squares_le _ _ _ _ (familyPenalty_nonneg x) (familySelected_fit x)
  change sqNorm5 (residual x.1.1 x.2 (familySelected x))≤sqNorm5 x.2 at hR
  have hsub : familyPrediction x=x.2+(-1:ℝ)•residual x.1.1 x.2 (familySelected x) := by
    funext i
    change fit x.1.1 (familySelected x) i=x.2 i+(-1:ℝ)*(x.2 i-fit x.1.1 (familySelected x) i)
    ring
  rw [hsub]
  have he := sqNorm_add_le x.2 ((-1:ℝ)•residual x.1.1 x.2 (familySelected x))
  rw [sqNorm_smul] at he
  linarith only [he,hR]

def familyNoiseMoment (σ : ℝ) (x : FamilyPoint) : ℝ :=
  ∫ z, dot5 (familyPrediction (noisyAt σ z x)) z ∂gaussianNoise

def shiftedMean (σ : ℝ) : Five := mean0+σ•unitNormal

theorem noisyAt_design (σ : ℝ) (z : Five) :
    noisyAt σ z (atDesign (shiftedMean σ))=atDesign (shifted σ z) := by
  simp [noisyAt,atDesign,shiftedMean,shifted,smul_add,add_assoc]

theorem familyPrediction_design (y : Five) :
    familyPrediction (atDesign y)=globallySelectedFit y := by
  change fit design (familySelected (atDesign y))=fit design (selectedCoefficients (scores y))
  rw [familySelected_design]

theorem familyNoiseMoment_design (σ : ℝ) :
    familyNoiseMoment σ (atDesign (shiftedMean σ)) =
      ∫ z, dot5 (globallySelectedFit (shifted σ z)) z ∂gaussianNoise := by
  simp [familyNoiseMoment,noisyAt_design,familyPrediction_design]

private theorem familyPrediction_continuousAt {x : FamilyPoint}
    (hx : ContinuousAt familySelected x) : ContinuousAt familyPrediction x := by
  have hD : ContinuousAt (fun z : FamilyPoint => z.1.1) x :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  exact continuous_fitFor.continuousAt.comp (hD.prodMk hx)

private theorem familyMoment_dom (x : FamilyPoint) (z : Five) :
    |dot5 (familyPrediction x) z|≤sqNorm5 x.2+sqNorm5 z := by
  have hc : (dot5 (familyPrediction x) z)^2≤sqNorm5 (familyPrediction x)*sqNorm5 z :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) (familyPrediction x) z
  have hn (y : Five) : 0≤sqNorm5 y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_right (familyPrediction_growth x) (hn z)
  apply abs_le_of_sq_le_sq _ (add_nonneg (hn x.2) (hn z))
  nlinarith only [hc,hu,sq_nonneg (sqNorm5 x.2-sqNorm5 z)]

theorem familyNoiseMoment_continuousAt {σ : ℝ} (hσ : 0<σ) :
    ContinuousAt (familyNoiseMoment σ) (atDesign (shiftedMean σ)) := by
  let x0 := atDesign (shiftedMean σ)
  let A := 2*(sqNorm5 x0.2+1)
  let D := 2*σ^2+1
  have hsq : Continuous sqNorm5 := by unfold sqNorm5; fun_prop
  have hμ : ∀ᶠ x : FamilyPoint in 𝓝 x0, sqNorm5 x.2 < sqNorm5 x0.2+1 :=
    ((hsq.comp continuous_snd).continuousAt.eventually_lt continuous_const.continuousAt (by
      change sqNorm5 x0.2<sqNorm5 x0.2+1
      linarith))
  apply tendsto_integral_filter_of_dominated_convergence (fun z => A+D*sqNorm5 z)
  · apply Eventually.of_forall
    intro x
    have hnoise : Continuous (fun z : Five => noisyAt σ z x) := by
      unfold noisyAt
      fun_prop
    have hm := familyPrediction_measurable.comp hnoise.measurable
    apply Measurable.aestronglyMeasurable
    unfold dot5
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hm).mul (measurable_pi_apply j))
  · filter_upwards [hμ] with x hx
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    have he := familyMoment_dom (noisyAt σ z x) z
    have hg := sqNorm_add_le x.2 (σ•z)
    rw [sqNorm_smul] at hg
    change |dot5 (familyPrediction (noisyAt σ z x)) z|≤sqNorm5 (x.2+σ•z)+sqNorm5 z at he
    unfold A D
    linarith only [hx,he,hg]
  · exact (integrable_const _).add (integrable_noise_sq.const_mul _)
  · filter_upwards [familySelected_continuous_ae hσ] with z hz
    rw [← noisyAt_design] at hz
    have hc : Continuous (noisyAt σ z) := by unfold noisyAt; fun_prop
    have hf := (familyPrediction_continuousAt hz).comp hc.continuousAt
    have hd : Continuous (fun y : Five => dot5 y z) := by unfold dot5; fun_prop
    exact hd.continuousAt.tendsto.comp hf.tendsto

/-- At the explicit positive variance, the scaled noise moment stays
above the 25,000 threshold in a neighborhood of the archived full design
and mean. -/
theorem threshold_family_moment_near :
    ∀ᶠ x in 𝓝 (atDesign (shiftedMean (1/1000000))),
      (25000:ℝ)*(1/1000000)<familyNoiseMoment (1/1000000) x := by
  have hσ : (0:ℝ)<1/1000000 := by norm_num
  have hh := lastTwo_covariance_gt_25000
  rw [covariance_eq_noise_moment _ globallySelectedFit_compatible hσ,lt_div_iff₀ hσ,
    ← familyNoiseMoment_design] at hh
  exact (familyNoiseMoment_continuousAt hσ).eventually_const_lt hh

def familyCovariance (σ : ℝ) (x : FamilyPoint) : ℝ :=
  covarianceAffine x.2 σ (fun z => familyPrediction (noisyAt σ z x))

theorem familyCovariance_eq_moment {σ : ℝ} (hσ : 0<σ) (x : FamilyPoint) :
    familyCovariance σ x=familyNoiseMoment σ x/σ := by
  have hN : Continuous (fun z : Five => noisyAt σ z x) := by unfold noisyAt; fun_prop
  exact covarianceAffine_eq_noise x.2 hσ _ (familyPrediction_measurable.comp hN.measurable)
    (fun z => familyPrediction_growth (noisyAt σ z x))

theorem familyCovariance_gt_25000_near :
    ∀ᶠ x in 𝓝 (atDesign (shiftedMean (1/1000000))),
      25000 < familyCovariance (1/1000000) x := by
  have hσ : (0:ℝ)<1/1000000 := by norm_num
  filter_upwards [threshold_family_moment_near] with x hx
  rw [familyCovariance_eq_moment hσ,lt_div_iff₀ hσ]
  exact hx

#print axioms familyCovariance_gt_25000_near

#print axioms familyNoiseMoment_continuousAt
#print axioms threshold_family_moment_near

end
end LastLasso
