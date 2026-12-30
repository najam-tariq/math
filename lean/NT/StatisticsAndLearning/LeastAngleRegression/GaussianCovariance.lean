import NT.StatisticsAndLearning.LeastAngleRegression.GaussianSwitch

namespace LastLasso

open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

noncomputable section

/-- Equation (4.4) for an arbitrary fit observed together with
the affine Gaussian response `μ + σ • z`. -/
def covarianceAffine (μ : Five) (σ : ℝ) (pred : Five→Five) : ℝ :=
  (∑ j : Fin 5, cov[fun z => pred z j, fun z => (μ+σ•z) j; gaussianNoise])/σ^2

private theorem coord_bound (v : Five) (j : Fin 5) : v j^2≤sqNorm5 v :=
  Finset.single_le_sum (f:=fun i => v i^2) (fun _ _ => sq_nonneg _) (mem_univ j)

private theorem prediction_memLp (μ : Five) (σ : ℝ) (pred : Five→Five)
    (hm : Measurable pred)
    (hg : ∀ z, sqNorm5 (pred z)≤4*sqNorm5 (μ+σ•z)) (j : Fin 5) :
    MemLp (fun z => pred z j) 2 gaussianNoise := by
  have hme := (measurable_pi_apply j).comp hm
  apply (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr
  let C := 8*sqNorm5 μ
  let D := 8*σ^2
  have hF : Integrable (fun z : Five => C+D*sqNorm5 z) gaussianNoise :=
    (integrable_const C).add (integrable_noise_sq.const_mul D)
  apply hF.mono (hme.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have h₁ := (coord_bound (pred z) j).trans (hg z)
  have h₂ := sqNorm_add_le μ (σ•z)
  rw [sqNorm_smul] at h₂
  have hh : pred z j^2≤C+D*sqNorm5 z := by
    unfold C D
    linarith only [h₁,h₂]
  change ‖pred z j^2‖≤‖C+D*sqNorm5 z‖
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (pred z j)),
    abs_of_nonneg ((sq_nonneg (pred z j)).trans hh)] using hh

theorem covarianceAffine_eq_noise (μ : Five) {σ : ℝ} (hσ : 0<σ) (pred : Five→Five)
    (hm : Measurable pred) (hg : ∀ z, sqNorm5 (pred z)≤4*sqNorm5 (μ+σ•z)) :
    covarianceAffine μ σ pred=(∫ z, dot5 (pred z) z ∂gaussianNoise)/σ := by
  have hp := prediction_memLp μ σ pred hm hg
  have hc (j : Fin 5) :
      cov[fun z => pred z j, fun z => (μ+σ•z) j; gaussianNoise]=
        σ*(∫ z, pred z j*z j ∂gaussianNoise) := by
    change cov[fun z => pred z j, fun z => μ j+σ*z j; gaussianNoise] = _
    rw [covariance_const_add_right (((noise_memLp j).const_mul σ).integrable (by norm_num)) (μ j),
      covariance_const_mul_right,covariance_eq_sub (hp j) (noise_memLp j),
      noise_mean,mul_zero,sub_zero]
    rfl
  unfold covarianceAffine dot5
  simp_rw [hc]
  rw [← Finset.mul_sum,integral_finset_sum]
  · field_simp [hσ.ne']
  · intro j _
    exact (hp j).integrable_mul (noise_memLp j)

#print axioms covarianceAffine_eq_noise

end
end LastLasso
