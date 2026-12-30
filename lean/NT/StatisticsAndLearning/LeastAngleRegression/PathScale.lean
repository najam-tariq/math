import NT.StatisticsAndLearning.LeastAngleRegression.FamilyMoment

namespace LastLasso

open Finset Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

private theorem fit_scale (X : Predictors) (a : ℝ) (b : Four) :
    fit X (a•b)=a•fit X b := by
  funext j
  simp only [fit,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem scaled_objective (X : Predictors) (y : Five) (lam a : ℝ) (ha : 0≤a) (b : Four) :
    objective X (a•y) (a*lam) (a•b)=a^2*objective X y lam b := by
  have hr (j : Fin 5) : residual X (a•y) (a•b) j=a*residual X y b j := by
    simp [residual,fit_scale,Pi.smul_apply,smul_eq_mul,mul_sub]
  simp only [objective,hr,mul_pow,← Finset.mul_sum,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha]
  ring

private theorem scale_lasso {X : Predictors} {y : Five} {lam : ℝ} {a : ℝ} (ha : 0<a) {b : Four}
    (hb : IsLassoFit X y lam b) : IsLassoFit X (a•y) (a*lam) (a•b) := by
  intro c
  have he : c=a•(a⁻¹•c) := by rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [he,scaled_objective _ _ _ _ ha.le,scaled_objective _ _ _ _ ha.le]
  exact mul_le_mul_of_nonneg_left (hb (a⁻¹•c)) (sq_nonneg a)

private theorem size_scale (a : ℝ) (ha : a≠0) (b : Four) : modelSize (a•b)=modelSize b := by
  have he : active (a•b)=active b := by ext i; simp [active,Pi.smul_apply,smul_eq_mul,ha]
  simp [modelSize,he]

private def scaleResponse (a : ℝ) (x : FamilyPoint) : FamilyPoint := (x.1,a•x.2)

theorem familyPenalty_scale {a : ℝ} (ha : 0<a) (x : FamilyPoint) :
    familyPenalty (scaleResponse a x)=a*familyPenalty x := by
  have hforward : a*familyPenalty x∈familySmall (scaleResponse a x) :=
    familySmall_of_fit (mul_nonneg ha.le (familyPenalty_nonneg x))
      (scale_lasso ha (familySelected_fit x))
      (by simpa [size_scale _ ha.ne'] using familySelected_size_le x)
  have hback := scale_lasso (inv_pos.mpr ha) (familySelected_fit (scaleResponse a x))
  have he : a⁻¹ • (scaleResponse a x).2=x.2 := by
    change a⁻¹ • (a•x.2)=x.2
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [he] at hback
  have hsmall : a⁻¹*familyPenalty (scaleResponse a x)∈familySmall x :=
    familySmall_of_fit (mul_nonneg (inv_pos.mpr ha).le (familyPenalty_nonneg _)) hback
      (by simpa [size_scale _ (inv_pos.mpr ha).ne'] using familySelected_size_le (scaleResponse a x))
  refine le_antisymm ((familyPenalty_least _).2 hforward) ?_
  have hmul := mul_le_mul_of_nonneg_left ((familyPenalty_least _).2 hsmall) ha.le
  rwa [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hmul

theorem familySelected_scale {a : ℝ} (ha : 0<a) (x : FamilyPoint) :
    familySelected (scaleResponse a x)=a•familySelected x := by
  have hf := familySelected_fit (scaleResponse a x)
  rw [familyPenalty_scale ha x] at hf
  have hb := scale_lasso ha (familySelected_fit x)
  have hk := minimizer_kkt_for _ _ _ _ hb
  exact kkt_unique _ _ _ _ x.1.2
    (mul_nonneg ha.le (familyPenalty_nonneg _)) hk _ hf

private theorem familyPrediction_scale {a : ℝ} (ha : 0<a) (x : FamilyPoint) :
    familyPrediction (scaleResponse a x)=a•familyPrediction x := by
  unfold familyPrediction
  rw [familySelected_scale ha,fit_scale]
  rfl

/-- Rescaling all responses and their noise by the same positive factor
does not change covariance degrees of freedom of the selected fit. -/
theorem familyCovariance_scale {a σ : ℝ} (ha : 0<a) (hσ : 0<σ) (x : FamilyPoint) :
    familyCovariance (a*σ) (scaleResponse a x)=familyCovariance σ x := by
  rw [familyCovariance_eq_moment (mul_pos ha hσ),familyCovariance_eq_moment hσ]
  have he (z : Five) : noisyAt (a*σ) z (scaleResponse a x)=scaleResponse a (noisyAt σ z x) := by
    simp [noisyAt,scaleResponse,smul_add,← smul_smul]
  have hdot (z : Five) : dot5 (a•familyPrediction (noisyAt σ z x)) z =
      a*dot5 (familyPrediction (noisyAt σ z x)) z := by
    simp only [dot5,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold familyNoiseMoment
  simp_rw [he,familyPrediction_scale ha,hdot]
  rw [integral_const_mul]
  field_simp [ha.ne',hσ.ne']

theorem unit_noise_same_covariance {σ : ℝ} (hσ : 0<σ) (x : FamilyPoint) :
    familyCovariance 1 (x.1,σ⁻¹•x.2)=familyCovariance σ x := by
  have h := familyCovariance_scale (inv_pos.mpr hσ) hσ x
  rw [inv_mul_cancel₀ hσ.ne'] at h
  exact h

/-- With centered columns the fixed-design fitted centered component is
unchanged by adding any intercept to the response. -/
theorem globallySelectedFit_add_constant (y : Five) (a : ℝ) :
    globallySelectedFit (y+fun _ => a)=globallySelectedFit y := by
  have h : scores (y+fun _ => a)=scores y := by
    funext i
    simp [scores,correlation,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,design_centered]
  simp [globallySelectedFit,h]

#print axioms unit_noise_same_covariance
#print axioms globallySelectedFit_add_constant
#print axioms familyCovariance_scale

end
end LastLasso
