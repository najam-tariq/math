import NT.StatisticsAndLearning.LeastAngleRegression.LocalWitness

namespace LastLasso

open Finset
open scoped BigOperators Matrix

noncomputable section

def radius (x : Five) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 5))‖

theorem radius_sq (x : Five) : radius x ^ 2 = sqNorm5 x := by
  simp [radius,sqNorm5,EuclideanSpace.norm_sq_eq]

theorem radius_nonneg (x : Five) : 0≤radius x := norm_nonneg _

theorem radius_triangle (x y : Five) : radius (x+y)≤radius x+radius y :=
  norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 5)) (WithLp.toLp 2 y)

theorem radius_scale (a : ℝ) (x : Five) : radius (a•x)=|a| * radius x :=
  norm_smul a (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 5))

theorem radius_continuous : Continuous radius :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem absolute_dot_le (x z : Five) : |dot5 x z|≤radius x*radius z := by
  have hc : (dot5 x z)^2 ≤ sqNorm5 x*sqNorm5 z :=
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 5)) x z
  rw [← radius_sq,← radius_sq,← mul_pow] at hc
  exact abs_le_of_sq_le_sq hc (mul_nonneg (radius_nonneg x) (radius_nonneg z))

theorem unitNormal_radius : radius unitNormal=1 := by
  have h := radius_sq unitNormal
  rw [unitNormal_sq] at h
  exact (sq_eq_sq₀ (radius_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using h)

theorem design_radius (i : Fin 4) : radius (design i)=1 := by
  have h := radius_sq (design i)
  change radius (design i)^2=(∑ j,(design i j)^2) at h
  rw [design_unit] at h
  exact (sq_eq_sq₀ (radius_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using h)

theorem radius_fit_le (b : Four) : radius (fit design b)≤∑ i, |b i| := by
  have he : fit design b=∑ i : Fin 4, b i•design i := by
    funext j
    simp [fit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  unfold radius
  have hsum : (WithLp.toLp 2 (∑ i : Fin 4, b i • design i) : EuclideanSpace ℝ (Fin 5)) =
      ∑ i : Fin 4, WithLp.toLp 2 (b i•design i) :=
    map_sum (WithLp.linearEquiv 2 ℝ Five).symm _ _
  rw [hsum]
  apply (norm_sum_le _ _).trans
  change (∑ i : Fin 4, radius (b i • design i)) ≤ _
  simp [radius_scale,design_radius]

theorem radius_fit_sub_le (u v : Four) :
    radius (fit design u-fit design v)≤∑ i, |u i-v i| := by
  have h : fit design u-fit design v=fit design (u-v) := by
    funext j
    simp [fit,mul_sub,Finset.sum_sub_distrib]
  rw [h]
  exact radius_fit_le _

private theorem score_diff_le (y x : Five) (i : Fin 4) :
    |scores y i-scores x i|≤radius (y-x) := by
  have he : scores y i-scores x i=dot5 (design i) (y-x) := by
    simp [scores,correlation,dot5,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  simpa [design_radius] using absolute_dot_le (design i) (y-x)

private theorem b4_simplify (t : Four) :
    b4_124 t (knotE t)=(5/2:ℝ)*qp t+(1/2:ℝ)*t 1 := by
  unfold b4_124 knotE
  ring

private theorem qp_diff_le (x y : Five) :
    |qp (scores y)-qp (scores x)| ≤ (11/5:ℝ)*radius (y-x) := by
  have he : qp (scores y)-qp (scores x) =
      (scores y 3-scores x 3) - (3/5:ℝ)*(scores y 0-scores x 0) -
        (3/5:ℝ)*(scores y 1-scores x 1) := by unfold qp; ring
  rw [he]
  have h₁ := abs_sub ((scores y 3-scores x 3)-(3/5:ℝ)*(scores y 0-scores x 0)) ((3/5:ℝ)*(scores y 1-scores x 1))
  have h₂ := abs_sub (scores y 3-scores x 3) ((3/5:ℝ)*(scores y 0-scores x 0))
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤3/5 by norm_num)] at h₁ h₂
  linarith only [h₁,h₂,score_diff_le y x 0,score_diff_le y x 1,score_diff_le y x 3]

private theorem b4_diff_le (x y : Five) :
    |b4_124 (scores y) (knotE (scores y))-b4_124 (scores x) (knotE (scores x))| ≤
      6*radius (y-x) := by
  simp only [b4_simplify]
  have he : (5/2:ℝ)*qp (scores y)+(1/2:ℝ)*scores y 1-
      ((5/2:ℝ)*qp (scores x)+(1/2:ℝ)*scores x 1) =
      (5/2:ℝ)*(qp (scores y)-qp (scores x))+(1/2:ℝ)*(scores y 1-scores x 1) := by ring
  rw [he]
  have h := abs_add_le ((5/2:ℝ)*(qp (scores y)-qp (scores x)))
    ((1/2:ℝ)*(scores y 1-scores x 1))
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤5/2 by norm_num),
    abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)] at h
  linarith only [h,qp_diff_le x y,score_diff_le y x 1]

private theorem score_sub_diff (x y : Five) (i j : Fin 4) :
    |(scores y i-scores y j)-(scores x i-scores x j)|≤2*radius (y-x) := by
  rw [show scores y i-scores y j-(scores x i-scores x j)=
    (scores y i-scores x i)-(scores y j-scores x j) by ring]
  have h := abs_sub (scores y i-scores x i) (scores y j-scores x j)
  linarith only [h,score_diff_le y x i,score_diff_le y x j]

theorem lower_radius_lipschitz (x y : Five) :
    radius (lowerSideFit y-lowerSideFit x)≤10*radius (y-x) := by
  have h := radius_fit_sub_le (noReturnFit (scores y)) (noReturnFit (scores x))
  simp [noReturnFit,Fin.sum_univ_succ] at h
  exact h.trans (by linarith only [score_sub_diff x y 0 2,score_sub_diff x y 1 2,radius_nonneg (y-x)])

theorem upper_radius_lipschitz (x y : Five) :
    radius (upperSideFit y-upperSideFit x)≤10*radius (y-x) := by
  have h := radius_fit_sub_le (returnFit (scores y)) (returnFit (scores x))
  simp [returnFit,Fin.sum_univ_succ] at h
  exact h.trans (by linarith only [score_sub_diff x y 0 1,b4_diff_le x y,radius_nonneg (y-x)])

theorem center_radius_le : radius mean0≤4 := by
  have h := radius_sq mean0
  have hs : sqNorm5 mean0=(44:ℝ)/3 := by
    unfold sqNorm5 mean0
    simp_rw [pow_two]
    rw [embed_inner]
    norm_num [reducedMean,Fin.sum_univ_succ,div_mul_div_comm,Real.mul_self_sqrt]
  rw [hs] at h
  nlinarith only [h,radius_nonneg mean0,sq_nonneg (radius mean0-4)]

private theorem center2_val : center 2=1 := rfl
private theorem center3_val : center 3=14/5 := rfl

theorem lower_radius_at_center : radius (lowerSideFit mean0)≤3 := by
  have h' : (∑ i, |noReturnFit center i|)≤(3:ℝ) := by
    norm_num [Fin.sum_univ_succ,noReturnFit,center2_val,center]
    change |3-(1:ℝ)|+|2-1|≤3
    norm_num
  change radius (lowerSideFit mean0)≤3
  exact (radius_fit_le _).trans (by simpa only [scores_mean0] using h')

theorem upper_radius_at_center : radius (upperSideFit mean0)≤3 := by
  have h' : (∑ i, |returnFit center i|)≤(3:ℝ) := by
    norm_num [Fin.sum_univ_succ,returnFit,center,b4_simplify,qp,center3_val]
    change 1+|(5:ℝ)/2*(14/5-9/5-6/5)+1|≤3
    norm_num
  exact (radius_fit_le _).trans (by simpa only [scores_mean0] using h')

#print axioms radius_fit_le
#print axioms lower_radius_lipschitz
#print axioms upper_radius_lipschitz

end
end LastLasso
