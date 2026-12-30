import NT.MultilinearAlgebra.RealEigenvectors.Critical

open scoped BigOperators
open ContinuousLinearMap

namespace Qi.RealConstruction

abbrev ChartIndex (i : Fin 3) := {j : Fin 3 // j ≠ i}
abbrev ChartVec (i : Fin 3) := ChartIndex i → ℝ

/-- Affine coordinates on the projective chart where the i-th coordinate is nonzero. -/
def chartIn (i : Fin 3) (z : ChartVec i) : R3 :=
  fun j => if h : j=i then 1 else z ⟨j,h⟩

theorem chartIn_self (i : Fin 3) (z : ChartVec i) : chartIn i z i=1 := by
  simp [chartIn]

theorem chartIn_other {i : Fin 3} (z : ChartVec i) (j : ChartIndex i) :
    chartIn i z j.val=z j := by simp [chartIn,j.property]

theorem chartIn_ne_zero (i : Fin 3) (z : ChartVec i) : chartIn i z ≠ 0 := by
  intro e
  have h := congrFun e i
  simp [chartIn] at h

theorem chartIn_zero (i : Fin 3) : chartIn i 0=coordinate i := by
  funext j
  by_cases h : j=i <;> simp [chartIn,coordinate,h]

theorem smooth_chartIn (i : Fin 3) : ContDiff ℝ ⊤ (chartIn i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j=i
  · simp only [chartIn,dif_pos h]
    fun_prop
  · simp only [chartIn,dif_neg h]
    fun_prop

theorem chart_quad (w : Fin 3 → ℝ) (i : Fin 3) (z : ChartVec i) :
    quadratic w (chartIn i z)=w i+∑ j : ChartIndex i, w j.val*z j^2 := by
  unfold quadratic
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [chartIn_self,one_pow,mul_one,chartIn_other]

theorem chart_norm (i : Fin 3) (z : ChartVec i) :
    dot (chartIn i z) (chartIn i z)=1+∑ j, z j^2 := by
  rw [norm_eq_quad,chart_quad]
  simp

/-- Transport the entire projective chart by the archived twist. -/
noncomputable def transportChart (i : Fin 3) (z : ChartVec i) : R3 :=
  homogeneousTwist archivedAngle.eval (chartIn i z)

noncomputable def transportChartInv (i : Fin 3) (x : R3) : ChartVec i :=
  fun j => homogeneousUntwist archivedAngle.eval x j.val / homogeneousUntwist archivedAngle.eval x i

theorem transportChart_inv (i : Fin 3) (z : ChartVec i) :
    transportChartInv i (transportChart i z)=z := by
  funext j
  simp only [transportChartInv,transportChart,homogeneous_inverse,chartIn_self,
    chartIn_other,div_one]

theorem transportChart_center (i : Fin 3) : transportChart i 0=planePoint i := by
  rw [transportChart,chartIn_zero,homogeneous_twist_points]

theorem smooth_transportChart (i : Fin 3) (z : ChartVec i) :
    ContDiffAt ℝ ⊤ (transportChart i) z :=
  (smooth_homogeneousTwist _ archivedAngle_smooth (chartIn_ne_zero i z)).comp z
    (smooth_chartIn i).contDiffAt

theorem smooth_transportChartInv (i : Fin 3) {x : R3}
    (hi : homogeneousUntwist archivedAngle.eval x i ≠ 0) :
    ContDiffAt ℝ ⊤ (transportChartInv i) x := by
  have hx : x ≠ 0 := by
    intro e
    have h0 : homogeneousUntwist archivedAngle.eval 0=0 := by
      by_contra h0
      have hpos := dot_self_pos h0
      rw [homogeneous_untwist_norm] at hpos
      simp [dot] at hpos
    exact hi (by rw [e,h0]; rfl)
  have h := smooth_homogeneousUntwist _ archivedAngle_smooth hx
  apply contDiffAt_pi.mpr
  intro j
  unfold transportChartInv
  exact ((contDiffAt_pi.mp h) j.val).div ((contDiffAt_pi.mp h) i) hi

/-- The inverse recovers each vector up to the nonzero scalar used to choose the chart. -/
theorem transportChart_representative (i : Fin 3) {x : R3}
    (hi : homogeneousUntwist archivedAngle.eval x i ≠ 0) :
    x = (homogeneousUntwist archivedAngle.eval x i) • transportChart i (transportChartInv i x) := by
  let y := homogeneousUntwist archivedAngle.eval x
  have h : y = (y i) • chartIn i (transportChartInv i x) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [chartIn_self]
    · simp only [Pi.smul_apply,smul_eq_mul,chartIn,dif_neg hj,transportChartInv]
      change y j=y i*(y j/y i)
      field_simp [show y i ≠ 0 from hi]
  change x = (y i) • homogeneousTwist archivedAngle.eval (chartIn i (transportChartInv i x))
  rw [← homogeneous_twist_scale _ _ hi,← h,homogeneous_right_inverse]

theorem transport_score_in_chart (i : Fin 3) (z : ChartVec i) :
    transportedScore (transportChart i z)=score (chartIn i z) := by
  rw [transportedScore,transportChart,homogeneous_inverse]

def chartDirection {i : Fin 3} (j : ChartIndex i) : ChartVec i :=
  fun k => if k=j then 1 else 0

theorem chartIn_line {i : Fin 3} (z : ChartVec i) (j : ChartIndex i) (t : ℝ) :
    chartIn i (z+t • chartDirection j)=chartIn i z+t • coordinate j.val := by
  funext k
  by_cases hk : k=i
  · subst k
    simp [chartIn_self,coordinate,Ne.symm j.property]
  · have he : (⟨k,hk⟩ : ChartIndex i) = j ↔ k=j.val := Subtype.mk_eq_mk
    simp only [chartIn,dif_neg hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      chartDirection,coordinate,he]

/-- Coordinate components of the actual derivative of the reference function
in the transported chart. -/
noncomputable def chartGradient (i : Fin 3) (z : ChartVec i) : ChartVec i :=
  fun j => 2*(weights j.val-score (chartIn i z))*z j/dot (chartIn i z) (chartIn i z)

theorem chartGradient_hasDerivAt {i : Fin 3} (z : ChartVec i) (j : ChartIndex i) :
    HasDerivAt (fun t : ℝ => transportedScore (transportChart i (z+t • chartDirection j)))
      (chartGradient i z j) 0 := by
  simp only [transport_score_in_chart,chartIn_line]
  simpa only [chartGradient,coordinate,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,chartIn_other,mul_assoc]
    using score_line (chartIn_ne_zero i z) (coordinate j.val)

theorem chartGradient_eq_fderiv {i : Fin 3} (z : ChartVec i) (j : ChartIndex i) :
    chartGradient i z j =
      fderiv ℝ (transportedScore ∘ transportChart i) z (chartDirection j) := by
  have hdiff : DifferentiableAt ℝ (transportedScore ∘ transportChart i) z := by
    have hnorm := homogeneous_twist_norm archivedAngle.eval (chartIn i z)
    have hn : transportChart i z ≠ 0 := by
      intro e
      change dot (transportChart i z) (transportChart i z)=_ at hnorm
      rw [e] at hnorm
      have hp := dot_self_pos (chartIn_ne_zero i z)
      rw [← hnorm] at hp
      simp [dot] at hp
    exact ((smooth_transportedScore hn).comp z (smooth_transportChart i z)).differentiableAt
      (by simp)
  have hline : HasDerivAt (fun t : ℝ => z+t • chartDirection j) (chartDirection j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (chartDirection j)).const_add z
  have hd : HasFDerivAt (transportedScore ∘ transportChart i)
        (fderiv ℝ (transportedScore ∘ transportChart i) z) (z+(0:ℝ) • chartDirection j) := by
    simpa using hdiff.hasFDerivAt
  have h := hd.comp_hasDerivAt 0 hline
  exact (chartGradient_hasDerivAt z j).unique (by simpa only [Function.comp_apply] using h)

noncomputable def chartHessian (i : Fin 3) : ChartVec i →L[ℝ] ChartVec i :=
  pi fun j => (2*(weights j.val-weights i)) • proj (R := ℝ) j

theorem chartHessian_apply {i : Fin 3} (z : ChartVec i) (j : ChartIndex i) :
    chartHessian i z j = 2*(weights j.val-weights i)*z j := by
  simp [chartHessian,smul_eq_mul]

theorem score_coordinate (i : Fin 3) : score (coordinate i)=weights i := by
  rw [← chartIn_zero,score,chart_quad,chart_norm]
  simp

/-- The true chart gradient has the diagonal derivative with gaps 2(j-i). -/
theorem chartGradient_derivative (i : Fin 3) :
    HasFDerivAt (chartGradient i) (chartHessian i) 0 := by
  apply hasFDerivAt_pi.mpr
  intro j
  let g : ChartVec i → ℝ := fun z =>
    2*(weights j.val-score (chartIn i z))/dot (chartIn i z) (chartIn i z)
  have hs : DifferentiableAt ℝ (fun z : ChartVec i => score (chartIn i z)) 0 :=
    ((smooth_score (chartIn_ne_zero i 0)).comp 0 (smooth_chartIn i).contDiffAt).differentiableAt
      (by simp)
  have hg : DifferentiableAt ℝ g 0 := by
    unfold g
    simp only [chart_norm]
    fun_prop (disch := simp)
  have hval : g 0 = 2*(weights j.val-weights i) := by
    simp [g,chartIn_zero,score_coordinate,coord_sq]
  have hcomm : (fun z : ChartVec i => chartGradient i z j) = fun z => g z*z j := by
    funext z
    dsimp [g,chartGradient]
    ring
  rw [hcomm]
  convert hg.hasFDerivAt.mul (hasFDerivAt_apply j (0 : ChartVec i)) using 1
  ext z
  simp [hval,smul_eq_mul]

/-- The diagonal Hessian has a uniform lower bound in the chart sup norm. -/
theorem chartHessian_lower (i : Fin 3) (z : ChartVec i) :
    2*‖z‖ ≤ ‖chartHessian i z‖ := by
  rw [← Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have hj : 1 ≤ |weights j.val-weights i| := by
    obtain ⟨j,hj⟩ := j
    fin_cases i <;> fin_cases j <;> norm_num [weights] <;> exact hj rfl
  calc
    ‖(2:ℝ) • z j‖ = 2*‖z j‖ := by simp
    _ ≤ ‖chartHessian i z j‖ := by
      rw [chartHessian_apply,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
        Real.norm_eq_abs (weights j.val-weights i)]
      have := mul_le_mul_of_nonneg_right hj (norm_nonneg (z j))
      nlinarith
    _ ≤ ‖chartHessian i z‖ := norm_le_pi_norm _ j

#print axioms transportChart_representative
#print axioms chartGradient_eq_fderiv
#print axioms chartGradient_derivative
#print axioms chartHessian_lower

end Qi.RealConstruction
