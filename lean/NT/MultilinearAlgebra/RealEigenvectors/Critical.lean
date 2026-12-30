import NT.MultilinearAlgebra.RealEigenvectors.Transport
import NT.MultilinearAlgebra.RealEigenvectors.Extension
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators

namespace Qi.RealConstruction

theorem dot_self_pos {x : R3} (hx : x ≠ 0) : 0 < dot x x := by
  unfold dot
  by_contra! hn
  have h₀ : x 0=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have h₁ : x 1=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have h₂ : x 2=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  apply hx
  funext i
  fin_cases i <;> assumption

private theorem one_add_sq_ne (t : ℝ) : 1+t^2 ≠ 0 := by positivity

private theorem smooth_cross_axis (x : R3) : ContDiffAt ℝ ⊤ (cross axis) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ⊤ (fun y : R3 => axis 1*y 2-axis 2*y 1) x
    fun_prop
  · change ContDiffAt ℝ ⊤ (fun y : R3 => axis 2*y 0-axis 0*y 2) x
    fun_prop
  · change ContDiffAt ℝ ⊤ (fun y : R3 => axis 0*y 1-axis 1*y 0) x
    fun_prop

theorem smooth_homogeneousTwist (q : ℝ → ℝ) (hq : ContDiff ℝ ⊤ q)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (homogeneousTwist q) x := by
  have h := (dot_self_pos hx).ne'
  have hc := smooth_cross_axis x
  unfold dot at h
  unfold homogeneousTwist rotate angleArgument halfCos halfSin dot
  fun_prop (disch := first | exact h | exact one_add_sq_ne _)

theorem smooth_homogeneousUntwist (q : ℝ → ℝ) (hq : ContDiff ℝ ⊤ q)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (homogeneousUntwist q) x := by
  have h := (dot_self_pos hx).ne'
  have hc := smooth_cross_axis x
  unfold dot at h
  unfold homogeneousUntwist rotate angleArgument halfCos halfSin dot
  fun_prop (disch := first | exact h | exact one_add_sq_ne _)

theorem homogeneous_right_inverse (q : ℝ → ℝ) (x : R3) :
    homogeneousTwist q (homogeneousUntwist q x)=x := by
  unfold homogeneousTwist
  have hp : halfCos (q (angleArgument x))^2 + (-halfSin (q (angleArgument x)))^2=1 := by
    simpa using half_unit (q (angleArgument x))
  have h : angleArgument (homogeneousUntwist q x)=angleArgument x :=
    argument_rotate hp x
  rw [h]
  simpa only [homogeneousUntwist,neg_neg] using rotate_inverse axis_unit hp x

theorem homogeneous_untwist_norm (q : ℝ → ℝ) (x : R3) :
    dot (homogeneousUntwist q x) (homogeneousUntwist q x)=dot x x := by
  apply rotate_norm axis_unit
  simpa using half_unit (q (angleArgument x))

theorem homogeneous_twist_norm (q : ℝ → ℝ) (x : R3) :
    dot (homogeneousTwist q x) (homogeneousTwist q x)=dot x x :=
  rotate_norm axis_unit (half_unit _) x

theorem homogeneous_twist_points (i : Fin 3) :
    homogeneousTwist archivedAngle.eval (coordinate i)=planePoint i := by
  have h : homogeneousTwist archivedAngle.eval (coordinate i)=
      twist archivedAngle.eval (coordinate i) := by
    simp [homogeneousTwist,twist,angleArgument,coord_sq]
  rw [h,archived_twist_points]

theorem homogeneous_twist_scale (q : ℝ → ℝ) (x : R3) {r : ℝ} (hr : r ≠ 0) :
    homogeneousTwist q (r • x)=r • homogeneousTwist q x := by
  have ha : angleArgument (r • x)=angleArgument x := by
    rw [angleArgument,angleArgument,dot_scale_r,dot_scale_r,dot_scale_l,mul_pow,
      ← mul_assoc,← pow_two,mul_div_mul_left _ _ (pow_ne_zero _ hr)]
  simp only [homogeneousTwist,ha]
  unfold rotate
  rw [dot_scale_r,cross_scale_r]
  simp only [smul_add,smul_sub,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def weights (i : Fin 3) : ℝ := (i.val : ℝ)+1

theorem weights_injective : Function.Injective weights := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (add_right_cancel h : (i.val : ℝ)=(j.val : ℝ))

noncomputable def quadratic (w : Fin 3 → ℝ) (x : R3) : ℝ := ∑ j, w j*x j^2

theorem norm_eq_quad (x : R3) : dot x x=quadratic (fun _ => 1) x := by
  simp [dot,quadratic,Fin.sum_univ_three,pow_two]

/-- The projective extension of the quadratic with weights 1, 2, 3. -/
noncomputable def score (x : R3) : ℝ := quadratic weights x / dot x x

theorem smooth_score {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ score x := by
  unfold score quadratic
  have hn := (dot_self_pos hx).ne'
  unfold dot at hn ⊢
  fun_prop (disch := exact hn)

private theorem quadratic_line (w : Fin 3 → ℝ) (x v : R3) :
    HasDerivAt (fun t : ℝ => quadratic w (x+t • v)) (∑ j, w j*(2*x j*v j)) 0 := by
  apply HasDerivAt.fun_sum
  intro j _
  have hv : HasDerivAt (fun t : ℝ => x j+t*v j) (v j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (x j)
  convert (hv.pow 2).const_mul (w j) using 1 <;> simp

theorem score_line {x : R3} (hx : x ≠ 0) (v : R3) :
    HasDerivAt (fun t : ℝ => score (x+t • v))
      (2*(∑ j, (weights j-score x)*x j*v j)/dot x x) 0 := by
  have hn := (dot_self_pos hx).ne'
  have hD : HasDerivAt (fun t : ℝ => dot (x+t • v) (x+t • v))
      (∑ j, 1*(2*x j*v j)) 0 := by simpa only [norm_eq_quad] using quadratic_line (fun _ => 1) x v
  convert (quadratic_line weights x v).div hD (by simpa using hn) using 1
  simp only [zero_smul,add_zero,score,Fin.sum_univ_three,one_mul]
  field_simp [hn]
  ring

private theorem line_hasFDerivAt (f : R3 → ℝ) {x : R3}
    (hf : DifferentiableAt ℝ f x) (v : R3) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  simpa using (show HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 h

theorem score_critical {x : R3} (hx : x ≠ 0) :
    fderiv ℝ score x = 0 ↔ ∃ i : Fin 3, ∃ r : ℝ, r ≠ 0 ∧ x = r • coordinate i := by
  have hdiff := (smooth_score hx).differentiableAt (by simp)
  have hDx (v : R3) : fderiv ℝ score x v =
      2*(∑ j, (weights j-score x)*x j*v j)/dot x x :=
    (line_hasFDerivAt score hdiff v).unique (score_line hx v)
  constructor
  · intro hz
    have h (i : Fin 3) : (weights i-score x)*x i = 0 := by
      have e := hDx (coordinate i)
      rw [hz] at e
      simp only [ContinuousLinearMap.zero_apply,coordinate,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
      have he := (div_eq_zero_iff.mp e.symm).resolve_right (dot_self_pos hx).ne'
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    have hn : ∃ i, x i ≠ 0 := by
      by_contra! H
      exact hx (funext H)
    obtain ⟨i, hi⟩ := hn
    refine ⟨i, x i, hi, ?_⟩
    have hi' := sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_right hi)
    funext j
    change x j=x i*(if j=i then 1 else 0)
    split_ifs with hj
    · simp [hj]
    · rw [mul_zero]
      by_contra hj'
      apply hj
      exact weights_injective ((sub_eq_zero.mp ((mul_eq_zero.mp (h j)).resolve_right hj')).trans hi'.symm)
  · rintro ⟨i,r,hr,rfl⟩
    have hscore : score (r • coordinate i) = weights i := by
      have hnorm : dot (r • coordinate i) (r • coordinate i)=r*r := by
        rw [dot_scale_l,dot_scale_r,coord_sq,mul_one]
      unfold score quadratic
      rw [hnorm]
      simp only [Pi.smul_apply,smul_eq_mul,coordinate,mul_ite,mul_one,mul_zero,ite_pow,
        zero_pow (by decide : 2 ≠ 0),Finset.sum_ite_eq',Finset.mem_univ,if_true]
      field_simp [hr]
    ext v
    rw [hDx,hscore]
    have hterm (j : Fin 3) : (weights j-weights i)*(r • coordinate i) j*v j=0 := by
      by_cases hj : j=i
      · subst j
        simp
      · simp [coordinate,hj]
    simp only [hterm,Finset.sum_const_zero,mul_zero,zero_div,ContinuousLinearMap.zero_apply]

/-- The homogeneous rational reference function of the archived construction. -/
noncomputable def transportedScore (x : R3) : ℝ :=
  score (homogeneousUntwist archivedAngle.eval x)

theorem archivedAngle_smooth : ContDiff ℝ ⊤ archivedAngle.eval := by
  simpa only [Polynomial.aeval_def,Algebra.algebraMap_self_apply,Polynomial.eval₂_at_apply]
    using (archivedAngle.contDiff_aeval ⊤)

theorem homogeneous_untwist_ne_zero {x : R3} (q : ℝ → ℝ) (hx : x ≠ 0) :
    homogeneousUntwist q x ≠ 0 := by
  intro e
  have hn := homogeneous_untwist_norm q x
  rw [e] at hn
  simp [dot] at hn
  exact (dot_self_pos hx).ne' (by simpa only [dot] using hn.symm)

theorem smooth_transportedScore {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ transportedScore x :=
  (smooth_score (homogeneous_untwist_ne_zero _ hx)).comp x
    (smooth_homogeneousUntwist _ archivedAngle_smooth hx)

/-- The stationary set off the origin is exactly the three prescribed lines. -/
theorem transportedScore_critical {x : R3} (hx : x ≠ 0) :
    fderiv ℝ transportedScore x = 0 ↔ ∃ i : Fin 3, ∃ r : ℝ, r ≠ 0 ∧ x = r • planePoint i := by
  let T := homogeneousTwist archivedAngle.eval
  let U := homogeneousUntwist archivedAngle.eval
  have hUx : U x ≠ 0 := homogeneous_untwist_ne_zero _ hx
  have hU := (smooth_homogeneousUntwist _ archivedAngle_smooth hx).differentiableAt (by simp)
  have hT := (smooth_homogeneousTwist _ archivedAngle_smooth hUx).differentiableAt (by simp)
  have hF := (smooth_transportedScore hx).differentiableAt (by simp)
  have hQ := (smooth_score hUx).differentiableAt (by simp)
  have h1 : T (U x) = x := homogeneous_right_inverse _ x
  have h2 : transportedScore ∘ T = score := by
    funext y
    exact congrArg score (homogeneous_inverse _ y)
  have h3 : transportedScore = score ∘ U := rfl
  have hc : fderiv ℝ transportedScore x = 0 ↔ fderiv ℝ score (U x) = 0 := by
    constructor
    · intro h
      rw [← h2]
      have hF' : DifferentiableAt ℝ transportedScore (T (U x)) := by rwa [h1]
      rw [fderiv_comp _ hF' hT,h1,h,ContinuousLinearMap.zero_comp]
    · intro h
      rw [h3,fderiv_comp _ hQ hU,h,ContinuousLinearMap.zero_comp]
  rw [hc,score_critical hUx]
  constructor
  · rintro ⟨i,r,hr,he⟩
    refine ⟨i,r,hr,?_⟩
    rw [← h1,he]
    dsimp only [T]
    rw [homogeneous_twist_scale _ _ hr,homogeneous_twist_points]
  · rintro ⟨i,r,hr,he⟩
    refine ⟨i,r,hr,?_⟩
    rw [he,← homogeneous_twist_points,← homogeneous_twist_scale _ _ hr]
    exact homogeneous_inverse _ _

theorem transportedScore_scale (x : R3) {r : ℝ} (hr : r ≠ 0) :
    transportedScore (r • x)=transportedScore x := by
  let T := homogeneousTwist archivedAngle.eval
  let U := homogeneousUntwist archivedAngle.eval
  have h : r • x=T (r • U x) := by
    rw [show T (r • U x)=r • T (U x) from homogeneous_twist_scale _ _ hr]
    rw [show T (U x)=x from homogeneous_right_inverse _ _]
  rw [h]
  change score (U (T (r • U x)))=score (U x)
  rw [show U (T (r • U x))=r • U x from homogeneous_inverse _ _]
  unfold score
  rw [dot_scale_l,dot_scale_r,← mul_assoc,← pow_two]
  have hquad : quadratic weights (r • U x)=r^2*quadratic weights (U x) := by
    unfold quadratic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  rw [hquad,mul_div_mul_left _ _ (pow_ne_zero _ hr)]

/-- On the unit sphere, every ambient direction decomposes into a tangent
direction and the radial direction, on which this degree-zero function is constant. -/
theorem transportedScore_tangent_critical {x : R3} (hx : dot x x=1) :
    (∀ v : R3, dot x v=0 → fderiv ℝ transportedScore x v=0) ↔
      fderiv ℝ transportedScore x=0 := by
  have hn : x ≠ 0 := by
    intro e
    simp [e,dot] at hx
  constructor
  · intro h
    have hd := (smooth_transportedScore hn).differentiableAt (by simp)
    have hrad : fderiv ℝ transportedScore x x=0 := by
      apply (line_hasFDerivAt transportedScore hd x).unique
      apply (hasDerivAt_const 0 (transportedScore x)).congr_of_eventuallyEq
      have hnear : ∀ᶠ t : ℝ in nhds 0, 1+t ≠ 0 := by
        have hc : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
        exact hc.eventually_ne (by norm_num)
      filter_upwards [hnear] with t ht
      have heq : x+t • x=(1+t) • x := by simp [add_smul]
      rw [heq,transportedScore_scale _ ht]
    ext v
    let u := v-dot x v • x
    have hu : dot x u=0 := by
      rw [show dot x u=dot x v - dot x (dot x v • x) from dot_sub_r _ _ _,
        dot_scale_r,hx,mul_one,sub_self]
    have he : v=u+dot x v • x := (sub_add_cancel _ _).symm
    calc
      fderiv ℝ transportedScore x v = fderiv ℝ transportedScore x u +
          dot x v * fderiv ℝ transportedScore x x := by
        conv_lhs => rw [he]
        simp only [map_add,map_smul,smul_eq_mul]
      _ = 0 := by simp [h u hu,hrad]
  · intro h v _
    rw [h,ContinuousLinearMap.zero_apply]

theorem transportedScore_sphere_critical {x : R3} (hx : dot x x=1) :
    (∀ v : R3, dot x v=0 → fderiv ℝ transportedScore x v=0) ↔
      ∃ i : Fin 3, x=planePoint i ∨ x = -planePoint i := by
  have hn : x ≠ 0 := by
    intro e
    simp [e,dot] at hx
  rw [transportedScore_tangent_critical hx,transportedScore_critical hn]
  constructor
  · rintro ⟨i,r,_,rfl⟩
    refine ⟨i,?_⟩
    simp only [dot_scale_l,dot_scale_r,planePoint_unit,mul_one] at hx
    have hr : r=1 ∨ r= -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      nlinarith only [hx]
    rcases hr with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (neg_one_smul _ _)
  · rintro ⟨i,h | h⟩
    · exact ⟨i,1,by norm_num,by simpa using h⟩
    · exact ⟨i,-1,by norm_num,by simpa using h⟩

/-- The exact (U/V) used for the reference function in the approximation. -/
theorem transportedScore_rational {x : R3} (hx : x ≠ 0) :
    transportedScore x =
      quadratic weights (rationalNumerator archivedAngle.eval x) /
        (dot x x * rationalDenominator archivedAngle.eval x^2) := by
  have hQ := dot_self_pos hx
  have hR : rationalDenominator archivedAngle.eval x ≠ 0 := by
    unfold rationalDenominator
    positivity
  rw [transportedScore,score,homogeneous_untwist_norm]
  conv_lhs => enter [1,2]; rw [rational_inverse_rotation _ hQ.ne']
  rw [quadratic,quadratic]
  simp only [div_pow,← mul_div_assoc,← Finset.sum_div]
  field_simp [hQ.ne',hR]

#print axioms transportedScore_sphere_critical
#print axioms transportedScore_rational
#print axioms transportedScore_critical

end Qi.RealConstruction
