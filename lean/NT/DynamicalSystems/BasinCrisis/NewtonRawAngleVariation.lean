import NT.DynamicalSystems.BasinCrisis.NewtonSampledNormalRotation
import NT.DynamicalSystems.BasinCrisis.NewtonSeedTubeNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonHessianOperatorBounds

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- The derivative column changes by one Cauchy loss on the new
embedding difference and two losses on the translation of the old
embedding. The derivative in both terms is the actual sampled one. -/
theorem newton_shifted_derivative_rotation_variation {R t s α β : ℝ}
    (ht : t < R) (hs : s < t) (u v : NewtonAnalytic R) :
    ‖(newtonShiftAlg s α (newtonAnalyticDerivative (hs.trans ht) u)-
      newtonShiftAlg s β (newtonAnalyticDerivative (hs.trans ht) v)).val‖ ≤
      ‖(u-v).val‖/((R-s)/2) + (‖v.val‖/((R-t)/2)/((t-s)/2))*|α-β| := by
  let D := newtonAnalyticDerivative (hs.trans ht)
  let A := newtonShiftAlg s α
  let B := newtonShiftAlg s β
  let q := newtonAnalyticDerivative ht v
  have he : A (D u)-B (D v) = A (D (u-v)) +
      newtonRestrict hs.le (newtonShiftAlg t α q-newtonShiftAlg t β q) := by
    have eqA : A (D v) = newtonRestrict hs.le (newtonShiftAlg t α q) := by
      apply Subtype.ext
      ext z
      rfl
    have eqB : B (D v) = newtonRestrict hs.le (newtonShiftAlg t β q) := by
      apply Subtype.ext
      ext z
      rfl
    rw [map_sub D,map_sub A,map_sub (newtonRestrict hs.le),← eqA,← eqB]
    abel
  rw [he]
  have hf := (stripShift_norm_le α (D (u-v)).val).trans
    (newtonAnalyticDerivative_bound (hs.trans ht) (u-v))
  have hg := newton_restricted_shift_variation hs α β q
  have hh : ‖q.val‖/((t-s)/2) ≤ ‖v.val‖/((R-t)/2)/((t-s)/2) :=
    div_le_div_of_nonneg_right (newtonAnalyticDerivative_bound ht v) (by linarith)
  exact (norm_add_le _ _).trans (add_le_add hf
    (hg.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _))))

/-- The actual shifted tangent, including its degree-one phase
component, has the corresponding vector bound. -/
theorem sampled_tangent_rotation_variation {R t s α β A M : ℝ}
    (ht : t < R) (hs : s < t) (I J : NewtonAdmissiblePath R)
    (hd : newtonVectorSup (I.k-J.k) ≤ A) (hm : newtonVectorSup J.k ≤ M) :
    newtonVectorSup ((newtonSampledColumns I (hs.trans ht) α).tangent-
      (newtonSampledColumns J (hs.trans ht) β).tangent) ≤
      A/((R-s)/2)+(M/((R-t)/2)/((t-s)/2))*|α-β| := by
  have hcomp {u v : NewtonAnalytic R} (ha : ‖(u-v).val‖ ≤ A) (hb : ‖v.val‖ ≤ M) :=
    (newton_shifted_derivative_rotation_variation (α:=α) (β:=β) ht hs u v).trans
      (add_le_add (div_le_div_of_nonneg_right ha (by linarith))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hb (by linarith)) (by linarith)) (abs_nonneg _)))
  have hd' := newtonVectorSup_coordinates hd
  have hm' := newtonVectorSup_coordinates hm
  refine max_le ?_ (max_le (hcomp hd'.2.1 hm'.2.1) (hcomp hd'.2.2 hm'.2.2))
  change ‖(newtonShiftAlg s α (1+newtonAnalyticDerivative (hs.trans ht) I.k.1)-
    newtonShiftAlg s β (1+newtonAnalyticDerivative (hs.trans ht) J.k.1)).val‖ ≤ _
  rw [map_add,map_add,map_one,map_one,add_sub_add_left_eq_sub]
  exact hcomp hd'.1 hm'.1

/-- Compare one actual first-derivative sample of two physical paths
in a common family of convex balls in the same analytic ambient map. -/
theorem first_sample_variation_on_common_balls {R S s r C A : ℝ}
    (I : NewtonAdmissiblePath R) (J : NewtonAdmissiblePath S)
    (hI : s ≤ R) (hJ : s ≤ S) (hA : J.ambient = I.ambient)
    (c : fourierStrip s → NewtonParameterizedState) (w : NewtonParameterizedState)
    (hw : ‖w‖ = 1) (hC : 0 ≤ C) (hδ : 0 ≤ A)
    (hball : ∀ z, closedBall (c z) r ⊆ I.ambient.tube)
    (hM : ∀ z x, x ∈ closedBall (c z) r → ‖I.ambient.second x‖ ≤ C)
    (hX : ∀ z, newtonLiftPath I.k I.μ I.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath J.k J.μ J.ν z ∈ closedBall (c z) r)
    (hDist : ∀ z : fourierStrip s, ‖newtonLiftPath I.k I.μ I.ν z-newtonLiftPath J.k J.μ J.ν z‖ ≤ A) :
    newtonVectorSup (I.sampleFirst hI w-J.sampleFirst hJ w) ≤ C*A := by
  apply newtonVectorSup_le_of_eval (mul_nonneg hC hδ)
  intro z
  change ‖newtonVectorEval (I.sampleFirst hI w) z-newtonVectorEval (J.sampleFirst hJ w) z‖ ≤ _
  rw [I.sampleFirst_eval,J.sampleFirst_eval,hA]
  let x := newtonLiftPath I.k I.μ I.ν z
  let y := newtonLiftPath J.k J.μ J.ν z
  have hp := I.ambient.first_variation_on_ball (hball z) (hM z) (hY z) (hX z)
  have hv := (I.ambient.first x-I.ambient.first y).le_opNorm w
  rw [hw,mul_one] at hv
  exact hv.trans (hp.trans (mul_le_mul_of_nonneg_left (hDist z) hC))

/-- At a fixed physical phase the common lifted phase cancels, so
the path difference contains only the periodic displacement and the
two physical parameters. -/
theorem newton_path_variation_le {R : ℝ} (I J : NewtonAdmissiblePath R) (z : fourierStrip R) :
    ‖newtonLiftPath I.k I.μ I.ν z-newtonLiftPath J.k J.μ J.ν z‖ ≤
      max (newtonVectorSup (I.k-J.k)) (max ‖I.μ-J.μ‖ ‖I.ν-J.ν‖) := by
  simp only [newtonLiftPath,newtonLiftEmbedding,stripExtend_apply _ z.property,
    Prod.mk_sub_mk,add_sub_add_left_eq_sub]
  exact max_le_max (newtonVectorEval_norm_le (I.k-J.k) z) le_rfl

/-- Both actual normal columns come from applying the same ambient
first derivative to fixed unit directions. Here their input is the
difference of the realized old paths, measured in the physical norm. -/
theorem sampled_normal_columns_variation {R s r C α β : ℝ}
    (hs : s < R) (I J : NewtonAdmissiblePath R) (hA : J.ambient = I.ambient)
    (c : fourierStrip s → NewtonParameterizedState) (hC : 0 ≤ C)
    (hball : ∀ z, closedBall (c z) r ⊆ I.ambient.tube)
    (hM : ∀ z x, x ∈ closedBall (c z) r → ‖I.ambient.second x‖ ≤ C)
    (hX : ∀ z, newtonLiftPath I.k I.μ I.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath J.k J.μ J.ν z ∈ closedBall (c z) r) :
    let B := C*max (newtonVectorSup (I.k-J.k)) (max ‖I.μ-J.μ‖ ‖I.ν-J.ν‖)
    newtonVectorSup ((newtonSampledColumns I hs α).fast-(newtonSampledColumns J hs β).fast) ≤ B ∧
    newtonVectorSup ((newtonSampledColumns I hs α).slow-(newtonSampledColumns J hs β).slow) ≤ B := by
  let A := max (newtonVectorSup (I.k-J.k)) (max ‖I.μ-J.μ‖ ‖I.ν-J.ν‖)
  have hδ : 0 ≤ A := (newtonVectorSup_nonneg (I.k-J.k)).trans (le_max_left _ _)
  have hDist (z : fourierStrip s) :
      ‖newtonLiftPath I.k I.μ I.ν z-newtonLiftPath J.k J.μ J.ν z‖ ≤ A :=
    newton_path_variation_le I J (stripInclusion hs.le z)
  exact ⟨first_sample_variation_on_common_balls I J hs.le hs.le hA c ambientFastDirection
      (newtonAmbientBasis_norm (1:Fin 5)) hC hδ hball hM hX hY hDist,
    first_sample_variation_on_common_balls I J hs.le hs.le hA c ambientSlowDirection
      (newtonAmbientBasis_norm (2:Fin 5)) hC hδ hball hM hX hY hDist⟩

#print axioms newton_shifted_derivative_rotation_variation
#print axioms sampled_tangent_rotation_variation
#print axioms first_sample_variation_on_common_balls
#print axioms newton_path_variation_le
#print axioms sampled_normal_columns_variation

end
end CoupledNewtonData
end BasinCrisis
