import NT.DynamicalSystems.BasinCrisis.NewtonPairedMesh
import NT.DynamicalSystems.BasinCrisis.NewtonSampledUpdate

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Restrict the actual embedding displacement, actual tangent, scale
and physical parameters together. The last two entries are unchanged. -/
def newtonActiveRestrict {R s : ℝ} (h : s ≤ R) (x : NewtonLimitState R) : NewtonLimitState s :=
  (x.1.compContinuous (stripInclusion h),
    x.2.1.compContinuous (stripInclusion h),stripRestrict h x.2.2.1,x.2.2.2.1,x.2.2.2.2)

@[simp] theorem newtonActiveRestrict_id {s : ℝ} (x : NewtonLimitState s) :
    newtonActiveRestrict (le_refl s) x = x := by
  refine Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
    (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) rfl))

theorem newtonActiveRestrict_comp {R t s : ℝ} (htr : t ≤ R) (hst : s ≤ t) (x : NewtonLimitState R) :
    newtonActiveRestrict hst (newtonActiveRestrict htr x) = newtonActiveRestrict (hst.trans htr) x := by
  refine Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
    (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) rfl))

theorem newtonActiveRestrict_dist_le {R s : ℝ} (h : s ≤ R) (x y : NewtonLimitState R) :
    dist (newtonActiveRestrict h x) (newtonActiveRestrict h y) ≤ dist x y := by
  simp only [dist_eq_norm]
  change max ‖(x.1-y.1).compContinuous (stripInclusion h)‖
    (max ‖(x.2.1-y.2.1).compContinuous (stripInclusion h)‖
      (max ‖stripRestrict h (x.2.2.1-y.2.2.1)‖
        (max ‖x.2.2.2.1-y.2.2.2.1‖ ‖x.2.2.2.2-y.2.2.2.2‖))) ≤
    max ‖x.1-y.1‖ (max ‖x.2.1-y.2.1‖ (max ‖x.2.2.1-y.2.2.1‖
      (max ‖x.2.2.2.1-y.2.2.2.1‖ ‖x.2.2.2.2-y.2.2.2.2‖)))
  exact max_le_max ((x.1-y.1).norm_compContinuous_le _)
    (max_le_max ((x.2.1-y.2.1).norm_compContinuous_le _)
      (max_le_max (stripRestrict_norm_le _ _) le_rfl))

def newtonVectorBounded {s : ℝ} (k : NewtonAnalyticVector s) :
    BoundedContinuousFunction (fourierStrip s) NewtonFrameVec :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (newtonVectorEval k)
    (k.1.val.continuous.prodMk (k.2.1.val.continuous.prodMk k.2.2.val.continuous))
    (max ‖k.1.val‖ (max ‖k.2.1.val‖ ‖k.2.2.val‖))
    (fun z => max_le_max (k.1.val.norm_coe_le_norm z)
      (max_le_max (k.2.1.val.norm_coe_le_norm z) (k.2.2.val.norm_coe_le_norm z)))

/-- The metric state is sampled from one analytic embedding. In
particular, its tangent cannot vary independently of that embedding. -/
def newtonActiveSample {R s : ℝ} (h : s < R) (k : NewtonAnalyticVector R)
    (u : NewtonAnalytic s) (μ ν : ℂ) : NewtonLimitState s :=
  (newtonVectorBounded (newtonAnalyticVectorRestrict h.le k),
    newtonVectorBounded (newtonLiftTangent h k),u.val,μ,ν)

theorem newtonActiveSample_restrict {R t s : ℝ} (ht : t < R) (hs : s ≤ t)
    (k : NewtonAnalyticVector R) (u : NewtonAnalytic t) (μ ν : ℂ) :
    newtonActiveRestrict hs (newtonActiveSample ht k u μ ν) =
      newtonActiveSample (lt_of_le_of_lt hs ht) k (newtonRestrict hs u) μ ν := by
  refine Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
    (BoundedContinuousFunction.ext fun _ => rfl) rfl)

theorem newtonDerivative_restrict_source {R T s : ℝ} (hT : T ≤ R) (hs : s < T)
    (f : NewtonAnalytic R) :
    newtonAnalyticDerivative hs (newtonRestrict hT f) =
      newtonAnalyticDerivative (lt_of_lt_of_le hs hT) f := by
  apply Subtype.ext
  ext z
  rw [newtonAnalyticDerivative_apply,newtonAnalyticDerivative_apply]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(isOpen_fourierStrip T).mem_nhds (lt_trans z.property hs)] with y hy
  have hyR : y ∈ fourierStrip R := lt_of_lt_of_le hy hT
  rw [stripExtend_apply _ hy,stripExtend_apply _ hyR]
  rfl

theorem newtonLiftTangent_corrected {R T s : ℝ} (hT : T ≤ R) (hs : s < T)
    (k : NewtonAnalyticVector R) (v : NewtonAnalyticVector T) :
    newtonLiftTangent hs (newtonAnalyticVectorRestrict hT k+v) =
      newtonLiftTangent (lt_of_lt_of_le hs hT) k+
        newtonVectorLinearMap (newtonAnalyticDerivative hs) v := by
  rcases k with ⟨k₁,k₂,k₃⟩
  rcases v with ⟨v₁,v₂,v₃⟩
  change (1+newtonAnalyticDerivative hs (newtonRestrict hT k₁+v₁),
    newtonAnalyticDerivative hs (newtonRestrict hT k₂+v₂),
    newtonAnalyticDerivative hs (newtonRestrict hT k₃+v₃)) =
    ((1+newtonAnalyticDerivative (lt_of_lt_of_le hs hT) k₁)+newtonAnalyticDerivative hs v₁,
     newtonAnalyticDerivative (lt_of_lt_of_le hs hT) k₂+newtonAnalyticDerivative hs v₂,
     newtonAnalyticDerivative (lt_of_lt_of_le hs hT) k₃+newtonAnalyticDerivative hs v₃)
  simp only [map_add,newtonDerivative_restrict_source,add_assoc]

private theorem derivativeVector_bound {T s : ℝ} (h : s < T) (v : NewtonAnalyticVector T)
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ z : fourierStrip T, ‖newtonVectorEval v z‖ ≤ C)
    (z : fourierStrip s) :
    ‖newtonVectorEval (newtonVectorLinearMap (newtonAnalyticDerivative h) v) z‖ ≤ C/((T-s)/2) := by
  have hbound (f : NewtonAnalytic T) (hf : ∀ w, ‖f.val w‖ ≤ C) :
      ‖(newtonAnalyticDerivative h f).val z‖ ≤ C/((T-s)/2) := by
    have hn : ‖f.val‖ ≤ C := (BoundedContinuousFunction.norm_le hC).2 hf
    exact ((newtonAnalyticDerivative h f).val.norm_coe_le_norm z).trans
      ((newtonAnalyticDerivative_bound h f).trans
        (div_le_div_of_nonneg_right hn (half_pos (sub_pos.mpr h)).le))
  apply norm_newtonFrameVec_le
  · exact hbound v.1 (fun w => (le_max_left _ _).trans (hv w))
  · exact hbound v.2.1 (fun w => ((le_max_left _ _).trans (le_max_right _ _)).trans (hv w))
  · exact hbound v.2.2 (fun w => ((le_max_right _ _).trans (le_max_right _ _)).trans (hv w))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- A correction on the intermediate strip controls the true tangent
change on the next work strip. The reference in this estimate is the
old state restricted to that same work strip. -/
theorem newtonActiveSample_correction {R T t K E : ℝ} (hT : T ≤ R) (ht : t < T)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hGap : 1/((T-t)/2) ≤ K)
    (k : NewtonAnalyticVector R) (v : NewtonAnalyticVector T) (u η : NewtonAnalytic t)
    (μ ν dμ dν : ℂ)
    (hv : ∀ z : fourierStrip T, ‖newtonVectorEval v z‖ ≤ K^49*E)
    (hu : ‖η.val‖ ≤ K^48*E) (hm : ‖dμ‖ ≤ K^46*E) (ha : ‖dν‖ ≤ K^46*E) :
    dist (newtonActiveSample (lt_of_lt_of_le ht hT) k u μ ν)
      (newtonActiveSample ht (newtonAnalyticVectorRestrict hT k+v) (u+η) (μ+dμ) (ν+dν)) ≤ K^50*E := by
  apply newton_limitState_displacement hK hE
  · intro z
    change ‖newtonVectorEval (newtonAnalyticVectorRestrict hT k+v) (stripInclusion ht.le z) -
      newtonVectorEval k (stripInclusion (lt_of_lt_of_le ht hT).le z)‖ ≤ _
    rw [newtonVectorEval_add]
    change ‖newtonVectorEval k (stripInclusion (lt_of_lt_of_le ht hT).le z) +
      newtonVectorEval v (stripInclusion ht.le z) -
      newtonVectorEval k (stripInclusion (lt_of_lt_of_le ht hT).le z)‖ ≤ _
    rw [add_sub_cancel_left]
    exact hv _
  · intro z
    change ‖newtonVectorEval (newtonLiftTangent ht (newtonAnalyticVectorRestrict hT k+v)) z -
      newtonVectorEval (newtonLiftTangent (lt_of_lt_of_le ht hT) k) z‖ ≤ _
    rw [newtonLiftTangent_corrected,newtonVectorEval_add,add_sub_cancel_left]
    have hnonneg : 0 ≤ K^49*E := by positivity
    apply (derivativeVector_bound ht v hnonneg hv z).trans
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hGap hnonneg).trans_eq (by ring)
  · change ‖u.val+η.val-u.val‖ ≤ _
    rw [add_sub_cancel_left]
    exact hu
  · change ‖(μ+dμ)-μ‖ ≤ _
    rwa [add_sub_cancel_left]
  · change ‖(ν+dν)-ν‖ ≤ _
    rwa [add_sub_cancel_left]

#print axioms newtonActiveRestrict_dist_le
#print axioms newtonActiveSample_restrict
#print axioms newtonDerivative_restrict_source
#print axioms newtonActiveSample_correction

end
end CoupledNewtonData
end BasinCrisis
