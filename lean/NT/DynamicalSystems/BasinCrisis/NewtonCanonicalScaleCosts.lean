import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalPhysicalScaleReads
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalScaleResidual

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Metric
noncomputable section

variable {R s α T U δ ε ρ K E r : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

private theorem canonical_normal_units :
    ‖ambientFastDirection‖ = 1 ∧ ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientFastDirection,ambientSlowDirection,newtonFastUnit,newtonSlowUnit,Prod.norm_def]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3500 in
/-- Derive the actual scale Taylor costs from the common physical
increment and the ambient bounds on its ball. No extra estimates on
abstract scale columns are required. -/
theorem canonicalPhysicalScaleCosts (X : NewtonOldState I h α) (hT : T ≤ s) (hUT : U < T)
    {μ ν : ℝ} (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ))
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (I' : NewtonAdmissiblePath T) (hA : I'.ambient = I.ambient)
    (hk : I'.k = X.correctedDisplacement hT p)
    (hμ' : I'.μ = I.μ+p.2.2.2.1) (hν' : I'.ν = I.ν+p.2.2.2.2)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I' hUT α).tangent.1.val z‖)
    (hn : NearStripNormal U ((newtonSampledColumns I' hUT α).normal hy).stripValues X.L)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hp : newtonDirectionSize p ≤ K^46*E)
    (hGap : 1/((T-U)/2) ≤ K) (hRoom : K^49*E ≤ r)
    (hBall : ∀ z : fourierStrip U, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube)
    (hD : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r → ‖I.ambient.first v‖ ≤ K)
    (hJ : ∀ z : fourierStrip U, ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤ K)
    (hLip : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r →
      ‖I.ambient.second v-I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        K*‖v-newtonLiftPath I.k I.μ I.ν z‖) :
    NewtonScaleCosts (X.canonicalPhysicalScaleReads hT hUT hμ hν p η I' hA hk hμ' hν' hy hn)
      K (K^49*E) r := by
  let C := X.conjugacyDataAt hT hUT.le μ ν p
  let Z := X.canonicalScaleData hT (hUT.le.trans hT) hUT p η (newtonSampledColumns I' hUT α) hy hn
  let reads := X.canonicalPhysicalScaleReads hT hUT hμ hν p η I' hA hk hμ' hν' hy hn
  let J := X.logInputs hT (hUT.le.trans hT)
  let φ := stripInclusion (hUT.le.trans hT)
  let ρ' := K^49*E
  have hρ₀ : 0 ≤ ρ' := by dsimp [ρ']; positivity
  have hr := hρ₀.trans hRoom
  have hc := X.conjugacyDataAt_reads hT hUT.le hμ hν p
  have hrFrame := X.literal_frame_near A hlog
  have hold (z : ℂ) : C.bareOld z = newtonLiftPath I.k I.μ I.ν z := by
    change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
    rw [← hμ,← hν]
    rfl
  have hphysical (z : fourierStrip U) : ‖C.physicalIncrement z‖ ≤ ρ' := by
    let w := stripTranslation s (-α) (φ z)
    have hM := newtonCoupledFrame_forward_small (X.samples.tangent_ne w)
      ((hrFrame.tangent w).trans A.radius_small) ((hrFrame.tilt (φ z)).trans A.radius_small)
      ((hrFrame.scaleLog (φ z)).trans A.radius_small)
    have hs : newtonDirectionSize C.p ≤ K^46*E := (newtonDirectionRestrict_size hUT.le p).trans hp
    exact newton_joint_increment_bound hK hE C.p hs z (C.currentFrame z) (by norm_num) hK hM
  have hnewmem (z : fourierStrip U) : C.newState z ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r := by
    rw [← hold z,C.newState_eq hc z,mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact (hphysical z).trans hRoom
  have hOldOp (z : fourierStrip U) : ‖C.D (C.bareOld z)‖ ≤ K := by
    change ‖I.ambient.first (C.bareOld z)‖ ≤ K
    rw [hold]
    exact hD z _ (mem_closedBall_self hr)
  have hNewOp (z : fourierStrip U) : ‖C.D (C.newState z)‖ ≤ K := hD z _ (hnewmem z)
  have hv : newtonVectorSup (X.correctionVector hT p) ≤ ρ' :=
    newtonVectorSup_le_of_eval hρ₀ _ (fun z =>
      (le_max_left _ _).trans (X.literal_correctionVector_budget A hlog hT hK hE p hp z))
  have htangent (z : fourierStrip U) : ‖reads.newTangent z-C.samples.tangent z‖ ≤ K*ρ' := by
    have ht := X.literal_predicted_tangent_actual hT hUT p z
    change newtonVectorEval (newtonTangentDirection hUT α (X.correctionVector hT p)) z =
      newtonVectorEval (newtonLiftTangent hUT (X.correctedDisplacement hT p)) (stripTranslation U α z) -
        newtonVectorEval J.tangent z at ht
    rw [← hk] at ht
    change _ = reads.newTangent z-C.samples.tangent z at ht
    rw [← ht]
    refine ((newtonVectorEval_norm_le _ z).trans (newtonTangentDirection_sup hUT α _)).trans ?_
    calc
      _ ≤ ρ'/((T-U)/2) := div_le_div_of_nonneg_right hv (half_pos (sub_pos.mpr hUT)).le
      _ = (1/((T-U)/2))*ρ' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGap hρ₀
  have hNorm (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
      (hD : ‖D‖ ≤ K) (w : NewtonParameterizedState) (hw : ‖w‖ = 1) : ‖(D w).1‖ ≤ K := by
    have h := D.le_opNorm w
    rw [hw,mul_one] at h
    exact (le_max_left _ _).trans (h.trans hD)
  have hK₀ : 0 ≤ K := by linarith
  refine ⟨hphysical,hRoom,htangent,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z v hv
    have hv' : v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r := hold z ▸ hv
    exact (I.ambient.first_analytic v (hBall z hv')).differentiableAt.hasFDerivAt
  · intro z v hv
    have hv' : v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r := hold z ▸ hv
    change ‖I.ambient.second v-I.ambient.second (C.bareOld z)‖ ≤ K*‖v-C.bareOld z‖
    rw [hold]
    exact hLip z v hv'
  · intro z
    change ‖I.ambient.second (C.bareOld z)‖ ≤ K
    rw [hold]
    exact hJ z
  · apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have he := ((le_max_left _ _).trans (le_max_right _ _)).trans (hrFrame.tangent (φ z))
    change ‖Z.X.tangent.2.1 z-0‖ ≤ ρ at he
    rw [sub_zero] at he
    exact he.trans (A.radius_small.trans (by norm_num))
  · apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have he := ((le_max_right _ _).trans (le_max_right _ _)).trans (hrFrame.tangent (φ z))
    change ‖Z.X.tangent.2.2 z-0‖ ≤ ρ at he
    rw [sub_zero] at he
    exact he.trans (A.radius_small.trans (by norm_num))
  · apply (BoundedContinuousFunction.norm_le hK₀).2
    intro z
    change ‖(movingFrameEvaluation Z.X z).fast.1‖ ≤ K
    rw [reads.oldColumn z]
    exact hNorm _ (hOldOp z) _ canonical_normal_units.1
  · apply (BoundedContinuousFunction.norm_le hK₀).2
    intro z
    change ‖(movingFrameEvaluation Z.X z).slow.1‖ ≤ K
    rw [reads.oldColumn z]
    exact hNorm _ (hOldOp z) _ canonical_normal_units.2
  · apply (BoundedContinuousFunction.norm_le hK₀).2
    intro z
    change ‖(movingFrameEvaluation Z.Y z).fast.1‖ ≤ K
    rw [reads.newColumn z]
    exact hNorm _ (hNewOp z) _ canonical_normal_units.1
  · apply (BoundedContinuousFunction.norm_le hK₀).2
    intro z
    change ‖(movingFrameEvaluation Z.Y z).slow.1‖ ≤ K
    rw [reads.newColumn z]
    exact hNorm _ (hNewOp z) _ canonical_normal_units.2

#print axioms canonicalPhysicalScaleCosts

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
