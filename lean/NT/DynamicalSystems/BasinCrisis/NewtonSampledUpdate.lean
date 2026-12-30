import NT.DynamicalSystems.BasinCrisis.NewtonOldStateSampling

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
noncomputable section

theorem newtonLiftEmbedding_restrict_value {R s : ℝ} (h : s ≤ R)
    (k : NewtonAnalyticVector R) (z : fourierStrip s) :
    newtonLiftEmbedding (newtonAnalyticVectorRestrict h k) z = newtonLiftEmbedding k z := by
  unfold newtonLiftEmbedding
  have hz : (z:ℂ) ∈ fourierStrip R := lt_of_lt_of_le z.property h
  simp only [stripExtend_apply _ z.property,stripExtend_apply _ hz]
  rfl

theorem newtonLiftEmbedding_add_periodic {s : ℝ} (k v : NewtonAnalyticVector s) (z : fourierStrip s) :
    newtonLiftEmbedding (k+v) z = newtonLiftEmbedding k z+newtonVectorEval v z := by
  simp only [newtonLiftEmbedding, newtonVectorEval, stripExtend_apply _ z.property,
    Prod.fst_add, Prod.snd_add, Subalgebra.coe_add, BoundedContinuousFunction.add_apply]
  change ((z:ℂ)+(k.1.val z+v.1.val z),_,_) = (((z:ℂ)+k.1.val z)+v.1.val z,_,_)
  rw [add_assoc]

namespace NewtonOldState

variable {R s α T : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

def correctionVector (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) : NewtonAnalyticVector T :=
  newtonEmbeddingDirection (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k))
    (newtonRestrict hT X.slowFrame.P) (newtonRestrict hT (newtonAnalyticExp X.scaleLog)) p

def correctedDisplacement (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) : NewtonAnalyticVector T :=
  newtonAnalyticVectorRestrict (hT.trans h.le) I.k + X.correctionVector hT p

def correctedPath (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) : ℂ → NewtonParameterizedState :=
  newtonLiftPath (X.correctedDisplacement hT p) (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2)

/-- Corrected points in the ambient space use exactly the sampled
physical increment, including both parameter changes. -/
theorem correctedPath_value (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip T) :
    X.correctedPath hT p z = newtonLiftPath I.k I.μ I.ν z +
      (newtonVectorEval (X.correctionVector hT p) z,p.2.2.2.1,p.2.2.2.2) := by
  unfold correctedPath newtonLiftPath correctedDisplacement
  rw [newtonLiftEmbedding_add_periodic,newtonLiftEmbedding_restrict_value]
  rfl

/-- The periodic correction is the literal tangent-frame correction.
The updated embedding does not require an independently given
function together with a pointwise update hypothesis. -/
theorem correctionVector_frame (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip T)
    (ht : (newtonVectorEval (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k)) z).1 ≠ 0) :
    newtonVectorEval (X.correctionVector hT p) z =
      newtonCoupledFrame (newtonVectorEval (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k)) z)
        ht ((newtonRestrict hT X.slowFrame.P).val z) ((newtonRestrict hT X.scaleLog).val z)
        (newtonDirectionAt p z) := by
  apply newtonEmbeddingDirection_actual_at _ _ _ _ p z ht
  exact newtonAnalyticExp_eval X.scaleLog (stripInclusion hT z)

/-- The sampled analytic path for the next iterate. The ambient tube
condition follows from the joint increment budget and the actual
closed-ball inclusion at the old points. Bounds for both derivatives
are taken on that same tube. -/
def correctedAdmissiblePath (X : NewtonOldState I h α) (hT : T ≤ s)
    (p : NewtonDirections (NewtonAnalytic T)) {r C₁ C₂ : ℝ}
    (hball : ∀ z : fourierStrip T, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube)
    (hinc : ∀ z : fourierStrip T,
      ‖((newtonVectorEval (X.correctionVector hT p) z,p.2.2.2.1,p.2.2.2.2):NewtonParameterizedState)‖ ≤ r)
    (hD : ∀ u ∈ I.ambient.tube, ‖I.ambient.first u‖ ≤ C₁)
    (hJ : ∀ u ∈ I.ambient.tube, ‖I.ambient.second u‖ ≤ C₂) : NewtonAdmissiblePath T := by
  have hpath : MapsTo (X.correctedPath hT p) (fourierStrip T) I.ambient.tube := by
    intro z hz
    let ζ : fourierStrip T := ⟨z,hz⟩
    apply hball ζ
    change dist (X.correctedPath hT p (ζ:ℂ)) (newtonLiftPath I.k I.μ I.ν ζ) ≤ r
    rw [X.correctedPath_value hT p ζ,dist_eq_norm,add_sub_cancel_left]
    exact hinc ζ
  exact ⟨I.ambient,X.correctedDisplacement hT p,I.μ+p.2.2.2.1,I.ν+p.2.2.2.2,hpath,
    C₁,C₂,fun z hz => hD _ (hpath hz),fun z hz => hJ _ (hpath hz)⟩

def correctedScaleLog (X : NewtonOldState I h α) (hT : T ≤ s) (η : NewtonAnalytic T) :
    NewtonAnalytic T := newtonRestrict hT X.scaleLog+η

end NewtonOldState

#print axioms newtonLiftEmbedding_restrict_value
#print axioms NewtonOldState.correctedPath_value
#print axioms NewtonOldState.correctionVector_frame

end
end CoupledNewtonData
end BasinCrisis
