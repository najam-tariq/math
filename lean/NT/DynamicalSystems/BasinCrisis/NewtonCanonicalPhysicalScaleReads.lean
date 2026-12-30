import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalScaleEquations
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalPredictedColumns
import NT.DynamicalSystems.BasinCrisis.NewtonConstructedResidualRestriction

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α T U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

set_option maxHeartbeats 1700000 in
/-- The old, new and predicted scale columns are evaluations at the
same actual ambient points and increment as the conjugacy correction.
The predicted tangent is the exact derivative change. -/
def canonicalPhysicalScaleReads (X : NewtonOldState I h α) (hT : T ≤ s) (hUT : U < T)
    {μ ν : ℝ} (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ))
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (I' : NewtonAdmissiblePath T)
    (hA : I'.ambient = I.ambient) (hk : I'.k = X.correctedDisplacement hT p)
    (hμ' : I'.μ = I.μ+p.2.2.2.1) (hν' : I'.ν = I.ν+p.2.2.2.2)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I' hUT α).tangent.1.val z‖)
    (hn : NearStripNormal U ((newtonSampledColumns I' hUT α).normal hy).stripValues X.L) :
    NewtonScaleAmbientReads (X.conjugacyDataAt hT hUT.le μ ν p)
      (X.canonicalScaleData hT (hUT.le.trans hT) hUT p η (newtonSampledColumns I' hUT α) hy hn) := by
  let hU := hUT.le.trans hT
  let J := X.logInputs hT hU
  let C := X.conjugacyDataAt hT hUT.le μ ν p
  let Y := newtonSampledColumns I' hUT α
  let W := X.canonicalScaleData hT hU hUT p η Y hy hn
  let tangent (z : fourierStrip U) := newtonVectorEval Y.tangent z
  have hRead := X.conjugacyDataAt_reads hT hUT.le hμ hν p
  have hold (z : ℂ) : C.bareOld z = newtonLiftPath I.k I.μ I.ν z := by
    change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
    rw [hμ,hν]
    rfl
  have hnew (z : ℂ) : C.newState z = newtonLiftPath I'.k I'.μ I'.ν z := by
    change (newtonLiftEmbedding (X.correctedDisplacement hT p) z,
      (μ:ℂ)+p.2.2.2.1,(ν:ℂ)+p.2.2.2.2) = newtonLiftPath I'.k I'.μ I'.ν z
    rw [hk,hμ',hν',hμ,hν]
    rfl
  have hincrement (z : fourierStrip U) :
      C.physicalIncrement z =
        (newtonVectorEval (X.correctionVector hT p) (stripInclusion hUT.le z),p.2.2.2.1,p.2.2.2.2) := by
    have e := C.newState_eq hRead z
    rw [hnew,hold,hk,hμ',hν'] at e
    have ee := X.correctedPath_value hT p (stripInclusion hUT.le z)
    change newtonLiftPath (X.correctedDisplacement hT p) (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2) z = _ at ee
    exact add_left_cancel (e.symm.trans ee)
  refine ⟨tangent,?_,I.ambient.second,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro z
    change HasDerivAt (newtonLiftEmbedding (X.correctedDisplacement hT p)) (tangent z) ((z:ℂ)+(α:ℂ))
    rw [← hk]
    exact newtonSampledColumns_tangent I' hUT α z
  · intro z
    change (⟨newtonVectorEval J.tangent z,newtonVectorEval J.fast z,newtonVectorEval J.slow z⟩ :
      MovingFrameColumns ℂ) = ambientMovingFrameColumns (I.ambient.first (C.bareOld z)) _
    rw [hold]
    have hf := I.sampleFirst_eval h.le ambientFastDirection (stripInclusion hU z)
    have hg := I.sampleFirst_eval h.le ambientSlowDirection (stripInclusion hU z)
    change newtonVectorEval J.fast z = _ at hf
    change newtonVectorEval J.slow z = _ at hg
    rw [hf,hg]
    rfl
  · intro z
    change (⟨tangent z,newtonVectorEval Y.fast z,newtonVectorEval Y.slow z⟩ : MovingFrameColumns ℂ) =
      ambientMovingFrameColumns (I.ambient.first (C.newState z)) (tangent z)
    rw [hnew]
    have hf := I'.sampleFirst_eval hUT.le ambientFastDirection z
    have hg := I'.sampleFirst_eval hUT.le ambientSlowDirection z
    change newtonVectorEval Y.fast z = _ at hf
    change newtonVectorEval Y.slow z = _ at hg
    rw [hf,hg,hA]
    rfl
  · intro z
    change (⟨newtonVectorEval (J.deltaTangent hUT p) z,newtonVectorEval (J.deltaFast hUT p) z,
      newtonVectorEval (J.deltaSlow hUT p) z⟩ : MovingFrameColumns ℂ) =
      ambientMovingFrameColumns (I.ambient.second (C.bareOld z) (C.physicalIncrement z))
        (tangent z-C.samples.tangent z)
    have ht := X.literal_predicted_tangent_actual hT hUT p z
    have hc := X.literal_predicted_normal_columns_actual hT hUT p z
    change newtonVectorEval (J.deltaTangent hUT p) z =
      newtonVectorEval (newtonLiftTangent hUT (X.correctedDisplacement hT p)) (stripTranslation U α z) -
        newtonVectorEval J.tangent z at ht
    rw [← hk] at ht
    change newtonVectorEval (J.deltaTangent hUT p) z = tangent z-C.samples.tangent z at ht
    have hInc := hincrement z
    rw [ht,hold,hInc]
    exact congrArg₂ (fun f g : NewtonFrameVec => (⟨tangent z-C.samples.tangent z,f,g⟩ : MovingFrameColumns ℂ))
      hc.1 hc.2

#print axioms canonicalPhysicalScaleReads

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
