import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalActiveStep
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHessianTables

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α T U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- The predicted tangent column has no nonlinear discrepancy. The
canonical periodic displacement is linear in the solved direction,
and its derivative is the actual tangent change. -/
theorem literal_predicted_tangent_actual (X : NewtonOldState I h α) (hT : T ≤ s) (hUT : U < T)
    (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip U) :
    let J := X.logInputs hT (hUT.le.trans hT)
    newtonVectorEval (J.deltaTangent hUT p) z =
      newtonVectorEval (newtonLiftTangent hUT (X.correctedDisplacement hT p)) (stripTranslation U α z) -
      newtonVectorEval J.tangent z := by
  let hU := hUT.le.trans hT
  let J := X.logInputs hT hU
  let q := stripTranslation U α z
  let hUR := lt_of_lt_of_le hUT (hT.trans h.le)
  change newtonVectorEval (newtonTangentDirection hUT α (X.correctionVector hT p)) z =
    newtonVectorEval (newtonLiftTangent hUT (newtonAnalyticVectorRestrict (hT.trans h.le) I.k +
      X.correctionVector hT p)) q - newtonVectorEval J.tangent z
  rw [newtonLiftTangent_corrected,newtonVectorEval_add]
  have hOld : newtonVectorEval (newtonLiftTangent hUR I.k) q = newtonVectorEval J.tangent z := rfl
  rw [hOld,add_sub_cancel_left]
  rfl

/-- The two predicted ambient jet changes are the true Hessian
applied to the joint embedding and physical parameter correction. -/
theorem literal_predicted_normal_columns_actual (X : NewtonOldState I h α) (hT : T ≤ s)
    (hUT : U < T) (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip U) :
    let J := X.logInputs hT (hUT.le.trans hT)
    let D := I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
    let v : NewtonParameterizedState :=
      (newtonVectorEval (X.correctionVector hT p) (stripInclusion hUT.le z),p.2.2.2.1,p.2.2.2.2)
    newtonVectorEval (J.deltaFast hUT p) z = D v ambientFastDirection ∧
      newtonVectorEval (J.deltaSlow hUT p) z = D v ambientSlowDirection := by
  let J := X.logInputs hT (hUT.le.trans hT)
  let D := I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
  let v := J.phys p
  let hUR := (hUT.le.trans hT).trans h.le
  have hc (w : NewtonParameterizedState) :
      newtonVectorEval (newtonColumnResponse hUT.le (I.sampleHessian hUR w) v) z =
        D (newtonVectorEval v.1 (stripInclusion hUT.le z),v.2.1,v.2.2) w := by
    let F := (D.flip w)
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := I.sampleHessian_eval hUR w z
    exact newtonColumnResponse_actual hUT.le (I.sampleHessian hUR w) v z F h₁ h₂ h₃ h₄ h₅
  exact ⟨hc ambientFastDirection,hc ambientSlowDirection⟩

#print axioms literal_predicted_tangent_actual
#print axioms literal_predicted_normal_columns_actual

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
