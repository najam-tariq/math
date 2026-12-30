import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedScaleInputs

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem refine_same_analytic {U : ℝ} (f : NewtonAnalytic U) :
    newtonRestrict (le_refl U) f = f := by
  apply Subtype.ext
  ext z
  rfl

private theorem refine_same_vector {U : ℝ} (x : NewtonAnalyticVector U) :
    newtonAnalyticVectorRestrict (le_refl U) x = x :=
  Prod.ext (refine_same_analytic x.1) (Prod.ext (refine_same_analytic x.2.1) (refine_same_analytic x.2.2))

private theorem refine_same_block {U : ℝ} (x : NewtonBlockIncrement U) :
    newtonBlockIncrementRestrict (le_refl U) x = x :=
  Prod.ext (refine_same_analytic x.1) (Prod.ext (refine_same_analytic x.2.1)
    (Prod.ext (refine_same_analytic x.2.2.1) (refine_same_analytic x.2.2.2)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
/-- The three Taylor columns and their normal prediction are
unchanged by moving the direction to the refined strip while
keeping the original response strip. -/
theorem NewtonLiteralStepWitness.scale_prediction_refined
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K t : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K)
    (ht : t ≤ newtonFiveWork s w i 2) (hU : newtonFiveWork s w i 4 < t) :
    let b := P.residualWidth.le.trans P.directionWidth
    let I := X.old.logInputs (ht.trans P.directionWidth) b
    let p := newtonDirectionRestrict ht P.p
    I.deltaTangent hU p = P.residualLog.deltaTangent P.residualWidth P.p ∧
      I.deltaFast hU p = P.residualLog.deltaFast P.residualWidth P.p ∧
      I.deltaSlow hU p = P.residualLog.deltaSlow P.residualWidth P.p ∧
      I.prediction hU p = P.residualLog.prediction P.residualWidth P.p := by
  intro b I p
  let U := newtonFiveWork s w i 4
  let J := P.residualLog.restrict ht (le_refl U)
  have hI : J = I := X.old.logInputs_restrict P.directionWidth b ht (le_refl U)
  have hT := P.residualLog.deltaTangent_restrict ht (le_refl U) P.residualWidth hU P.p
  have hF := P.residualLog.deltaFast_restrict ht (le_refl U) P.residualWidth hU P.p
  have hS := P.residualLog.deltaSlow_restrict ht (le_refl U) P.residualWidth hU P.p
  have hN := P.residualLog.prediction_restrict ht (le_refl U) P.residualWidth hU P.p
  simp only [refine_same_vector] at hT hF hS
  simp only [refine_same_block] at hN
  exact ⟨(congrArg (fun F => F.deltaTangent hU p) hI.symm).trans hT,
    (congrArg (fun F => F.deltaFast hU p) hI.symm).trans hF,
    (congrArg (fun F => F.deltaSlow hU p) hI.symm).trans hS,
    (congrArg (fun F => F.prediction hU p) hI.symm).trans hN⟩

#print axioms NewtonLiteralStepWitness.scale_prediction_refined

end
end CoupledNewtonData
end BasinCrisis
