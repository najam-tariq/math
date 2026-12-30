import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedPhysicalBudget
import NT.DynamicalSystems.BasinCrisis.NewtonConjugacyMixedBound
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedResidualTransport

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

namespace NewtonOldState

variable {R S T U α μ ν : ℝ} {I : NewtonAdmissiblePath R} {h : S < R}

theorem conjugacyDataAt_bareOld (X : NewtonOldState I h α) (hT : T ≤ S) (hU : U ≤ T)
    (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ)) (p : NewtonDirections (NewtonAnalytic T)) (z : ℂ) :
    (X.conjugacyDataAt hT hU μ ν p).bareOld z = newtonLiftPath I.k I.μ I.ν z := by
  change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
  rw [← hμ,← hν]
  rfl

theorem conjugacyDataAt_oldDefect (X : NewtonOldState I h α) (hT : T ≤ S) (hU : U ≤ T)
    (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ)) (p : NewtonDirections (NewtonAnalytic T)) (z : ℂ) :
    (X.conjugacyDataAt hT hU μ ν p).oldDefect z =
      newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z := by
  unfold NewtonConjugacyData.oldDefect
  rw [X.conjugacyDataAt_bareOld hT hU hμ hν p z]
  rfl

theorem conjugacyDataAt_scaleDefect (X : NewtonOldState I h α) (hT : T ≤ S) (hU : U ≤ T)
    (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip U) :
    (X.conjugacyDataAt hT hU μ ν p).oldScaleDefect z =
      (newtonSampleScaleDefect X.slowFrame X.scaleLog).val (stripInclusion (hU.trans hT) z) := by
  let w := stripInclusion (hU.trans hT) z
  have hm : (X.conjugacyDataAt hT hU μ ν p).oldMultiplier z = X.slowFrame.nSlow.val w :=
    (X.oldMultiplier_eval w).symm
  unfold NewtonConjugacyData.oldScaleDefect
  rw [hm,newtonSampleScaleDefect_eval]
  rfl

/-- Realizing the conjugacy coordinates on a residual strip does not
change their physical increment. -/
theorem conjugacyDataAt_stepIncrement (X : NewtonOldState I h α) (hT : T ≤ S) (hU : U ≤ T)
    (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ)) (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip U) :
    (X.conjugacyDataAt hT hU μ ν p).stepIncrement z =
      (newtonVectorEval (X.correctionVector hT p) (stripInclusion hU z),p.2.2.2.1,p.2.2.2.2) := by
  let w := stripInclusion hU z
  let J := X.conjugacyDataAt hT hU μ ν p
  let v := J.currentFrame z (newtonDirectionAt J.p z)
  have hRead := X.conjugacyDataAt_reads hT hU hμ hν p
  have h₁ : newtonLiftEmbedding (X.correctedDisplacement hT p) w = newtonLiftEmbedding I.k w+v :=
    hRead.updated z
  have h₂ : newtonLiftEmbedding (X.correctedDisplacement hT p) w =
      newtonLiftEmbedding I.k w+newtonVectorEval (X.correctionVector hT p) w := by
    unfold correctedDisplacement
    rw [newtonLiftEmbedding_add_periodic,newtonLiftEmbedding_restrict_value]
  have he := add_left_cancel (h₁.symm.trans h₂)
  change (v,p.2.2.2.1,p.2.2.2.2) = _
  exact congrArg (fun x : NewtonFrameVec => (x,p.2.2.2.1,p.2.2.2.2)) he

end NewtonOldState

set_option maxHeartbeats 700000 in
/-- The same physical increment is evaluated by the saved correction
on the refined direction strip and by the actual top-row data on the
residual strip. -/
theorem NewtonLiteralStepWitness.conjugacy_increment_refined
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K t μ ν : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K) (ht : t ≤ newtonFiveWork s w i 2)
    (hU : newtonFiveWork s w i 4 ≤ t) (hμ : X.path.μ = (μ:ℂ)) (hν : X.path.ν = (ν:ℂ))
    (z : fourierStrip (newtonFiveWork s w i 4)) :
    (X.old.conjugacyDataAt P.directionWidth P.residualWidth.le μ ν P.p).stepIncrement z =
      newtonPhysicalVariationEval (P.refinedPhysical ht) (stripInclusion hU z) := by
  let p := newtonDirectionRestrict ht P.p
  let w := stripInclusion hU z
  have h := X.old.conjugacyDataAt_stepIncrement P.directionWidth P.residualWidth.le hμ hν P.p z
  have hc := X.old.correctionVector_restrict P.directionWidth ht P.p
  have he : newtonVectorEval (X.old.correctionVector (ht.trans P.directionWidth) p) w =
      newtonVectorEval (X.old.correctionVector P.directionWidth P.p) (stripInclusion P.residualWidth.le z) := by
    rw [hc]
    rfl
  exact h.trans (congrArg (fun x : NewtonFrameVec => (x,P.p.2.2.2.1,P.p.2.2.2.2)) he.symm)

theorem NewtonLiteralStepWitness.conjugacy_newDefect_eq
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K μ ν : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K)
    (hμ : X.path.μ = (μ:ℂ)) (hν : X.path.ν = (ν:ℂ))
    (z : fourierStrip (newtonFiveWork s w i 4)) :
    (X.old.conjugacyDataAt P.directionWidth P.residualWidth.le μ ν P.p).newDefect z =
      newtonLiteralConjugacyDefect X'.path.ambient X'.path.k X'.path.μ X'.path.ν α z := by
  rw [P.restart_conjugacy_eq z,P.admitted.embedding_eq,P.admitted.height_eq,P.admitted.angle_eq,P.admitted.map_eq]
  change X.path.ambient.G (newtonLiftPath (X.old.correctedDisplacement P.directionWidth P.p)
      ((μ:ℂ)+P.p.2.2.2.1) ((ν:ℂ)+P.p.2.2.2.2) z) -
        newtonLiftEmbedding (X.old.correctedDisplacement P.directionWidth P.p) ((z:ℂ)+(α:ℂ)) = _
  rw [← hμ,← hν]
  rfl

#print axioms NewtonOldState.conjugacyDataAt_stepIncrement
#print axioms NewtonLiteralStepWitness.conjugacy_increment_refined
#print axioms NewtonLiteralStepWitness.conjugacy_newDefect_eq

end
end CoupledNewtonData
end BasinCrisis
