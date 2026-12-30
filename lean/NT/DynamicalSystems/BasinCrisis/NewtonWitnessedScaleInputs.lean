import NT.DynamicalSystems.BasinCrisis.NewtonLiteralConjugacyTransport
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalPhysicalScaleReads
import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleMixed

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLiteralStepWitness

noncomputable section

variable {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K : ℝ} {hw : 0 < w} {i : ℕ}
  {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}

/-- The output columns are sampled from the admitted correction,
before restricting the path to the next active strip. -/
def nextScaleColumns (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonSampledColumns (newtonFiveWork s w i 4) :=
  newtonSampledColumns P.admitted.path P.residualWidth α

theorem nextScaleTangentLower (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    ∀ z, (1/2:ℝ) ≤ ‖P.nextScaleColumns.tangent.1.val z‖ :=
  P.admitted.near.tangentLower

theorem nextScaleNormalNear (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NearStripNormal (newtonFiveWork s w i 4)
      (P.nextScaleColumns.normal P.nextScaleTangentLower).stripValues X.old.L :=
  P.admitted.near.normal_near P.nextScaleTangentLower

def nextScaleFrame (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonSlowOperatorFrame (newtonFiveWork s w i 4) α :=
  P.nextScaleColumns.solveSlowFrame α P.nextScaleTangentLower X.old.large P.nextScaleNormalNear

def scaleTaylorData (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonScaleData (newtonFiveWork s w i 4) α :=
  X.old.canonicalScaleData P.directionWidth (P.residualWidth.le.trans P.directionWidth) P.residualWidth
    P.p P.η P.nextScaleColumns P.nextScaleTangentLower P.nextScaleNormalNear

theorem scaleTaylorFrameReads (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonScaleFrameReads P.scaleTaylorData P.residualLog.F P.nextScaleFrame
      (P.residualLog.prediction P.residualWidth P.p) :=
  X.old.canonicalScaleData_frameReads P.directionWidth (P.residualWidth.le.trans P.directionWidth)
    P.residualWidth P.p P.η P.nextScaleColumns P.nextScaleTangentLower P.nextScaleNormalNear

def scaleTaylorAmbientReads (P : NewtonLiteralStepWitness X X' δ ε ρ K) {μ ν : ℝ}
    (hμ : X.path.μ = (μ:ℂ)) (hν : X.path.ν = (ν:ℂ)) :
    NewtonScaleAmbientReads (X.old.conjugacyDataAt P.directionWidth P.residualWidth.le μ ν P.p)
      P.scaleTaylorData :=
  X.old.canonicalPhysicalScaleReads P.directionWidth P.residualWidth hμ hν P.p P.η P.admitted.path
    P.admitted.map_eq P.admitted.embedding_eq P.admitted.height_eq P.admitted.angle_eq
    P.nextScaleTangentLower P.nextScaleNormalNear

def residualOldLog (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonAnalytic (newtonFiveWork s w i 4) :=
  newtonRestrict (P.residualWidth.le.trans P.directionWidth) X.old.scaleLog

set_option maxHeartbeats 500000 in
/-- The fourth-row cancellation uses the exact old log, exact
prediction, and saved correction. -/
theorem scaleTaylorSolvedRow (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    newtonCohomology (newtonFiveWork s w i 4) α P.η+
      P.residualLog.F.logBlockResponse (P.residualLog.prediction P.residualWidth P.p) =
      -newtonSampleScaleDefect P.residualLog.F P.residualOldLog := by
  have h := P.admitted.rows.scale
  dsimp only [NewtonAmbientLogInputs.response,LinearMap.comp_apply] at h
  dsimp only [residualLog,residualOldLog]
  with_reducible exact h

/-- The scale residual of the next actual stage is the restriction
of the saved step's nonlinear Taylor output. -/
theorem scaleTaylorRestart (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    newtonSampleScaleDefect X'.old.slowFrame X'.old.scaleLog =
      newtonRestrict (newtonMeasuredActive_lt s hw (i+1)).le
        (newtonSampleScaleDefect P.nextScaleFrame (P.residualOldLog+P.η)) :=
  P.restart_scale_eq P.nextScaleFrame rfl

end
end NewtonLiteralStepWitness

#print axioms NewtonLiteralStepWitness.scaleTaylorFrameReads
#print axioms NewtonLiteralStepWitness.scaleTaylorAmbientReads
#print axioms NewtonLiteralStepWitness.scaleTaylorSolvedRow
#print axioms NewtonLiteralStepWitness.scaleTaylorRestart

end CoupledNewtonData
end BasinCrisis
