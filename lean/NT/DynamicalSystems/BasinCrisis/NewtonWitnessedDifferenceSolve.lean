import NT.DynamicalSystems.BasinCrisis.NewtonExactDifferenceSolve
import NT.DynamicalSystems.BasinCrisis.NewtonDifferenceSolveWidths
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedStageMovement
import NT.DynamicalSystems.BasinCrisis.NewtonRetainedCoefficientRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

namespace NewtonLiteralStepWitness

variable {Ambient : NewtonDeckAmbient} {s w α L e e' δ ε ρ K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage Ambient s w α L e hw i} {X' : NewtonLiteralStage Ambient s w α L e' hw (i+1)}

def residualLog (P : NewtonLiteralStepWitness X X' δ ε ρ K) :
    NewtonAmbientLogInputs (newtonFiveWork s w i 2) (newtonFiveWork s w i 4) α :=
  X.old.logInputs P.directionWidth (P.residualWidth.le.trans P.directionWidth)

def residualHeightDatum (P : NewtonLiteralStepWitness X X' δ ε ρ K) : NewtonAnalytic (newtonFiveWork s w i 4) :=
  -newtonSampleScaleDefect P.residualLog.F
    (newtonRestrict (P.residualWidth.le.trans P.directionWidth) X.old.scaleLog)

theorem residual_log_restrict (P : NewtonLiteralStepWitness X X' δ ε ρ K)
    {t h : ℝ} (ht : t ≤ newtonFiveWork s w i 2) (hh : h ≤ newtonFiveWork s w i 4) (hht : h < t)
    (p : NewtonDirections (NewtonAnalytic (newtonFiveWork s w i 2))) :
    (P.residualLog.restrict ht hh).response hht (newtonDirectionRestrict ht p) =
      newtonRestrict hh (P.residualLog.response P.residualWidth p) :=
  P.residualLog.response_restrict ht hh P.residualWidth hht p

end NewtonLiteralStepWitness

/-- The two exact log-row data at the residual width inherit the
mixed old scale residual bound from the selected stages. -/
theorem literal_witnessed_height_data_difference
    {Ambient : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K E : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage Ambient s w α L e hw i} {X' : NewtonLiteralStage Ambient s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage Ambient s w β L f hw i} {Y' : NewtonLiteralStage Ambient s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K)
    (h : NewtonLiteralPairResidual X Y E) :
    ‖(P.residualHeightDatum-Q.residualHeightDatum).val‖ ≤ E := by
  let r := newtonRestrict (P.residualWidth.le.trans P.directionWidth)
  let d := newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog
  let e := newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog
  have hP : P.residualHeightDatum = -(r d) := by
    change -newtonSampleScaleDefect (X.old.slowFrame.restrict _) (r X.old.scaleLog) = _
    rw [newtonSampleScaleDefect_restrict]
  have hQ : Q.residualHeightDatum = -(r e) := by
    change -newtonSampleScaleDefect (Y.old.slowFrame.restrict _) (r Y.old.scaleLog) = _
    rw [newtonSampleScaleDefect_restrict]
  rw [hP,hQ,show -r d- -r e = -(r d-r e) by abel,← map_sub]
  change ‖-(r (d-e)).val‖ ≤ _
  rw [norm_neg]
  exact (newtonRestrict_val_norm_le _ _).trans h.scale

#print axioms NewtonLiteralStepWitness.residual_log_restrict
#print axioms literal_witnessed_height_data_difference

end
end CoupledNewtonData
end BasinCrisis
