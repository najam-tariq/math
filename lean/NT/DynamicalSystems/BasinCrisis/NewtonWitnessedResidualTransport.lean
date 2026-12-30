import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleRecurrence
import NT.DynamicalSystems.BasinCrisis.NewtonSampledRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem old_state_same_path_normal {R s α : ℝ}
    {I J : NewtonAdmissiblePath R} {h : s < R} (X : NewtonOldState I h α) (Y : NewtonOldState J h α)
    (e : I = J) : X.slowFrame.N = Y.slowFrame.N := by
  subst J
  rfl

/-- The next measured outer residual is the actual residual at the
admitted correction, on the same width. -/
theorem NewtonLiteralStepWitness.restart_conjugacy_eq
    {A : NewtonDeckAmbient} {s w α L E E' δ ε ρ K : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {Y : NewtonLiteralStage A s w α L E' hw (i+1)}
    (N : NewtonLiteralStepWitness X Y δ ε ρ K)
    (z : fourierStrip (newtonFiveWork s w i 4)) :
    newtonLiteralConjugacyDefect Y.path.ambient Y.path.k Y.path.μ Y.path.ν α z =
      newtonLiteralConjugacyDefect N.admitted.path.ambient N.admitted.path.k
        N.admitted.path.μ N.admitted.path.ν α z := by
  rw [N.nextPath]
  exact N.admitted.path.restrict_conjugacyDefect N.residualWidth.le α z

/-- At restart the actual scale defect is the restriction of the
one with the newly sampled slow graph at the residual width. -/
theorem NewtonLiteralStepWitness.restart_scale_eq
    {A : NewtonDeckAmbient} {s w α L E E' δ ε ρ K : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {Y : NewtonLiteralStage A s w α L E' hw (i+1)}
    (N : NewtonLiteralStepWitness X Y δ ε ρ K)
    (F : NewtonSlowOperatorFrame (newtonFiveWork s w i 4) α)
    (hF : F.N = (newtonSampledColumns N.admitted.path N.residualWidth α).normal N.admitted.near.tangentLower) :
    newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog =
      newtonRestrict (newtonMeasuredActive_lt s hw (i+1)).le
        (newtonSampleScaleDefect F (X.old.correctedScaleLog (N.residualWidth.le.trans N.directionWidth) N.η)) := by
  let h := newtonMeasuredActive_lt s hw (i+1)
  let G := N.admitted.restartOldState h
  have hN := old_state_same_path_normal Y.old G N.nextPath
  have hG : G.slowFrame.N = (F.restrict h.le).N := by
    change (newtonSampledColumns N.admitted.restartPath h α).normal (N.admitted.restart_tangent_lower h) =
      newtonNormalRestrict h.le F.N
    rw [hF]
    exact N.admitted.restart_normal h
  rw [newtonSampleScaleDefect_restrict,N.nextLog]
  exact newtonSampleScaleDefect_congr_frame (hN.trans hG) _

/-- Transport mixed residual bounds on the two actual admitted
outputs to the pair of selected next active states. -/
theorem witnessed_pair_residual_restart
    {A : NewtonDeckAmbient} {s w α β L E E' F F' δ ε ρ K D : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {X' : NewtonLiteralStage A s w α L E' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L F hw i} {Y' : NewtonLiteralStage A s w β L F' hw (i+1)}
    (U : NewtonLiteralStepWitness X X' δ ε ρ K) (V : NewtonLiteralStepWitness Y Y' δ ε ρ K)
    (P : NewtonSlowOperatorFrame (newtonFiveWork s w i 4) α)
    (Q : NewtonSlowOperatorFrame (newtonFiveWork s w i 4) β)
    (hP : P.N = (newtonSampledColumns U.admitted.path U.residualWidth α).normal U.admitted.near.tangentLower)
    (hQ : Q.N = (newtonSampledColumns V.admitted.path V.residualWidth β).normal V.admitted.near.tangentLower)
    (hC : ∀ z : fourierStrip (newtonFiveWork s w i 4),
      ‖newtonLiteralConjugacyDefect U.admitted.path.ambient U.admitted.path.k
          U.admitted.path.μ U.admitted.path.ν α z-
        newtonLiteralConjugacyDefect V.admitted.path.ambient V.admitted.path.k
          V.admitted.path.μ V.admitted.path.ν β z‖ ≤ D)
    (hS : ‖(newtonSampleScaleDefect P (X.old.correctedScaleLog (U.residualWidth.le.trans U.directionWidth) U.η)-
      newtonSampleScaleDefect Q (Y.old.correctedScaleLog (V.residualWidth.le.trans V.directionWidth) V.η)).val‖ ≤ D) :
    NewtonLiteralPairResidual X' Y' D := by
  constructor
  · intro z
    rw [U.restart_conjugacy_eq,V.restart_conjugacy_eq]
    exact hC z
  · rw [U.restart_scale_eq P hP,V.restart_scale_eq Q hQ,← map_sub]
    exact (newtonRestrict_val_norm_le _ _).trans hS

#print axioms NewtonLiteralStepWitness.restart_conjugacy_eq
#print axioms NewtonLiteralStepWitness.restart_scale_eq
#print axioms witnessed_pair_residual_restart

end
end CoupledNewtonData
end BasinCrisis
