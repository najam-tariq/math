import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedScaleInputs

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 1750000 in
set_option maxRecDepth 4200 in
/-- The scale residual of the actual restarted pair is controlled by
the three multiplier variations on the preceding residual strip.
The saved fourth rows cancel before this restriction is made. -/
theorem literal_witnessed_scale_residual_of_multiplier_bounds
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K M B D P₀ PΔ : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K)
    (hU : 0 < newtonFiveWork s w i 4) (hM : M ≤ 11/32)
    (hw₁ : ∀ z, ‖P.nextScaleFrame.nSlow.val z-P.residualLog.F.nSlow.val z‖ ≤ M)
    (hw₂ : ∀ z, ‖Q.nextScaleFrame.nSlow.val z-Q.residualLog.F.nSlow.val z‖ ≤ M)
    (hBase : ∀ z, ‖P.residualLog.F.nSlow.val z-Q.residualLog.F.nSlow.val z‖ ≤ B)
    (hInc : ∀ z, ‖(P.nextScaleFrame.nSlow.val z-P.residualLog.F.nSlow.val z)-
      (Q.nextScaleFrame.nSlow.val z-Q.residualLog.F.nSlow.val z)‖ ≤ D)
    (hOld : ∀ z, ‖newtonMultiplierPredictionError Q.residualLog.F Q.nextScaleFrame
      (Q.residualLog.prediction Q.residualWidth Q.p) z‖ ≤ P₀)
    (hErr : ∀ z, ‖newtonMultiplierPredictionError P.residualLog.F P.nextScaleFrame
      (P.residualLog.prediction P.residualWidth P.p) z-
      newtonMultiplierPredictionError Q.residualLog.F Q.nextScaleFrame
      (Q.residualLog.prediction Q.residualWidth Q.p) z‖ ≤ PΔ) :
    ‖(newtonSampleScaleDefect X'.old.slowFrame X'.old.scaleLog-
      newtonSampleScaleDefect Y'.old.slowFrame Y'.old.scaleLog).val‖ ≤
      (4*M*D+16*M^2*B)+(2*PΔ+4*P₀*B) := by
  let U := newtonFiveWork s w i 4
  let g := newtonSampleScaleDefect P.nextScaleFrame (P.residualOldLog+P.η)
  let f₀ := newtonSampleScaleDefect Q.nextScaleFrame (Q.residualOldLog+Q.η)
  let h := (newtonMeasuredActive_lt s hw (i+1)).le
  let F := P.residualLog.F
  let G := Q.residualLog.F
  let J := P.residualLog.prediction P.residualWidth P.p
  let N := Q.residualLog.prediction Q.residualWidth Q.p
  let cap := (4*M*D+16*M^2*B)+(2*PΔ+4*P₀*B)
  have hRest : ‖(newtonSampleScaleDefect X'.old.slowFrame X'.old.scaleLog-
      newtonSampleScaleDefect Y'.old.slowFrame Y'.old.scaleLog).val‖ ≤ ‖(g-f₀).val‖ := by
    rw [P.scaleTaylorRestart,Q.scaleTaylorRestart,← map_sub]
    exact newtonRestrict_val_norm_le h (g-f₀)
  have hPoint (z : fourierStrip U) : ‖(g-f₀).val z‖ ≤ cap := by
    have hz := newton_actual_scale_mixed_bound F P.nextScaleFrame G Q.nextScaleFrame
      P.residualOldLog Q.residualOldLog P.η Q.η J N P.scaleTaylorSolvedRow Q.scaleTaylorSolvedRow z hM (hw₁ z) (hw₂ z)
    dsimp only at hz
    have hM₀ := (norm_nonneg _).trans (hw₂ z)
    have hB₀ := (norm_nonneg _).trans (hBase z)
    have hP₀ := (norm_nonneg _).trans (hOld z)
    have hQ := (pow_le_pow_left₀ (norm_nonneg _) (hw₂ z) 2 : _ ≤ M^2)
    apply hz.trans
    refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (hInc z) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num)) (hBase z) (norm_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left (hErr z) (by norm_num)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hOld z) (by norm_num)) (hBase z) (norm_nonneg _) (by positivity)
  have z₀ : (0:ℂ) ∈ fourierStrip U := by simpa [fourierStrip,U] using hU
  apply hRest.trans
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hPoint ⟨0,z₀⟩))).2 hPoint

#print axioms literal_witnessed_scale_residual_of_multiplier_bounds

end
end CoupledNewtonData
end BasinCrisis
