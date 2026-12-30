import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTopForcing
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshHeightForcing
import NT.DynamicalSystems.BasinCrisis.NewtonQuantitativeKernelTrace

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem restrict_same_width {U : ℝ} (f : NewtonAnalytic U) :
    newtonRestrict (le_refl U) f = f := by
  apply Subtype.ext
  ext z
  rfl

private theorem scale_row_restrict_same_width {U α : ℝ}
    (η z g : NewtonAnalytic U) (h : newtonCohomology U α η+z = g) :
    newtonCohomology U α η+newtonRestrict (le_refl U) z = newtonRestrict (le_refl U) g :=
  (congrArg (fun x => newtonCohomology U α η+x) (restrict_same_width z)).trans
    (h.trans (restrict_same_width g).symm)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
/-- Use the exact forcing budgets and the normalized kernel in the
witnessed rows. The result compares the two corrections that actually
produced the successor stages. -/
theorem literal_witnessed_exact_comparison_solve
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ R S t h u γ τ K E : ℝ}
    {hw : 0 < w} {i n : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hT : 0 < newtonFiveWork s w i 2) (hU : 0 < newtonFiveWork s w i 4)
    (hR : R < newtonFiveWork s w i 2) (hSR : S < R) (htS : t < S) (ht : 0 < t)
    (hhU : h < newtonFiveWork s w i 4) (huh : u < h) (hu : 0 < u) (hht : h < t)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hGap₁ : R-S ≤ 1) (hGap₂ : S-t ≤ 1) (hGap₃ : h-u ≤ 1)
    (hLoss₁ : newtonGapCost R S n γ ≤ K) (hLoss₂ : newtonGapCost S t n γ ≤ K)
    (hLoss₃ : newtonGapCost h u n γ ≤ K)
    (hB : NewtonColumnsBound (X.old.coefficients.map (newtonRestrict P.directionWidth)) K)
    (W : NewtonQuantitativeKernel (α:=α) (K:=K) hT
      (X.old.coefficients.map (newtonRestrict P.directionWidth))
      (newtonRestrict P.directionWidth X.old.input.fastDiagonal)
      (P.residualLog.response P.residualWidth) hU)
    (hJ : ∀ p, ‖((P.residualLog.restrict ((htS.trans hSR).trans hR).le hhU.le).response hht p).val‖ ≤
      K*newtonDirectionSize p)
    (hTop : NewtonResidualsBound (newtonTopDifferenceData (α:=α) (β:=β) hR.le
      (X.old.coefficients.map (newtonRestrict P.directionWidth))
      (Y.old.coefficients.map (newtonRestrict Q.directionWidth))
      (newtonRestrict P.directionWidth X.old.input.fastDiagonal)
      (newtonRestrict Q.directionWidth Y.old.input.fastDiagonal) Q.p) E)
    (hHeight : ‖(newtonRestrict hhU.le (newtonHeightDifferenceAt α β
      (P.residualLog.response P.residualWidth) (Q.residualLog.response Q.residualWidth)
      P.residualHeightDatum Q.residualHeightDatum Q.p Q.η (le_refl _))).val‖ ≤ E) :
    newtonDirectionSize (newtonDirectionRestrict ((htS.trans hSR).trans hR).le (P.p-Q.p)) ≤ K^46*E ∧
      ‖(newtonRestrict (huh.trans hhU).le (P.η-Q.η)).val‖ ≤ K^48*E := by
  let T := newtonFiveWork s w i 2
  let U := newtonFiveWork s w i 4
  let B := X.old.coefficients.map (newtonRestrict P.directionWidth)
  let C := Y.old.coefficients.map (newtonRestrict Q.directionWidth)
  let Λ := newtonRestrict P.directionWidth X.old.input.fastDiagonal
  let M := newtonRestrict Q.directionWidth Y.old.input.fastDiagonal
  let J := P.residualLog.response P.residualWidth
  let L' := Q.residualLog.response Q.residualWidth
  let J' := (P.residualLog.restrict ((htS.trans hSR).trans hR).le hhU.le).response hht
  let g := P.residualHeightDatum
  let f₀ := Q.residualHeightDatum
  have hj (p : NewtonDirections (NewtonAnalytic T)) :
      J' (newtonDirectionRestrict ((htS.trans hSR).trans hR).le p) =
        newtonRestrict (hhU.le.trans (le_refl U)) (J p) :=
    P.residual_log_restrict ((htS.trans hSR).trans hR).le hhU.le hht p
  have hp0 : newtonCohomology U α P.η+J P.p = g := by
    have hp := P.admitted.rows.scale
    dsimp only at hp
    dsimp only [J,g,U,NewtonLiteralStepWitness.residualHeightDatum,NewtonLiteralStepWitness.residualLog]
    with_reducible exact hp
  have hq0 : newtonCohomology U β Q.η+L' Q.p = f₀ := by
    have hq := Q.admitted.rows.scale
    dsimp only at hq
    dsimp only [L',f₀,U,NewtonLiteralStepWitness.residualHeightDatum,NewtonLiteralStepWitness.residualLog]
    with_reducible exact hq
  have hp := @scale_row_restrict_same_width U α P.η (J P.p) g hp0
  have hq := @scale_row_restrict_same_width U β Q.η (L' Q.p) f₀ hq0
  refine @newton_exact_difference_solve_budget T U U R S t h u α β γ τ K E hT B C Λ M
    W.kernel hR hSR htS ht (le_refl U) hhU huh hu hγ hα n hn hK hE
    hGap₁ hGap₂ hGap₃ hLoss₁ hLoss₂ hLoss₃ ?_ ?_ ?_ J L' J' ?_ ?_ ?_
    g f₀ P.p Q.p P.η Q.η ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · with_reducible exact hB
  · with_reducible exact W.slow
  · with_reducible exact W.tangent
  · with_reducible exact hj
  · with_reducible exact hJ
  · with_reducible exact W.height
  · with_reducible exact P.admitted.rows.top
  · with_reducible exact Q.admitted.rows.top
  · with_reducible exact P.admitted.rows.tangentMean hT
  · with_reducible exact Q.admitted.rows.tangentMean hT
  · with_reducible exact P.admitted.rows.scaleMean hU
  · with_reducible exact Q.admitted.rows.scaleMean hU
  · with_reducible exact hp
  · with_reducible exact hq
  · with_reducible exact hTop
  · with_reducible exact hHeight

#print axioms literal_witnessed_exact_comparison_solve

end
end CoupledNewtonData
end BasinCrisis
