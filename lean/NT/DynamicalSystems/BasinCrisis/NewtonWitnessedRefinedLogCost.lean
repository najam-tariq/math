import NT.DynamicalSystems.BasinCrisis.NewtonLogBudgetFromTube
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedDifferenceSolve
import NT.DynamicalSystems.BasinCrisis.NewtonRefinedLogCost

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3000 in
/-- The exact restricted log operator of a saved step inherits the
seed-tube bound on the refined pair of strips. -/
theorem literal_witnessed_refined_log_cost
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K₀ a r C σ σ₂ D d K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀)
    (B : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hs : 0 < s) (hw₁ : w ≤ 1) (ha : newtonFiveWork s w i 0 ≤ a)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D) (hState : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ d)
    (hρ : ρ ≤ 1/16) (hK₀ : 0 ≤ K₀) (hC : 25*C ≤ K₀) (hK : 16*K₀ ≤ K)
    (hCauchy : 1/((newtonFiveWork s w i 3-newtonFiveWork s w i 4)/2) ≤ K₀)
    (htT : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (hhU : newtonDifferenceScaleWidth s w i 1 ≤ newtonFiveWork s w i 4)
    (hht : newtonDifferenceScaleWidth s w i 1 < newtonDifferenceTopWidth s w i 3)
    (p : NewtonDirections (NewtonAnalytic (newtonDifferenceTopWidth s w i 3))) :
    ‖((P.residualLog.restrict htT hhU).response hht p).val‖ ≤ K*newtonDirectionSize p := by
  have tube : NewtonLiteralTubeData X.path.ambient a α X.old.L δ ε r C σ σ₂ ρ D :=
    X.degree.symm ▸ (X.map_eq.symm ▸ B)
  let ht := htT.trans P.directionWidth
  let hh := hhU.trans (P.residualWidth.le.trans P.directionWidth)
  let IA := X.old.logInputs ht hh
  have hI : P.residualLog.restrict htT hhU = IA :=
    X.old.logInputs_restrict P.directionWidth (P.residualWidth.le.trans P.directionWidth) htT hhU
  have hB := X.old.literal_log_cost_from_tube tube ha hd₀ hdD hState ht hh hht p
  have hK' := (newton_refined_log_response_cost (i:=i) hs hw hw₁ hρ hK₀ hC hCauchy).trans hK
  have hp : 0 ≤ newtonDirectionSize p := newtonDirectionSize_nonneg p
  have hMul := mul_le_mul_of_nonneg_right hK' hp
  have hBound₀ := le_trans hB hMul
  have hBound : ‖(IA.response hht p).val‖ ≤ K*newtonDirectionSize p := by
    dsimp only [IA]
    with_reducible exact hBound₀
  have hEq := congrArg
    (fun (I : NewtonAmbientLogInputs (newtonDifferenceTopWidth s w i 3)
      (newtonDifferenceScaleWidth s w i 1) α) => ‖(I.response hht p).val‖) hI
  have hFinal := le_trans hEq.le hBound
  with_reducible exact hFinal

#print axioms literal_witnessed_refined_log_cost

end
end CoupledNewtonData
end BasinCrisis
