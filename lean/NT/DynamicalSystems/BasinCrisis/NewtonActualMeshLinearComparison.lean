import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedMeshComparison
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedMeshKernel
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedRefinedLogCost

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric NewtonOldState

noncomputable section

private theorem weaken_mesh_columns {T K₀ K : ℝ} {B : CoupledNewtonData (NewtonAnalytic T)}
    (hB : NewtonColumnsBound B K₀) (hK : K₀ ≤ K) : NewtonColumnsBound B K :=
  ⟨hB.U.trans hK,hB.T.trans hK,hB.D.trans hK,hB.fm.trans hK,hB.fv.trans hK,
    hB.sm.trans hK,hB.sv.trans hK,hB.tm.trans hK,hB.tv.trans hK⟩

set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4300 in
/-- Comparison of the actual recorded corrections on the common
refined mesh. The seed-tube tests supply both the exact normalized
kernel and the bound for the restricted log response. -/
theorem literal_actual_mesh_linear_comparison
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C γ τ K σ σ₂ D₀ d : ℝ}
    {hw : 0 < w} {i n : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D₀)
    (hs : 0 < s) (ha : s+w ≤ 1) (ha₀ : newtonFiveWork s w i 0 ≤ a)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hKbase : 2+ε ≤ K₀) (he : 0 ≤ e) (hKs : K₀⁻¹ ≤ ε/2)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D₀)
    (hState : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ d)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hC : 0 ≤ C) (hCK : 25*C ≤ K₀)
    (h16 : 16*K₀ ≤ K) (h4 : (4:ℝ)^(n+1)*K₀ ≤ K) (hf : 0 ≤ f) (hE : 0 ≤ E)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hCo : ∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K₀)
    (tests : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n)
    (hSmall : ambientPurePivotError (s/2) (s/4) ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost (s/2) (s/4) ρ C*
        literalFreeDirectionBudget (newtonFiveWork s w i 0) (3*s/4) (s/2) ε ρ γ n ≤ ε)
    (htT : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (huU : newtonDifferenceScaleWidth s w i 2 ≤ newtonFiveWork s w i 4) :
    newtonDirectionSize (newtonDirectionRestrict htT (P.p-Q.p)) ≤ K^130*(E+f*(D+|α-β|)) ∧
      ‖(newtonRestrict huU (P.η-Q.η)).val‖ ≤ K^132*(E+f*(D+|α-β|)) := by
  have hw₁ : w ≤ 1 := by linarith
  have hK₀ : 0 < K₀ := by linarith
  have hK : 2 ≤ K := by linarith
  have h8 : 8*K₀ ≤ K := by linarith
  have hOld : K₀ ≤ K := by linarith
  let W := newton_difference_widths hs hw hw₁ i
  have hT : 0 < newtonFiveWork s w i 2 :=
    W.direction_pos.trans (((W.top_direction.trans W.top_slow).trans W.top_source))
  have hU : 0 < newtonFiveWork s w i 4 := W.scale_pos.trans (W.scale_solution.trans W.scale_source)
  have hht : newtonDifferenceScaleWidth s w i 1 < newtonDifferenceTopWidth s w i 3 :=
    (W.scale_source.trans (newtonFiveWork_lt hw i 3)).trans W.direction_above_height
  have hX := hState.trans (hdD.trans tube.frameRoom)
  have hKern := literal_witnessed_mesh_kernel P tube hs ha ha₀ hd₀ hdD hState hγ hα hn hε hKbase he hKs
    hCo tests hSmall hT hU
  dsimp only at hKern
  obtain ⟨hCols,⟨Kern⟩⟩ := hKern
  have hCols' := weaken_mesh_columns hCols hOld
  have hJ (p : NewtonDirections (NewtonAnalytic (newtonDifferenceTopWidth s w i 3))) :=
    literal_witnessed_refined_log_cost P tube hs hw₁ ha₀ hd₀ hdD hState tube.radius_small hK₀.le hCK h16
      (hCauchy 3) htT W.scale_source.le hht p
  refine @literal_witnessed_mesh_comparison_solve A s w α β L e e' f f' δ ε ρ K₀ D E r a C γ τ K
    hw i n X X' Y Y' P Q hs hw₁ hT hU hγ hα hn ha₀ hPair hResidual
    hX hYseed tube.radius_small hRoom jets hC (hCK.trans hOld) hK hK₀ h8 h4 hf hE hCauchy hCo
    ?_ ?_ htT W.scale_source.le huU hht ?_
  · with_reducible exact hCols'
  · with_reducible exact Kern
  · with_reducible exact hJ

#print axioms literal_actual_mesh_linear_comparison

end
end CoupledNewtonData
end BasinCrisis
