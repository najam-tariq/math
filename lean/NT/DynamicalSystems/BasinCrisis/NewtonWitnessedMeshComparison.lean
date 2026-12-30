import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedLinearComparison
import NT.DynamicalSystems.BasinCrisis.NewtonRefinedLogCost

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private def increaseKernelBudget {T H α K₀ K : ℝ} {hT : 0 < T} {hH : 0 < H}
    {B : CoupledNewtonData (NewtonAnalytic T)} {Λ : NewtonAnalytic T}
    {J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H}
    (W : NewtonQuantitativeKernel (α:=α) (K:=K₀) hT B Λ J hH)
    (hK₀ : 0 < K₀) (hOld : K₀ ≤ K) :
    NewtonQuantitativeKernel (α:=α) (K:=K) hT B Λ J hH := by
  have hInv : K⁻¹ ≤ K₀⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hK₀ hOld
  exact ⟨W.kernel,hInv.trans W.slow,hInv.trans W.tangent,hInv.trans W.height⟩

private theorem topBudgetIncrease {D E R : ℝ} {B : CoupledNewtonData (NewtonAnalytic R)}
    (h : NewtonResidualsBound B D) (hDE : D ≤ E) : NewtonResidualsBound B E :=
  ⟨h.fast.trans hDE,h.slow.trans hDE,h.tangent.trans hDE⟩

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4200 in
/-- On the actual refined mesh, the saved direction and scale
differences inherit the exact top and height forcing budgets.
The normalized kernel and the bound for the restricted log operator
are the inputs from the single-stage solve. -/
theorem literal_witnessed_mesh_comparison_solve
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C γ τ K : ℝ}
    {hw : 0 < w} {i n : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hs : 0 < s) (hw₁ : w ≤ 1)
    (hT : 0 < newtonFiveWork s w i 2) (hU : 0 < newtonFiveWork s w i 4)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hC : 0 ≤ C) (hCK : 25*C ≤ K)
    (hK : 2 ≤ K) (hK₀ : 0 < K₀) (h8 : 8*K₀ ≤ K) (h4 : (4:ℝ)^(n+1)*K₀ ≤ K)
    (hf : 0 ≤ f) (hE : 0 ≤ E)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hCo : ∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K₀)
    (hB : NewtonColumnsBound (X.old.coefficients.map (newtonRestrict P.directionWidth)) K)
    (W : NewtonQuantitativeKernel (α:=α) (K:=K₀) hT
      (X.old.coefficients.map (newtonRestrict P.directionWidth))
      (newtonRestrict P.directionWidth X.old.input.fastDiagonal)
      (P.residualLog.response P.residualWidth) hU)
    (htT : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (hhU : newtonDifferenceScaleWidth s w i 1 ≤ newtonFiveWork s w i 4)
    (huU : newtonDifferenceScaleWidth s w i 2 ≤ newtonFiveWork s w i 4)
    (hht : newtonDifferenceScaleWidth s w i 1 < newtonDifferenceTopWidth s w i 3)
    (hJ : ∀ p, ‖((P.residualLog.restrict htT hhU).response hht p).val‖ ≤ K*newtonDirectionSize p) :
    newtonDirectionSize (newtonDirectionRestrict htT (P.p-Q.p)) ≤ K^130*(E+f*(D+|α-β|)) ∧
      ‖(newtonRestrict huU (P.η-Q.η)).val‖ ≤ K^132*(E+f*(D+|α-β|)) := by
  let R := newtonDifferenceTopWidth s w i 1
  let S := newtonDifferenceTopWidth s w i 2
  let t := newtonDifferenceTopWidth s w i 3
  let h := newtonDifferenceScaleWidth s w i 1
  let u := newtonDifferenceScaleWidth s w i 2
  let G := E+f*(D+|α-β|)
  let V := newton_difference_widths hs hw hw₁ i
  have hOld : K₀ ≤ K := by linarith
  have hG : 0 ≤ G := add_nonneg hE (mul_nonneg hf (add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)))
  have hG₀ : 0 ≤ K^84*G := mul_nonneg (pow_nonneg (by linarith : 0 ≤ K) 84) hG
  have ⟨hGap,_,hLoss₁,hLoss₂,hLoss₃⟩ := newton_difference_width_costs hw i n hK₀.le hCauchy hCo
  have hTop := literal_witnessed_top_forcing_from_seed_tube P Q ha V.top_source hPair hResidual
    hXseed hYseed hρ hRoom jets (show C ≤ K by linarith) hK hK₀.le hOld hf hE hCauchy (hGap.trans h4)
  have hBound : K^71*G ≤ K^84*G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ K by linarith) (by decide)) hG
  dsimp only at hTop
  have hTop' := topBudgetIncrease hTop hBound
  have hHeight := literal_mesh_height_forcing_from_seed_tube P Q ha hPair hResidual hXseed hYseed hρ hRoom
    jets hC hCK hK hK₀.le h8 hf hE hCauchy V.scale_source
  let W' := increaseKernelBudget W hK₀ hOld
  have hBudget :
      newtonDirectionSize (newtonDirectionRestrict htT (P.p-Q.p)) ≤ K^46*(K^84*G) ∧
        ‖(newtonRestrict huU (P.η-Q.η)).val‖ ≤ K^48*(K^84*G) := by
    refine @literal_witnessed_exact_comparison_solve A s w α β L e e' f f' δ ε ρ K₀
      R S t h u γ τ K (K^84*G) hw i n X X' Y Y' P Q hT hU V.top_source V.top_slow V.top_direction
      V.direction_pos V.scale_source V.scale_solution V.scale_pos hht hγ hα hn hK hG₀
      V.gap₁ V.gap₂ V.gap₃ (hLoss₁.trans h4) (hLoss₂.trans h4) (hLoss₃.trans h4) ?_ ?_ ?_ ?_ ?_
    · with_reducible exact hB
    · with_reducible exact W'
    · with_reducible exact hJ
    · with_reducible exact hTop'
    · with_reducible exact hHeight
  have h130 : K^46*(K^84*G) = K^130*G := by ring
  have h132 : K^48*(K^84*G) = K^132*G := by ring
  have hP := hBudget.1.trans_eq h130
  have hScale := hBudget.2.trans_eq h132
  with_reducible exact ⟨hP,hScale⟩

#print axioms literal_witnessed_mesh_comparison_solve

end
end CoupledNewtonData
end BasinCrisis
