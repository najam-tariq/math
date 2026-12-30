import NT.DynamicalSystems.BasinCrisis.NewtonActualMixedScale
import NT.DynamicalSystems.BasinCrisis.NewtonActualMixedConjugacy
import NT.DynamicalSystems.BasinCrisis.NewtonActualMeshMovement

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
/-- The paired nonlinear recurrence for the actual saved steps.
Both residual comparisons retain the old single-step defect, while
movement only needs the mixed linear weight. -/
theorem literal_witnessed_paired_nonlinear_step
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hs : 0 < s) (hw₁ : w ≤ 1) (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β|+K^49*e ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (higher : NewtonProjectedScaleJets A a β r K)
    (hCK : 25*C ≤ K) (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1/4)
    (hE : 0 ≤ E) (hSmall : K^57*e ≤ 11/32)
    (hK₀ : 0 ≤ K₀) (h4K : 4*K₀ ≤ K)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (ht : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (hu : newtonDifferenceScaleWidth s w i 2 ≤ newtonFiveWork s w i 4)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+e*(D+|α-β|)))
    (hScale : ‖(newtonRestrict hu (P.η-Q.η)).val‖ ≤ K^132*(E+e*(D+|α-β|))) :
    NewtonLiteralPairResidual X' Y' (K^1820*(e*(E+e*(D+|α-β|)))) ∧
      literalPairMovementSize X Y X' Y' ≤ K^135*(E+e*(D+|α-β|)) ∧
      literalCenteredPairSize X' Y' ≤ D+K^135*(E+e*(D+|α-β|)) := by
  let W := newton_difference_widths hs hw hw₁ i
  have h₄ : newtonFiveWork s w i 4 < newtonFiveWork s w i 3 := newtonFiveWork_lt hw i 3
  have h₃ : newtonFiveWork s w i 3 < newtonMeasuredOuter s w i :=
    ((newtonFiveWork_lt hw i 2).trans ((newtonFiveWork_lt hw i 1).trans (newtonFiveWork_lt hw i 0))).trans
      (newtonMeasuredActive_lt s hw i)
  have hOld : K₀ ≤ K := by linarith
  have hGap : 1/((newtonMeasuredOuter s w i-newtonFiveWork s w i 4)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr h₄)) (by linarith)).trans ((hCauchy 3).trans hOld)
  have hK₁ : 1 ≤ K := by linarith
  have hKpos : 0 ≤ K := by linarith
  have hCk : C ≤ K := by linarith [jets.bound_nonneg]
  have hd : 0 ≤ D+|α-β| := add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)
  have hg : 0 ≤ e*(E+e*(D+|α-β|)) := mul_nonneg he (add_nonneg hE (mul_nonneg he hd))
  have hM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg hKpos 49) he
  have hRoom₀ : ρ+D+|α-β| ≤ r := by linarith
  have hMove := literal_witnessed_mesh_movement P Q hs hw₁ ha hPair hXseed hYseed hρ hRoom₀
    jets hCk hK hK₀ hOld hE he he hCauchy ht hu hDir hScale
  have hBound := literal_witnessed_mixed_scale P Q hs hw₁ ha hPair hXseed hYseed hρ hRoom
    jets higher hCK hK he (he₁.trans (by norm_num)) hE hSmall hK₀ h4K hCauchy ht hDir
  refine ⟨⟨?_,hBound⟩,hMove.1,hMove.2⟩
  intro z
  -- The next measured outer width is exactly the saved residual width.
  have hw : newtonMeasuredOuter s w (i+1) = newtonFiveWork s w i 4 :=
    (newtonMeasuredOuter_eq s w (i+1)).trans (newtonFiveOuter_next s w i)
  let z' : fourierStrip (newtonFiveWork s w i 4) := ⟨z,hw ▸ z.property⟩
  have hC := literal_witnessed_mixed_conjugacy P Q ht (h₄.trans W.direction_above_height).le ha
    hPair hResidual hXseed hYseed hρ hRoom jets hCK hK hK₀ hOld hE he he₁ hCauchy hGap hDir z'
  exact hC.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (show 188 ≤ 1820 by decide)) hg)

#print axioms literal_witnessed_paired_nonlinear_step

end
end CoupledNewtonData
end BasinCrisis
