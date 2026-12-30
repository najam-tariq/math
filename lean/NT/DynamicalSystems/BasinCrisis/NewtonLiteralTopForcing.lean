import NT.DynamicalSystems.BasinCrisis.NewtonRetainedInputsFromSeedTube
import NT.DynamicalSystems.BasinCrisis.NewtonTopDifferenceForcing

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3500 in
/-- The exact three-row forcing uses the saved older direction. Its
input bounds follow directly from the common seed tube and the
old paired residual estimates. -/
theorem literal_witnessed_top_forcing_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C K R : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ha : newtonFiveWork s w i 0 ≤ a) (hR : R < newtonFiveWork s w i 2)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCK : C ≤ K)
    (hK : 2 ≤ K) (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K) (hf : 0 ≤ f) (hE : 0 ≤ E)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hGap : 1/((newtonFiveWork s w i 2-R)/2) ≤ K) :
    let B := X.old.coefficients.map (newtonRestrict P.directionWidth)
    let B' := Y.old.coefficients.map (newtonRestrict Q.directionWidth)
    let Λ := newtonRestrict P.directionWidth X.old.input.fastDiagonal
    let M := newtonRestrict Q.directionWidth Y.old.input.fastDiagonal
    NewtonResidualsBound (newtonTopDifferenceData (α:=α) (β:=β) hR.le B B' Λ M Q.p)
      (K^71*(E+f*(D+|α-β|))) := by
  intro B B' Λ M
  let d := D+|α-β|
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := add_nonneg hD (abs_nonneg _)
  have hSep : |α-β| ≤ d := le_add_of_nonneg_left hD
  have hDir : newtonDirectionSize Q.p ≤ K^46*f :=
    Q.directionSize.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hOld 46) hf)
  let h₁ := newtonFiveWork_lt (s:=s) hw i 0
  let h₂ := newtonFiveWork_lt (s:=s) hw i 1
  have hin := literal_stage_retained_powers_from_seed_tube X Y h₁ h₂ (h₁.le.trans ha)
    hPair hResidual hE hf hK hCK hρ hXseed hYseed hRoom jets
    ((hCauchy 0).trans hOld) ((hCauchy 1).trans hOld)
  have hCol : NewtonColumnsBound (retainedTopDifference B B') (K^21*d) := hin.1
  have hDiag : ‖(Λ-M).val‖ ≤ K^21*d := hin.2.1
  have hRes : NewtonResidualsBound (retainedTopDifference B B') (K^16*(E+f*d)) := hin.2.2.1
  exact newton_top_difference_forcing_powers (α:=α) (β:=β) hR B B' Λ M Q.p
    hK hf hE hd hSep hGap hDiag hCol hRes hDir

#print axioms literal_witnessed_top_forcing_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
