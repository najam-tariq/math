import NT.DynamicalSystems.BasinCrisis.NewtonLiteralKernelFromTube
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedDifferenceSolve

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
open NewtonOldState

noncomputable section

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4100 in
/-- The quantitative kernel belongs to the exact operators of the
saved step. Its log mean can be proved directly on the residual
strip, since the third pivot only depends on the mean. -/
theorem literal_witnessed_mesh_kernel
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K a r C σ σ₂ D d γ τ : ℝ}
    {hw : 0 < w} {i n : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K)
    (B : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hs : 0 < s) (ha : s+w ≤ 1) (ha₀ : newtonFiveWork s w i 0 ≤ a)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D) (hState : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ d)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hK : 2+ε ≤ K) (he : 0 ≤ e) (hKs : K⁻¹ ≤ ε/2)
    (hCo : ∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K)
    (tests : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n)
    (hSmall : ambientPurePivotError (s/2) (s/4) ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost (s/2) (s/4) ρ C*
        literalFreeDirectionBudget (newtonFiveWork s w i 0) (3*s/4) (s/2) ε ρ γ n ≤ ε)
    (hT : 0 < newtonFiveWork s w i 2) (hU : 0 < newtonFiveWork s w i 4) :
    let B := X.old.coefficients.map (newtonRestrict P.directionWidth)
    let Λ := newtonRestrict P.directionWidth X.old.input.fastDiagonal
    let J := P.residualLog.response P.residualWidth
    NewtonColumnsBound B K ∧ Nonempty (NewtonQuantitativeKernel (α:=α) (K:=K) hT B Λ J hU) := by
  have hw₁ : w ≤ 1 := by linarith
  let Top := (newtonFive_widths hs hw hw₁ i).1
  obtain ⟨Fixed,hFT,_⟩ := newtonFive_fixed_pivot_widths hs hw ha i
  have hAbove (k : ℕ) (hk : k ≤ 5) : s < newtonFiveWork s w i k :=
    newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) hk
  have hPos : 0 < newtonFiveWork s w i 5 := hs.trans (hAbove 5 (by decide))
  have hJU : s/4 ≤ newtonFiveWork s w i 4 := by
    linarith [hAbove 4 (by decide)]
  let Log : NewtonLogSolveWidths (newtonFiveWork s w i 2) (newtonFiveWork s w i 4)
      (newtonFiveWork s w i 5) :=
    ⟨hPos,newtonFiveWork_lt hw i 4,P.residualWidth,newtonFive_gap_le_one hw₁ i 4⟩
  have tube : NewtonLiteralTubeData X.path.ambient a α X.old.L δ ε r C σ σ₂ ρ D :=
    X.degree.symm ▸ (X.map_eq.symm ▸ B)
  have hResult := X.old.literal_kernel_from_tube tube ha₀ hd₀ hdD hState Fixed Top Log hFT hJU hγ hα hn
    hε hK he hKs (hCo 0) (hCo 1) X.conjugacy tests hSmall
  dsimp only at hResult ⊢
  dsimp only [NewtonLiteralStepWitness.residualLog]
  with_reducible exact hResult

#print axioms literal_witnessed_mesh_kernel

end
end CoupledNewtonData
end BasinCrisis
