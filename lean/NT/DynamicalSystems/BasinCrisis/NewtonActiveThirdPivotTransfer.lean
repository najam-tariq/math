import NT.DynamicalSystems.BasinCrisis.NewtonPivotOverlap
import NT.DynamicalSystems.BasinCrisis.NewtonFreeDirectionOverlap

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The fixed third-pivot lower bound is inherited by any active
normalized free solve of the same retained rows. The common ambient
input record is restricted independently for the two response solves. -/
theorem active_log_pivot_of_normalized_solves
    {R H α ε T₁ H₁ T₂ H₂ V₁ V₂ U Q γ τ : ℝ}
    (J : NewtonAmbientLogInputs R H α)
    {B : CoupledNewtonData (NewtonAnalytic R)} {S : NewtonSlowReduction (NewtonAnalytic R)}
    {hV₁ : V₁ ≤ R} {hT₁ : T₁ ≤ V₁} {hT₁₀ : 0 < T₁}
    {hV₂ : V₂ ≤ R} {hT₂ : T₂ ≤ V₂} {hT₂₀ : 0 < T₂}
    (F : NewtonFreeOverlapSolution (α:=α) B S hV₁ hT₁ hT₁₀)
    (G : NewtonFreeOverlapSolution (α:=α) B S hV₂ hT₂ hT₂₀)
    (hH₁ : H₁ ≤ H) (hH₁T₁ : H₁ < T₁) (hH₂ : H₂ ≤ H) (hH₂T₂ : H₂ < T₂)
    (hU₁ : U ≤ T₁) (hU₂ : U ≤ T₂) (hQ₁ : Q ≤ H₁) (hQ₂ : Q ≤ H₂) (hQ₀ : 0 < Q) (hQU : Q < U)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (hPivot : ε ≤ ‖newtonMean (hQ₀.trans_le hQ₁) ((J.restrict (hT₁.trans hV₁) hH₁).response hH₁T₁ F.direction)‖) :
    ε ≤ ‖newtonMean (hQ₀.trans_le hQ₂) ((J.restrict (hT₂.trans hV₂) hH₂).response hH₂T₂ G.direction)‖ := by
  have he := F.direction_on_overlap G (hQ₀.trans hQU) hU₁ hU₂ hγ hα
  have hm := ambient_log_mean_on_overlap J (hT₁.trans hV₁) (hT₂.trans hV₂) hH₁ hH₂ hH₁T₁ hH₂T₂
    hU₁ hU₂ hQ₁ hQ₂ hQ₀ hQU F.direction G.direction he
  exact hPivot.trans_eq (congrArg (fun z : ℂ => ‖z‖) hm)

#print axioms active_log_pivot_of_normalized_solves

end
end CoupledNewtonData
end BasinCrisis
