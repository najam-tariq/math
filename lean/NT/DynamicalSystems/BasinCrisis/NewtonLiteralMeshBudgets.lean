import NT.DynamicalSystems.BasinCrisis.NewtonPaddedMeshSchedule
import NT.DynamicalSystems.BasinCrisis.NewtonUniformPivotRoom

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter NewtonOldState
open scoped Topology
noncomputable section

/-- All mesh-dependent scalar choices, separate from the analytic
step and independent of the selected intermediate solutions. -/
structure NewtonLiteralMeshBudgets (s w ε ρ C σ₂ D γ : ℝ) (n : ℕ)
    (K E movement : ℕ → ℝ) : Prop where
  error_nonneg : ∀ i, 0 ≤ E i
  error_limit : Tendsto E atTop (𝓝 0)
  move_nonneg : ∀ i, 0 ≤ movement i
  move_sum : Summable movement
  move_room : (∑' i, movement i) ≤ D
  move_cost : ∀ i, (K i)^50*E i ≤ movement i
  error_cost : ∀ i, 2*((K i)^114*(E i)^2) ≤ E (i+1)
  coeff : ∀ i, 2+ε ≤ K i
  jet : ∀ i, 25*C ≤ K i
  pivot : ∀ i, (K i)⁻¹ ≤ ε/2
  losses : ∀ i k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K i
  cauchy : ∀ i, 1/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2) ≤ K i
  outerCauchy : ∀ i, 1/((newtonFiveOuter s w i-newtonFiveWork s w i 4)/2) ≤ K i
  active : ∀ i, literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K i
  firstTwo : ∀ i, NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n
  third : ∀ i d, 0 ≤ d → d ≤ D →
    ambientPurePivotError (s/2) (s/4) ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost (s/2) (s/4) ρ C*
        literalFreeDirectionBudget (newtonFiveWork s w i 0) (3*s/4) (s/2) ε ρ γ n ≤ ε

end
end CoupledNewtonData
end BasinCrisis
