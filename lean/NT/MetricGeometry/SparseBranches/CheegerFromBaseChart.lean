import NT.MetricGeometry.SparseBranches.LocalPoincare
import NT.MetricGeometry.SparseBranches.AnalyticBoundary

open Set MeasureTheory
open scoped ENNReal NNReal
namespace SparseBranching
noncomputable section

/-- Only almost-everywhere existence of the full metric differential
is an analytic premise here. The ball inequalities are proved for
the constructed measure. -/
theorem cheeger_4_65_from_base_chart (hDiff : HasBaseDifferentiabilityChart) :
    WeakPoincareForLipschitz 2 ∧
      (∀ (f : TowerLimit → ℝ) (K : ℝ≥0), LipschitzWith K f →
        ∀ᵐ p ∂limitLaw, ∃! a, HasBaseDifferential f p a) ∧
      (∀ E : Set TowerLimit, 0<limitLaw E → dimH E=1) ∧
      ¬CoveredByCountablyManyCurves :=
  cheeger_4_65_conditional limitLaw_weakPoincare_one hDiff

#print axioms cheeger_4_65_from_base_chart

end
end SparseBranching
