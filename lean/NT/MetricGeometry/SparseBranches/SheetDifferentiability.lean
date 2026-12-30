import NT.MetricGeometry.SparseBranches.BaseChartUnique
import NT.MetricGeometry.SparseBranches.UpperGradient
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter MeasureTheory
open scoped Topology NNReal
namespace SparseBranching
noncomputable section

theorem horizontalCurve_lipschitz (b : BitStream) :
    LipschitzWith 1 (horizontalCurve b) := by
  unfold horizontalCurve
  simpa only [mul_one] using (horizontalSheet_isometry b).lipschitz.comp
    (LipschitzWith.projIcc (by norm_num : (0:ℝ)≤1))

/-- Ordinary Rademacher differentiation on each full horizontal
sheet, with no assertion that the horizontal derivative already
differentiates across nearby sheets. -/
theorem horizontalCurve_ae_derivative {f : TowerLimit→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (b : BitStream) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∃ a, HasDerivAt (f ∘ horizontalCurve b) a x := by
  have hLip := hf.comp (horizontalCurve_lipschitz b)
  filter_upwards [hLip.ae_differentiableAt (μ:=volume)] with x hx
  exact ⟨deriv (f ∘ horizontalCurve b) x,hx.hasDerivAt⟩

#print axioms horizontalCurve_ae_derivative

end
end SparseBranching
