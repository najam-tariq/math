import NT.DynamicalSystems.InformationDimension.CylinderInformation
import NT.DynamicalSystems.InformationDimension.ObservedWindow

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace FOY
noncomputable section

namespace Strips

variable (B : Strips)

theorem chart_typeEvent_mass (k m : ℕ) :
    B.chartLaw.real (Params.typeEvent k m ×ˢ (Set.univ : Set ℝ)) =
      binomialMass B.param.p k m := by
  rw [chartLaw, measureReal_def, prod_prod, measure_univ, mul_one]
  exact B.param.typeEvent_mass k m

/-- The exact Bernoulli mass and stopped values for the rounded type in
the final comparison. These are statements about the chart measure itself. -/
theorem chart_rounded_type (hd : 0 ≤ B.param.d) :
    ∀ᶠ r in atTop, let P := B.param
      let k := kCount P r
      let m := mCount P r
      let T := Params.typeEvent k m
      B.chartLaw.real (T ×ˢ (Set.univ : Set ℝ)) = binomialMass P.p k m ∧
      ∀ x ∈ T, P.stopTime (r^4) x = k ∧
        Params.walk P.info x (P.stopTime (r^4) x) = (k:ℝ) * P.b (roundedQ P r) := by
  let P := B.param
  filter_upwards [rounded_cost_bounds P] with r hr
  let k := kCount P r
  let m := mCount P r
  have hk : 0<k := hr.1.trans hr.2.1
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : (k:ℝ)*P.a (roundedQ P r) = (k:ℝ)*P.a₀+P.d*m := by
    change (k:ℝ)*(P.a₀+P.d*((m:ℝ)/k)) = _
    field_simp
  have he₀ := hr.2.2.1
  have he₁ := hr.2.2.2
  rw [he] at he₀ he₁
  exact ⟨B.chart_typeEvent_mass k m, fun _ hx =>
    P.typeEvent_firstHit hk (sub_nonneg.mp hd) he₀ he₁ hx⟩

#print axioms Strips.chart_rounded_type

end Strips
end
end FOY
