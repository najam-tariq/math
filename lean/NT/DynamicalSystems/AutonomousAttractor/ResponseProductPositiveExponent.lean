import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveLogLimits
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductPhysicalNorms

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "T" => productTime p d.beta i d.strict c hB hPulse hR
local notation "K" => productAttractor p d.beta i d.strict c hB hPulse hR

/-- Only positivity of the averaged scalar exponent is required from
the matrix cocycle. The forward and backward limits and line splitting
are produced by the verified subadditive and geometric arguments. -/
theorem exists_invariantProductMeasure_physical_of_positive_averaged_exponent
    (hα : Irrational p.1) (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (hMin : ForwardMinimal (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle)))
    (hPos : 0<averagedPlaneExponent p) :
    ∃ ν : Measure ProductPhaseSpace, ν univ=1 ∧ ν.support=K ∧
      (∀ t : ℝ, MeasurePreserving (T t) ν ν) ∧
      ∀ᵐ z ∂(volume : Measure (ℝ×V)),
        ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
          Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s (passageProject z)))/t)
            atTop (𝓝 (∫ w, f w ∂ν)) := by
  have h := operator_norm_exponents_ae_averaged p hα
  exact exists_invariantProductMeasure_physical_of_operator_limits p i d c hB hPulse hR
    hβ hDense hMin hPos hPos h.1 h.2

#print axioms exists_invariantProductMeasure_physical_of_positive_averaged_exponent

end
end AutonomousStrange.BaseProjective
