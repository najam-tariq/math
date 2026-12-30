import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitFromNorms
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductPhysicalSplit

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

/-- Positive forward and backward scalar operator-norm limits suffice for
the physical averaging law. The contracting directions, their almost
everywhere separation, and measurable covariant line fields are derived. -/
theorem exists_invariantProductMeasure_physical_of_operator_limits
    (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (hMin : ForwardMinimal (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle)))
    {Lf Lb : ℝ} (hLf : 0<Lf) (hLb : 0<Lb)
    (hF : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 Lf))
    (hB' : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeBackOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 Lb)) :
    ∃ ν : Measure ProductPhaseSpace, ν univ=1 ∧ ν.support=K ∧
      (∀ t : ℝ, MeasurePreserving (T t) ν ν) ∧
      ∀ᵐ z ∂(volume : Measure (ℝ×V)),
        ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
          Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s (passageProject z)))/t)
            atTop (𝓝 (∫ w, f w ∂ν)) := by
  apply exists_invariantProductMeasure_physical_of_two_sided_decay p i d c hB hPulse hR hβ hDense hMin
  filter_upwards [two_sided_vector_decay_ae_of_operator_limits p hLf hLb hF hB'] with θ hθ
  obtain ⟨u,s,hW,hu,hs,_,hb⟩ := hθ
  exact ⟨u,s,Lf,-Lf,hW,hLf,neg_lt_zero.mpr hLf,hu,hs,hb⟩

#print axioms exists_invariantProductMeasure_physical_of_operator_limits

end
end AutonomousStrange.BaseProjective
