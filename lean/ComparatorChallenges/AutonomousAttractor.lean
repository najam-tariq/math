/- Frozen reference for family 044. Keep separate from the candidate import graph. -/
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveConcreteTwistInput
import NT.DynamicalSystems.AutonomousAttractor.CertifiedAutonomousFamily
import NT.DynamicalSystems.AutonomousAttractor.CertifiedAutonomousProduct
import NT.DynamicalSystems.AutonomousAttractor.ResponseExternalParameterFamily

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

local notation "IP" => (𝓘(ℝ,ExternalFlowParameters))
local notation "IX" => (𝓘(ℝ,PassageCoordinates))

/-- The concrete four-parameter autonomous family, with the
twist slice proof supplied by the checked sine construction. -/
theorem certified_autonomous_family (initial : ℕ) :
    letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∃ (B ε : ℝ) (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
        (hRoof : ∀ c∈Ioo (0:ℝ) ε, ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹),
        0<ε ∧ IsOpen (externalParameterDomain ε) ∧
        ContMDiffOn ((IP).prod IX) IX chartSmoothOrder (externalProductField d.beta i d.q)
          (externalParameterDomain ε ×ˢ univ) ∧
        (∀ p∈externalParameterDomain ε, ∀ z : ProductPhaseSpace, ∃ γ : ℝ→PassageCoordinates,
          passageProject (γ 0)=z ∧ ∀ t,
            HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
              (externalProductField d.beta i d.q (p,passageProject (γ t))) t) ∧
        ∃ R : Set RealParameter, MeasurableSet (R ×ˢ Ioo (0:ℝ) ε) ∧
          0<(volume : Measure ExternalFlowParameters) (R ×ˢ Ioo (0:ℝ) ε) ∧
          R ×ˢ Ioo (0:ℝ) ε ⊆ externalParameterDomain ε ∧
          ∀ p : ExternalFlowParameters, ∀ hp : p∈R ×ˢ Ioo (0:ℝ) ε,
            (∀ z, externalProductField d.beta i d.q (p,z)=
              productVectorCoefficients (realParameter p.1) d.beta i d.q p.2 z) ∧
            VerifiedAutonomousOutcome (realParameter p.1) i d p.2 hB hPulse (hRoof p.2 hp.2) :=
  certified_autonomous_family_of_twist_slices initial concrete_twist_slice_input

#print axioms certified_autonomous_family

end
end AutonomousStrange.BaseProjective
