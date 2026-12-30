import NT.DynamicalSystems.AutonomousAttractor.CertifiedAutonomousProduct
import NT.DynamicalSystems.AutonomousAttractor.ResponseExternalParameterFamily

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

local notation "IP" => (𝓘(ℝ,ExternalFlowParameters))
local notation "IX" => (𝓘(ℝ,PassageCoordinates))

/-- Conditional manuscript theorem. The exact remaining external
hypothesis is the positive-measure slice result for the projective
return. On one positive-volume region of one jointly smooth complete
four-parameter family, all the stated attractor, exponent, physical
probability and spectral conclusions hold together. -/
theorem certified_autonomous_family_of_twist_slices (initial : ℕ)
    (hTwist : ∀ σ : ℝ, 0<σ → ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A) :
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
            VerifiedAutonomousOutcome (realParameter p.1) i d p.2 hB hPulse (hRoof p.2 hp.2) := by
  letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
  obtain ⟨i,d,hd,hβ,σ,A,B,ε,hσ,hA,hB,hε,hPulse,hRoof,R,hSub,_,hMeas,hPos,hData⟩ :=
    positive_four_parameter_cylinder_of_twist_input initial hTwist
  refine ⟨i,d,hd,hβ,B,ε,hB,hPulse,hRoof,hε,externalParameterDomain_open ε,
    externalProductField_smoothOn d.beta i d.strict hB hPulse hRoof,?_,
    R,hMeas,hPos,?_,?_⟩
  · intro p hp z
    exact externalProductField_complete_at d.beta i d.strict hB hPulse p (hRoof _ hp.2) z
  · rintro ⟨z,c⟩ ⟨hz,hc⟩
    have hBox : z∈realParameterBox σ A := (hSub hz).1
    exact ⟨(zero_lt_one.trans hA).trans hBox.2.1.1,hc⟩
  · intro w hw
    let p := realParameter w.1
    have hBox : w.1∈realParameterBox σ A := (hSub hw.1).1
    refine ⟨fun z => externalProductField_eq_realParameter d.beta i d.q z w.1 w.2
      (hA.le.trans hBox.2.1.1.le),?_⟩
    obtain ⟨hp,_,hRough,hMin,hDense⟩ := hData w.1 hw.1 w.2 hw.2
    have hα : Irrational p.1 := BaseDiophantine.irrational_of_mem_good hσ hp.1.2
    change VerifiedAutonomousOutcome p i d w.2 hB hPulse (hRoof w.2 hw.2)
    exact verifiedAutonomousOutcome p i d w.2 hB hPulse (hRoof w.2 hw.2)
      hα hβ hDense hMin hRough hw.2.1.ne' hp.2.2

#print axioms certified_autonomous_family_of_twist_slices

end
end AutonomousStrange.BaseProjective
