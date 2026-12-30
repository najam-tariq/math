import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitSelection
import NT.DynamicalSystems.AutonomousAttractor.ResponseRotationPointwise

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

/-- Build the physical invariant probability from two-sided vector
growth data alone, with measurable line fields and covariance produced
inside the proof. This theorem does not assert existence of the vector
growth data on the manuscript's positive-measure parameter set. -/
theorem exists_invariantProductMeasure_physical_of_two_sided_decay
    (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (hMin : ForwardMinimal (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle)))
    (hRates : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ (u s : ℂ) (Lu Ls : ℝ),
      wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0)) :
    ∃ ν : Measure ProductPhaseSpace, ν univ=1 ∧ ν.support=K ∧
      (∀ t : ℝ, MeasurePreserving (T t) ν ν) ∧
      ∀ᵐ z ∂(volume : Measure (ℝ×V)),
        ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
          Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s (passageProject z)))/t)
            atTop (𝓝 (∫ w, f w ∂ν)) := by
  obtain ⟨line,stable,hlm,hsm,hCov,hSplit⟩ := measurable_covariant_lines_of_two_sided_decay p hRates
  have hLine := hCov.mono fun _ h => h.1
  refine ⟨invariantProductMeasure p i d line c hB hPulse hR,?_,?_,?_,?_⟩
  · exact invariantProductMeasure_univ p i d line c hB hPulse hR hlm
  · exact invariantProductMeasure_support p i d line c hB hPulse hR hlm hLine hMin
  · exact invariantProductMeasure_preserved p i d line c hB hPulse hR hlm hLine
  · exact invariantProductMeasure_physical_ae_cover_of_dense_split p i d line c hB hPulse hR
      hlm hβ hDense stable hsm hLine hSplit

#print axioms exists_invariantProductMeasure_physical_of_two_sided_decay

end
end AutonomousStrange.BaseProjective
