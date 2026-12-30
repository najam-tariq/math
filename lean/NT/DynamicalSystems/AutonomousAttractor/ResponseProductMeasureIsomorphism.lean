import NT.DynamicalSystems.AutonomousAttractor.ResponseProductInvariantMeasure
import Mathlib.Topology.Separation.CountableSeparatingOn

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle)
  (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p d.beta i d.strict c hB hR
local notation "D" => sourceResponseClock p d c hB hR
local notation "J" => invariantFlowLift p i d line c hB hPulse hR
local notation "L" => invariantSectionLift p i line
local notation "S" => roofStrip (RoofClock.roof D)
local notation "μ" => sourceResponseMeasure p d c hB hR
local notation "ν" => invariantProductMeasure p i d line c hB hPulse hR

private theorem product_countablySeparated : MeasurableSpace.CountablySeparated ProductPhaseSpace := by
  have h : HasCountableSeparatingOn ProductPhaseSpace IsOpen univ := inferInstance
  exact ⟨h.mono (fun _ => IsOpen.measurableSet) Subset.rfl⟩

theorem invariantFlowLift_injOn_strip : InjOn J S := by
  intro u hu v hv huv
  let E := responseProductHomeomorph p d.beta i d.strict c hB hPulse hR
  have hNorm : (C).normalize (Prod.map L id u)=(C).normalize (Prod.map L id v) :=
    E.injective huv
  have hu' : InRoof (C).roof (Prod.map L id u) := hu
  have hv' : InRoof (C).roof (Prod.map L id v) := hv
  have he := congrArg RoofClock.RoofSpace.val hNorm
  change (C).move 0 (Prod.map L id u)=(C).move 0 (Prod.map L id v) at he
  rw [(C).move_zero _ hu',(C).move_zero _ hv'] at he
  exact Prod.ext
    (Prod.ext (congrArg (fun q : SectionState×ℝ => q.1.1.2) he)
      (congrArg (fun q : SectionState×ℝ => q.1.1.1) he))
    (congrArg (Prod.snd : SectionState×ℝ→ℝ) he)

theorem invariantFlowLift_measurableEmbedding (hmeas : Measurable line) :
    MeasurableEmbedding ((S).restrict J) := by
  have hS : MeasurableSet S := measurableSet_roofStrip (D).roof_measurable
  letI := hS.standardBorel
  letI := product_countablySeparated
  exact ((measurable_invariantFlowLift p i d line c hB hPulse hR hmeas).comp
    measurable_subtype_coe).measurableEmbedding
      (injOn_iff_injective.1 (invariantFlowLift_injOn_strip p i d line c hB hPulse hR))

/-- The strip and its graph image have a measurable inverse, obtained
from the actual flow lift. The image is conull for the pushed measure. -/
def invariantFlowLift_equivRange (hmeas : Measurable line) :
    S ≃ᵐ range ((S).restrict J) :=
  (invariantFlowLift_measurableEmbedding p i d line c hB hPulse hR hmeas).equivRange

theorem invariantFlowLift_full_measure_image (hmeas : Measurable line) : (J '' S)∈ae ν := by
  have hS : MeasurableSet S := measurableSet_roofStrip (D).roof_measurable
  have hJ := measurable_invariantFlowLift p i d line c hB hPulse hR hmeas
  letI := product_countablySeparated
  have hImage : MeasurableSet (J '' S) :=
    hS.image_of_measurable_injOn hJ (invariantFlowLift_injOn_strip p i d line c hB hPulse hR)
  apply (mem_ae_map_iff hJ.aemeasurable hImage).2
  filter_upwards [ae_restrict_mem hS] with z hz
  exact ⟨z,hz,rfl⟩

#print axioms invariantFlowLift_measurableEmbedding
#print axioms invariantFlowLift_equivRange
#print axioms invariantFlowLift_full_measure_image

end
end AutonomousStrange.BaseProjective
