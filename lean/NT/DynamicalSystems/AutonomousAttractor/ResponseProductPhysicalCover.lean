import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionTypical

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle)
  (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p d.beta i d.strict c hB hR
local notation "G" => productToRoof p d.beta i d.strict c hB hPulse hR
local notation "T" => productTime p d.beta i d.strict c hB hPulse hR
local notation "ν" => invariantProductMeasure p i d line c hB hPulse hR

theorem productToRoof_fundamental_base (z : ℝ×V) :
    (G (passageProject z)).val.1=
      reduceSection (isoLiftBackward p d.beta i (Int.fract z.1) z.2) := by
  obtain ⟨L,hDiff,hNorm,hAge,hLocal⟩ :=
    productInput_local_lift p d.beta i d.strict c hB hPulse hR z
  let w := normalizedProductInput p d.beta i d.q c z
  have h := hLocal.self_of_nhds
  rw [hNorm] at h hAge
  have hIn : InRoof (C).roof (reduceClock w) := by
    change 0≤w.2 ∧ w.2<circleRoof d.q c (w.1.1.2:UnitAddCircle)
    rw [circleRoof_coe]
    exact hAge
  have he := congrArg RoofClock.RoofSpace.val h
  change (G (passageProject z)).val=(C).move 0 (reduceClock w) at he
  rw [(C).move_zero _ hIn] at he
  exact congrArg Prod.fst he

/-- Assuming the measurable unstable/stable splitting of the original
plane cocycle and the pointwise ergodic input for the two-circle rotation,
the original flow has the stated physical probability at Lebesgue almost
every point of its real covering space. The good set works for all tests. -/
theorem invariantProductMeasure_physical_ae_cover_of_split
    (hmeas : Measurable line)
    (hβ : Irrational d.beta) (stable : UnitAddCircle→UnitAddCircle)
    (hStable : Measurable stable)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
        wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
        0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls)
    (hEmp : ∀ᵐ a ∂ClockDenominators.sectionHaar, RotationGraphEmpirical p i d line a) :
    ∀ᵐ z ∂(volume : Measure (ℝ×V)),
      ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
        Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s (passageProject z)))/t)
          atTop (𝓝 (∫ w, f w ∂ν)) := by
  filter_upwards [ae_desuspend_section p d.beta i
    (sectionEmpiricalLimit_ae_of_split p i d line c hB hR stable hStable hCov hSplit hEmp)]
    with z hz
  apply invariantProductMeasure_physical_of_section p i d line c hB hPulse hR hmeas hβ (passageProject z)
  rw [productToRoof_fundamental_base p i d c hB hPulse hR]
  exact hz

#print axioms productToRoof_fundamental_base
#print axioms invariantProductMeasure_physical_ae_cover_of_split

end
end AutonomousStrange.BaseProjective
