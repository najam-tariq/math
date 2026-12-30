import NT.DynamicalSystems.BasinCrisis.PhysicalNeutralRepresentative
import NT.DynamicalSystems.BasinCrisis.NewtonNormalizedPhysicalComparison

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Function Set
open scoped Topology
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Use the actual transported neutral vector on the cutoff sheet.
The cutoff agrees with the original lift as a germ along the orbit.
The caller's analytic log scale must be the height of the corrected
phase-zero representative. -/
theorem NewtonLimitState.AnalyticRead.normalized_local_slab_unit_height_of_neutral
    {s α D w τ δ ε η M : ℝ} {k : ℕ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)) (hs : 0 < s)
    (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hD₁ : D < 1) (hD : D < b.rIn)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L)) (hτ : 0 ≤ τ)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ A.tube)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p)))
    {U V : ℝ→PhysicalSheetInput}
    (hDeriv : ∀ θ, HasDerivAt Y.physicalCircleInput (U θ) θ)
    (hU : ∀ θ, (U θ).1.1.1 ≠ 0)
    (hCarry : ∀ θ, ∃ b : ℝ, fderiv ℝ (physicalSheetMap L) (Y.physicalCircleInput θ) (V θ)=
      V (θ+α)+b • U (θ+α))
    (hPassive : ∀ θ, (V θ).1.2=(0,0) ∧ (U θ).1.2=(0,0))
    (hBound : ∀ θ, ‖V θ‖≤M)
    (hScale : ∀ θ, Real.exp (Y.criticalLogScale θ)=(physicalPhaseZero (V θ) (U θ)).1.1.2) :
    ∀ θ : ℝ, HasDerivAt (fun y : ℝ =>
      (Y.normalizedPhysicalChart hs hD₁ hRoom L S.graph
        (((θ,y),(x.2.2.2.1.re,x.2.2.2.2.re)),0)).1.1.2) 1 0 := by
  let K := Y.physicalCircleInput
  let F := physicalSlabLocalLift k δ ε η b L
  let Z := sheetZeroCoords S.graph
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let φ := Y.phaseHomeomorph hs hD₁ hRoom
  let σ := fun θ => Real.exp (Y.criticalLogScale θ)
  have hGraph (θ : ℝ) : (K θ).2=S.graph (K θ).1 :=
    (Y.on_local_physical_sheet b hs hReal hRoom hD S hTube hConj hSame θ).1
  have hGerm (θ : ℝ) : physicalSheetMap F =ᶠ[𝓝 (K θ)] physicalSheetMap L :=
    (Y.on_local_physical_sheet b hs hReal hRoom hD S hTube hConj hSame θ).2
  have hStep (θ : ℝ) : physicalSheetMap F (K θ)=K (θ+α) :=
    (hGerm θ).eq_of_nhds.trans (Y.physicalCircle_step_full hs hReal hTube hConj hSame θ)
  have hCar (θ : ℝ) : ∃ c : ℝ, fderiv ℝ (physicalSheetMap F) (K θ) (V θ)=
      V (θ+α)+c • U (θ+α) := by
    rw [(hGerm θ).fderiv_eq]
    exact hCarry θ
  have hScl : (fun θ => (physicalPhaseZero (V θ) (U θ)).1.1.2)=σ := funext fun θ => (hScale θ).symm
  have hσ : Differentiable ℝ σ := by
    have hh := (newtonRealAxis_cauchy_jets 1 hs Y.logScale).1
    exact (hh.differentiable (by norm_num)).exp
  have hH := PhysicalSmoothZeroSheet.unit_height_of_neutral_direction S hF hτ hGraph hStep
    (phase:=φ) (fun _ => rfl) hDeriv hU hCar hPassive hBound
    (fun θ => by rw [← hScale]; exact Real.exp_pos _)
    (by rw [hScl]; exact hσ)
  intro θ
  apply Y.normalizedPhysicalChart_unit_height_of_ray hs hD₁ hRoom L S.graph hGraph
  have hIn := Y.physicalCircle_in_local_slab hs hReal hRoom hD θ
  have hLoc := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous hIn
  let J := fun y : ℝ => Z (K θ)+y • (((0,σ θ),(0,0)),0)
  have hj0 : J 0=Z (K θ) := by simp [J]
  have hj : Tendsto J (𝓝 0) (𝓝 (Z (K θ))) := by
    rw [←hj0]
    exact (show Continuous J by unfold J; fun_prop).continuousAt
  have hRay := hH θ
  dsimp only at hRay
  rw [hScl,congrFun hScl θ] at hRay
  apply hRay.congr_of_eventuallyEq
  filter_upwards [hLoc.comp_tendsto hj] with y hy
  change sheetCoordinateMap (physicalSheetMap F) S.graph (J y)=T (J y) at hy
  exact congrArg (physicalNormalizedHeight φ (fun t => (K t).1.1.2) σ) hy.symm

#print axioms NewtonLimitState.AnalyticRead.normalized_local_slab_unit_height_of_neutral

end
end CoupledNewtonData
end BasinCrisis
