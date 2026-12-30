import NT.DynamicalSystems.BasinCrisis.PhysicalSlabLocalSheet
import NT.DynamicalSystems.BasinCrisis.PhysicalNewtonNeutral

namespace BasinCrisis

open Set Filter Function
open scoped BoundedContinuousFunction Topology
noncomputable section

theorem physicalSlab_chart_germ {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c)
    (k : ℕ) (δ ε η : ℝ) (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ)
    (hg : Continuous g) {p : PhysicalSheetInput}
    (hp : p ∈ physicalLocalCylinder c b.rIn) :
    sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) g =ᶠ[𝓝 (sheetZeroCoords g p)]
       sheetCoordinateMap (physicalSheetMap L) g := by
  let Z := sheetZeroCoords g
  let J := sheetGraphCoords g
  have hJZ : J (Z p)=p := (sheetZeroHomeomorph g hg).left_inv p
  have hJ : Continuous J := (sheetZeroHomeomorph g hg).continuous_invFun
  have hh := physicalSlabLocalLift_eventuallyEq_of_inner k δ ε η b L hp
  have hb : Tendsto J (𝓝 (Z p)) (𝓝 p) := by
    have hb' : Tendsto J (𝓝 (Z p)) (𝓝 (J (Z p))) := hJ.continuousAt
    simpa only [hJZ] using hb'
  filter_upwards [hh.comp_tendsto hb] with q hq
  change Z (physicalSheetMap (physicalSlabLocalLift k δ ε η b L) (J q)) =
    Z (physicalSheetMap L (J q))
  change physicalSlabLocalLift k δ ε η b L (J q)=L (J q) at hq
  unfold physicalSheetMap physicalSheetForwardCenter
  rw [hq]

namespace CoupledNewtonData

set_option maxHeartbeats 1200000 in
/-- The normalized height derivative belongs to the original local
physical map. The global smooth extension is used only to construct
the graph; its values and derivatives near the critical circle
agree with the local map. -/
theorem NewtonLimitState.AnalyticRead.physical_local_slab_unit_height
    {s t a α d r C B w τ δ ε η : ℝ} {k : ℕ} {A : NewtonDeckAmbient}
    {L : PhysicalSheetInput→LiftState} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (jets : NewtonUniformSeedJets A a α r C) (hsa : s ≤ a) (hRoomD : d ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ d) (hd : d < 1) (hdb : d < b.rIn)
    (ht0 : 0 < t) (ht : t < s) (hB : 3 ≤ B)
    (hA : NewtonAmbientReal A) (hReal : x.Real)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L)) (hτ : 0 ≤ τ)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p))) :
    let I := Y.admitted jets hsa hRoomD hRoom
    let X := newtonSampledColumns I ht α
    ∀ (hy : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
    (hn : NearStripNormal t (X.normal hy).stripValues B),
    let N := X.solveSlowFrame α hy hB hn
    let u := newtonRestrict ht.le Y.logScale
    newtonSampleScaleDefect N u = 0 →
    let K := Y.physicalCircleInput
    let Z := sheetZeroCoords S.graph
    let T := sheetCoordinateMap (physicalSheetMap L) S.graph
    let phase := Y.phaseHomeomorph (ht0.trans ht) hd hRoom
    let σ := fun θ => (newtonPhysicalSlow ht0 N u θ).1.1.2
    ∀ θ : ℝ, HasDerivAt (fun y : ℝ => physicalNormalizedHeight phase (fun t => (K t).1.1.2)
        σ (T (Z (K θ)+y • (((0,σ θ),(0,0)),0)))) 1 0 := by
  dsimp only
  intro hy hn hzero
  let I := Y.admitted jets hsa hRoomD hRoom
  let X := newtonSampledColumns I ht α
  let N := X.solveSlowFrame α hy hB hn
  let u := newtonRestrict ht.le Y.logScale
  let K := Y.physicalCircleInput
  let Z := sheetZeroCoords S.graph
  let σ := fun θ => (newtonPhysicalSlow ht0 N u θ).1.1.2
  let hs := ht0.trans ht
  let F := physicalSlabLocalLift k δ ε η b L
  have hIn (θ : ℝ) : K θ ∈ physicalLocalCylinder (0,(0,α)) b.rIn :=
    Y.physicalCircle_in_local_slab hs hReal hRoom hdb θ
  have hGerm (θ : ℝ) : F =ᶠ[𝓝 (K θ)] fun p => physicalReadNewton (A.G (physicalInputNewton p)) := by
    have hTube : physicalInputNewton (K θ) ∈ A.tube := by
      rw [Y.physicalCircleInput_eq_trace hs hReal θ,
        ← Y.admitted_tracePath jets hsa hRoomD hRoom (stripRealPoint hs θ)]
      exact I.inTube (stripRealPoint hs θ).property
    have hF := physicalSlabLocalLift_eventuallyEq_of_inner k δ ε η b L (hIn θ)
    have hL : L =ᶠ[𝓝 (K θ)] fun p => physicalReadNewton (A.G (physicalInputNewton p)) := by
      filter_upwards [physicalInputNewtonCLM.continuous.continuousAt.preimage_mem_nhds
        (A.openTube.mem_nhds hTube)] with p hp
      exact hSame p hp
    exact hF.trans hL
  have hN := Y.physical_neutral_slow jets hsa hRoomD hRoom hd ht0 ht hB hA hReal
    S hF hτ hConj hGerm hy hn hzero
  intro θ
  have hhi := (hN θ).2.2.2
  let J : ℝ→PhysicalSheetInput := fun y => Z (K θ)+y • (((0,σ θ),(0,0)),0)
  have hJ : Continuous J := by unfold J; fun_prop
  have hJ0 : J 0=Z (K θ) := by simp [J]
  have hj : Tendsto J (𝓝 0) (𝓝 (Z (K θ))) := by
    rw [← hJ0]
    exact hJ.continuousAt
  have hslope := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous (hIn θ)
  have he := hslope.comp_tendsto hj
  apply hhi.congr_of_eventuallyEq
  filter_upwards [he] with y hy'
  change sheetCoordinateMap (physicalSheetMap F) S.graph (J y) =
    sheetCoordinateMap (physicalSheetMap L) S.graph (J y) at hy'
  exact congrArg (physicalNormalizedHeight (Y.phaseHomeomorph hs hd hRoom)
    (fun t => (K t).1.1.2) σ) hy'.symm

#print axioms physicalSlab_chart_germ
#print axioms NewtonLimitState.AnalyticRead.physical_local_slab_unit_height

end CoupledNewtonData
end
end BasinCrisis
