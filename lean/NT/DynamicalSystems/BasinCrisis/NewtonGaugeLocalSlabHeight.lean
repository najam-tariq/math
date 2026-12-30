import NT.DynamicalSystems.BasinCrisis.NewtonGaugeUniformPhaseFactor
import NT.DynamicalSystems.BasinCrisis.PhysicalSlabGaugeNeutral

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function
open scoped Topology BoundedContinuousFunction
noncomputable section

set_option maxHeartbeats 2800000 in
/-- Apply the transported neutral direction, analytic scale correction,
and original real sheet calculation to the very same saved Newton
circle. The new state changes only the log scale. -/
theorem restored_gauge_local_slab_unit_height
    {m δ s t a α d r C₀ B D D' M w τ ε η : ℝ} {k : ℕ}
    (C : NewtonGaugeCoordinates m δ)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {x : NewtonLimitState s} {y : NewtonLimitState t}
    (Y : x.AnalyticRead) (Z : y.AnalyticRead)
    (jets : NewtonUniformSeedJets (C.transport A) a α r C₀) (hsa : s ≤ a) (hRoomD : d ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ d)
    (ht₀ : 0 < t) (ht : t < s) (hB : 3 ≤ B)
    (hY : x.Real) (hZ : y.Real)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ (C.transport A).tube)
    (hOrbit : ∀ z : fourierStrip s, (C.transport A).G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hTrace : ∀ z ∈ fourierStrip t, y.tracePath z=complexReferenceGauge m δ (x.tracePath z))
    (hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p)))
    (hNear : dist y (newtonActiveSeed t α) ≤ D) (hD : D ≤ 1/2) (hM : 0 ≤ M) (hSmall : 2*M*D ≤ 1/2)
    (hBudget : max D (‖(newtonRestrict ht.le Y.logScale).val‖+(3/2)*(2*M*D)) ≤ D')
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (hD'₁ : D' < 1) (hDr : D' < b.rIn)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L)) (hτ : 0 ≤ τ) :
    let I := Y.admitted jets hsa hRoomD hRoom
    let X := newtonSampledColumns I ht α
    ∀ (hy : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
      (hn : NearStripNormal t (X.normal hy).stripValues B),
    let F := X.solveSlowFrame α hy hB hn
    let u := newtonRestrict ht.le Y.logScale
    NewtonStripReal F.P → newtonSampleScaleDefect F u = 0 →
    (∀ z ∈ fourierStrip t,
      ‖gaugeSlowPhaseFactor m δ x.2.2.2.2 (newtonLiftEmbedding Y.k) (stripExtend F.P.val) z‖ ≤ M) →
    ∃ u' : NewtonAnalytic t,
      let y' := y.withLogScale u'
      let Z' := Z.withLogScale u'
      y'.Real ∧
      ∃ hRoom' : dist y' (newtonActiveSeed t α) ≤ D',
      (∀ z : fourierStrip t, y'.tracePath z ∈ A.tube) ∧
      (∀ z : fourierStrip t, A.G (y'.tracePath z)=y'.traceLift ((z:ℂ)+(α:ℂ))) ∧
      (∀ θ, (Z'.physicalCircleInput θ).2=S.graph (Z'.physicalCircleInput θ).1) ∧
      ∀ θ : ℝ, HasDerivAt (fun v : ℝ =>
        (Z'.normalizedPhysicalChart ht₀ hD'₁ hRoom' L S.graph
          (((θ,v),(y'.2.2.2.1.re,y'.2.2.2.2.re)),0)).1.1.2) 1 0 := by
  dsimp only
  intro hy hn hRealF hzero hFactor
  obtain ⟨_,hU,_,hPassive,hCarry⟩ := restored_gauge_physical_neutral C Y Z jets
    hsa hRoomD hRoom ht₀ ht hB hY hZ hTube hOrbit hTrace hRead hy hn hRealF hzero
  have hSource (z : ℂ) (hz : z ∈ fourierStrip t) : x.tracePath z ∈ C.source :=
    (hTube ⟨z,hz.trans ht⟩).1
  have hu := newtonStripReal_restrict ht.le (Y.scale_real hY)
  obtain ⟨hUpos,hBound,u',hu',hUroom,hScale⟩ :=
    restored_gauge_corrected_log_scale C Y Z ht₀ ht hY hZ hSource hTrace hNear hD
      hRealF hu hM hFactor hSmall
  let y' := y.withLogScale u'
  let Z' := Z.withLogScale u'
  have hR' : y'.Real := y.withLogScale_real hZ hu'
  have hRoom' : dist y' (newtonActiveSeed t α) ≤ D' :=
    (NewtonLimitState.withLogScale_dist_seed hNear hUroom).trans hBudget
  have hTube' (z : fourierStrip t) : y'.tracePath z ∈ A.tube := by
    change y.tracePath z ∈ A.tube
    rw [hTrace _ z.property]
    exact (hTube ⟨z,z.property.trans ht⟩).2.1
  have hOrbit' (z : fourierStrip t) : A.G (y'.tracePath z)=y'.traceLift ((z:ℂ)+(α:ℂ)) := by
    have hz' := strip_real_add_mem z.property α
    have hh := C.trace_conjugacy_original A x hTube hOrbit
      (⟨z,z.property.trans ht⟩ : fourierStrip s)
    change A.passiveLift (complexReferenceGauge m δ (x.tracePath z))=
        complexReferenceGauge m δ (x.tracePath ((z:ℂ)+(α:ℂ))) at hh
    rw [←hTrace _ z.property,←hTrace _ hz'] at hh
    exact congrArg (fun q : NewtonParameterizedState => q.1) hh
  have hGraph' (θ : ℝ) : (Z'.physicalCircleInput θ).2=S.graph (Z'.physicalCircleInput θ).1 :=
    (Z'.on_local_physical_sheet b ht₀ hR' hRoom' hDr S hTube' hOrbit' hRead θ).1
  refine ⟨u',hR',hRoom',hTube',hOrbit',hGraph',?_⟩
  exact Z'.normalized_local_slab_unit_height_of_neutral b ht₀ hR' hRoom' hD'₁ hDr S hF hτ
    hTube' hOrbit' hRead hU (fun θ => (hUpos θ).ne') hCarry hPassive hBound hScale

#print axioms restored_gauge_local_slab_unit_height

end
end CoupledNewtonData
end BasinCrisis
