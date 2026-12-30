import NT.DynamicalSystems.BasinCrisis.NewtonPhysicalPhaseHeightChart
import NT.DynamicalSystems.BasinCrisis.TwoSidedChartComparison
import NT.DynamicalSystems.BasinCrisis.PhysicalSheetHeightCurvature

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Filter Function Set
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

def normalizedPhysicalChart (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) :
    PhysicalSheetInput→PhysicalSheetInput :=
  let φ := Y.phaseHomeomorph hs hD hRoom
  phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale ∘ sheetCoordinateMap (physicalSheetMap L) g ∘
    phaseHeightPack φ Y.criticalHeight Y.criticalLogScale

theorem normalizedPhysicalChart_axis_rotation (Y : x.AnalyticRead)
    (hs : 0 < s) (hD : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    (θ : ℝ) :
    Y.normalizedPhysicalChart hs hD hRoom L g (Y.criticalAxisInput θ) =
      Y.criticalAxisInput (θ+α) :=
  Y.critical_phaseHeight_axis_rotation hs hD hRoom g hg hS hK θ

/-- The height ray used to prove unit derivative is exactly the
coordinate line of this normalized physical map. -/
theorem normalizedPhysicalChart_unit_height_of_ray (Y : x.AnalyticRead)
    (hs : 0 < s) (hD : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1) (θ : ℝ)
    (hUnit : HasDerivAt (fun y : ℝ =>
      physicalNormalizedHeight (Y.phaseHomeomorph hs hD hRoom) Y.criticalHeight
        (fun t => Real.exp (Y.criticalLogScale t))
        (sheetCoordinateMap (physicalSheetMap L) g (sheetZeroCoords g (Y.physicalCircleInput θ)+
          y • (((0,Real.exp (Y.criticalLogScale θ)),(0,0)),0)))) 1 0) :
    HasDerivAt (fun y : ℝ =>
      (Y.normalizedPhysicalChart hs hD hRoom L g
        (((θ,y),(x.2.2.2.1.re,x.2.2.2.2.re)),0)).1.1.2) 1 0 := by
  have hzero := Y.critical_phaseHeightPack_axis hs hD hRoom g hS θ
  have hstep (y : ℝ) :
      phaseHeightPack (Y.phaseHomeomorph hs hD hRoom) Y.criticalHeight Y.criticalLogScale
        (((θ,y),(x.2.2.2.1.re,x.2.2.2.2.re)),0) =
        phaseHeightPack (Y.phaseHomeomorph hs hD hRoom) Y.criticalHeight Y.criticalLogScale
          (Y.criticalAxisInput θ) + y • (((0,Real.exp (Y.criticalLogScale θ)),(0,0)),0) := by
    simp [phaseHeightPack,criticalAxisInput,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,mul_comm]
  apply hUnit.congr_of_eventuallyEq
  filter_upwards with y
  unfold normalizedPhysicalChart
  simp only [Function.comp_apply,phaseHeightUnpack_height,hstep,hzero]

set_option maxHeartbeats 1500000 in
/-- The original physical map in the fully normalized phase-height
chart is close to the reference through order two. The graph map
error is read at the actual new input; the inverse chart budget is
read at its actual output, in the physical height band. -/
theorem normalized_physical_chart_jet_error (Y : x.AnalyticRead)
    (hs : 0 < s) (hD : D < 1) (hr : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hsmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    {k : ℕ} {δ ε η : ℝ} {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c)
    (L : PhysicalSheetInput→LiftState)
    {w τ : ℝ} (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 2 (physicalSlabLocalLift k δ ε η b L))
    {ref : PhysicalSheetInput→PhysicalSheetInput} {B e M N : ℝ}
    (hB : 1 ≤ B) (he : 0 ≤ e) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hRef : ContDiff ℝ 3 ref) (hRefJ : UniformChartPositiveJets ref 3 B)
    (p : PhysicalSheetInput) (hp : |p.1.1.2| ≤ M) :
    let φ := Y.phaseHomeomorph hs hD hRoom
    let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
    let T := sheetCoordinateMap (physicalSheetMap L) S.graph
    let d := newtonAxisJetFactor 3 s*D
    let Q : ℝ := 6*33^3
    let a := 17*d*(1+M)
    let v := (64+16*Q*(1+N)+Q+8*Q^2)*d
    a ≤ 1 →
    P p ∈ physicalLocalCylinder c b.rIn →
    |(T (P p)).1.1.2| ≤ N →
    (∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (T-ref) (P p)‖ ≤ e) →
    ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (Y.normalizedPhysicalChart hs hD hRoom L S.graph-ref) p‖ ≤
        5*B*a+8*e+2*v*(8*(B+e))^2 := by
  dsimp only
  let φ := Y.phaseHomeomorph hs hD hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let G := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let U := sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) S.graph
  let aF : PhysicalSheetInput→PhysicalSheetInput := P-id
  let aG : PhysicalSheetInput→PhysicalSheetInput := G-id
  let d := newtonAxisJetFactor 3 s*D
  let Q : ℝ := 6*33^3
  let a := 17*d*(1+M)
  let v := (64+16*Q*(1+N)+Q+8*Q^2)*d
  intro ha hpIn hOut hErr j hj
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (by
    have h := (newtonActive_dist_components hRoom).1
    simpa only [sub_zero] using h)
  have hd0 : 0 ≤ d := mul_nonneg ((zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _)) hD0
  have hQ : 0 ≤ Q := by norm_num [Q]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hU := sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) (S.smooth.of_le (by norm_num))
  have hPp : sheetGraphCoords S.graph (P p) ∈ physicalLocalCylinder c b.rIn := hpIn
  have hLoc := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous hPp
  rw [show sheetZeroCoords S.graph (sheetGraphCoords S.graph (P p))=P p from
    (sheetZeroHomeomorph S.graph S.smooth.continuous).right_inv _] at hLoc
  have hLoc' : U =ᶠ[𝓝 (P p)] T := hLoc
  have hRefErr : (U-ref) =ᶠ[𝓝 (P p)] (T-ref) := hLoc'.sub EventuallyEq.rfl
  have hOutU : |(U (P p)).1.1.2| ≤ N := by rw [hLoc'.eq_of_nhds]; exact hOut
  obtain ⟨hP,hG,_,hJets⟩ := Y.critical_phase_height_chart_bounds hs hD hr hRoom hsmall
  have haF : ContDiff ℝ 2 aF := (hP.of_le (by norm_num : (2:WithTop ℕ∞)≤3)).sub contDiff_id
  have haG : ContDiff ℝ 2 aG := (hG.of_le (by norm_num : (2:WithTop ℕ∞)≤3)).sub contDiff_id
  have ep : id+aF=P := by unfold aF; abel
  have eg : id+aG=G := by unfold aG; abel
  have hh₁ : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i aF p‖ ≤ a :=
    fun i hi => (hJets p M hM hp i (by omega)).1
  have hh₂ : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (U-ref) (p+aF p)‖ ≤ e := by
    intro i hi
    rw [show p+aF p=P p by exact congrFun ep p,(hRefErr.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hErr i hi
  have hh₃ : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i aG (U (p+aF p))‖ ≤ v := by
    intro i hi
    rw [show p+aF p=P p by exact congrFun ep p]
    exact (hJets (U (P p)) N hN hOutU i (by omega)).2
  have hb := two_sided_chart_jet_error_at hB ha0 ha he hv0 p hU hRef haF haG
    hRefJ hh₁ hh₂ hh₃ j hj
  rw [ep,eg] at hb
  have hOutG : (G∘U∘P) =ᶠ[𝓝 p] (G∘T∘P) := by
    have hp' : Tendsto P (𝓝 p) (𝓝 (P p)) := hP.continuous.continuousAt
    filter_upwards [hLoc'.comp_tendsto hp'] with q hq
    change G (U (P q))=G (T (P q))
    exact congrArg G hq
  have hOutE : ((G∘U∘P)-ref) =ᶠ[𝓝 p] ((G∘T∘P)-ref) :=
    hOutG.sub EventuallyEq.rfl
  rw [(hOutE.iteratedFDeriv ℝ j).eq_of_nhds] at hb
  exact hb

set_option maxHeartbeats 1400000 in
/-- At the actual critical orbit the original physical map has
unit height derivative in the full normalized coordinate chart. -/
theorem normalized_local_slab_unit_height {t a d r C B w τ δ ε η : ℝ} {k : ℕ}
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)) (Y : x.AnalyticRead)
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
    ∀ θ : ℝ, HasDerivAt (fun y : ℝ =>
      (Y.normalizedPhysicalChart (ht0.trans ht) hd hRoom L S.graph
        (((θ,y),(x.2.2.2.1.re,x.2.2.2.2.re)),0)).1.1.2) 1 0 := by
  dsimp only
  intro hy hn hzero θ
  let I := Y.admitted jets hsa hRoomD hRoom
  let X := newtonSampledColumns I ht α
  let N := X.solveSlowFrame α hy hB hn
  let u := newtonRestrict ht.le Y.logScale
  let hs := ht0.trans ht
  have hTube (z : fourierStrip s) : x.tracePath z ∈ A.tube := by
    rw [← Y.admitted_tracePath jets hsa hRoomD hRoom z]
    exact I.inTube z.property
  have hS (t : ℝ) : (Y.physicalCircleInput t).2 = S.graph (Y.physicalCircleInput t).1 :=
    (Y.on_local_physical_sheet b hs hReal hRoom hdb S hTube hConj hSame t).1
  apply Y.normalizedPhysicalChart_unit_height_of_ray hs hd hRoom L S.graph hS
  have he : (fun γ => (newtonPhysicalSlow ht0 N u γ).1.1.2) =
      fun γ => Real.exp (Y.criticalLogScale γ) :=
    funext fun γ => Y.criticalScale_eq_slow_height ht0 ht hReal N γ
  have hh := Y.physical_local_slab_unit_height b jets hsa hRoomD hRoom hd hdb ht0 ht hB
    hA hReal S hF hτ hConj hSame hy hn hzero θ
  change HasDerivAt (fun y : ℝ =>
    physicalNormalizedHeight (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight
      (fun γ => (newtonPhysicalSlow ht0 N u γ).1.1.2)
      (sheetCoordinateMap (physicalSheetMap L) S.graph (sheetZeroCoords S.graph (Y.physicalCircleInput θ)+
        y • (((0,(newtonPhysicalSlow ht0 N u θ).1.1.2),(0,0)),0)))) 1 0 at hh
  rw [he,congrFun he θ] at hh
  exact hh

#print axioms normalizedPhysicalChart_unit_height_of_ray
#print axioms normalized_physical_chart_jet_error
#print axioms normalized_local_slab_unit_height

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
