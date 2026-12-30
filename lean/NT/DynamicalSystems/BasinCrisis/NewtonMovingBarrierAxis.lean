import NT.DynamicalSystems.BasinCrisis.NewtonNormalizedPhysicalComparison
import NT.DynamicalSystems.BasinCrisis.MovingBarrierAxisCoefficients

namespace BasinCrisis

open Filter Function Set Metric
open scoped Topology BoundedContinuousFunction
noncomputable section

/-- Restrict a map on the parameterized chart to one physical
pair, retaining the base/height ordering used by the barrier. -/
def barrierFixedInput (p : ℝ×ℝ) (q : BarrierRealState) : PhysicalSheetInput :=
  ((q.2,p),q.1)

def barrierFixedOutput (q : PhysicalSheetInput) : BarrierRealState :=
  (q.2,q.1.1)

def barrierFixedMap (p : ℝ×ℝ) (T : PhysicalSheetInput→PhysicalSheetInput) :
    BarrierRealState→BarrierRealState :=
  barrierFixedOutput ∘ T ∘ barrierFixedInput p

theorem barrierFixedMap_contDiff (p : ℝ×ℝ) {T : PhysicalSheetInput→PhysicalSheetInput}
    {n : WithTop ℕ∞} (hT : ContDiff ℝ n T) : ContDiff ℝ n (barrierFixedMap p T) := by
  unfold barrierFixedMap barrierFixedInput barrierFixedOutput
  fun_prop

theorem barrierFixedMap_phase_deck (p : ℝ×ℝ) {T : PhysicalSheetInput→PhysicalSheetInput}
    (hT : ∀ z, T (z+(physicalSheetPhaseDeck,0))=T z+(physicalSheetPhaseDeck,0)) :
    ∀ z, barrierFixedMap p T (z+barrierPhaseUnit)=barrierFixedMap p T z+barrierPhaseUnit := by
  intro z
  have e : barrierFixedInput p (z+barrierPhaseUnit)=barrierFixedInput p z+(physicalSheetPhaseDeck,0) := by
    rcases z with ⟨u,v,w⟩
    simp [barrierFixedInput,physicalSheetPhaseDeck,Prod.mk_add_mk]
  simp only [barrierFixedMap,Function.comp_apply,e,hT]
  rcases T (barrierFixedInput p z) with ⟨⟨⟨u,v⟩,z'⟩,w⟩
  simp [barrierFixedOutput,physicalSheetPhaseDeck,Prod.mk_add_mk]

theorem phaseHeightUnpack_deck {φ : ℝ ≃ₜ ℝ} {H u : ℝ→ℝ} (hφ : ∀ θ, φ (θ+1)=φ θ+1)
    (hH : ∀ θ, H (θ+1)=H θ) (hu : ∀ θ, u (θ+1)=u θ) (p : PhysicalSheetInput) :
    phaseHeightUnpack φ H u (p+(physicalSheetPhaseDeck,0)) =
      phaseHeightUnpack φ H u p+(physicalSheetPhaseDeck,0) := by
  have h (θ : ℝ) : φ.symm (θ+1)=φ.symm θ+1 := by
    apply φ.injective
    rw [φ.apply_symm_apply,hφ,φ.apply_symm_apply]
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  simp only [physicalSheetPhaseDeck,Prod.mk_add_mk,phaseHeightUnpack,add_zero,h,hH,hu]

theorem sheetCoordinateMap_phase_deck {T : PhysicalSheetInput→PhysicalSheetInput}
    {g : PhysicalSheetCenter→ℝ} (hg : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (hT : ∀ z, T (z+(physicalSheetPhaseDeck,0))=T z+(physicalSheetPhaseDeck,0)) (p : PhysicalSheetInput) :
    sheetCoordinateMap T g (p+(physicalSheetPhaseDeck,0)) =
      sheetCoordinateMap T g p+(physicalSheetPhaseDeck,0) := by
  have e₁ (q : PhysicalSheetInput) :
      sheetGraphCoords g (q+(physicalSheetPhaseDeck,0))=sheetGraphCoords g q+(physicalSheetPhaseDeck,0) := by
    rcases q with ⟨z,x⟩
    simp [sheetGraphCoords,Prod.mk_add_mk,hg]
  have e₂ (q : PhysicalSheetInput) :
      sheetZeroCoords g (q+(physicalSheetPhaseDeck,0))=sheetZeroCoords g q+(physicalSheetPhaseDeck,0) := by
    rcases q with ⟨z,x⟩
    simp [sheetZeroCoords,Prod.mk_add_mk,hg]
  simp only [sheetCoordinateMap,Function.comp_apply,e₁,hT,e₂]

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

def normalizedBarrierMap (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) : BarrierRealState→BarrierRealState :=
  barrierFixedMap (x.2.2.2.1.re,x.2.2.2.2.re) (Y.normalizedPhysicalChart hs hd hRoom L g)

theorem normalizedBarrierMap_contDiff (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    {L : PhysicalSheetInput→LiftState} (hL : ContDiff ℝ 3 L)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 3 (Y.normalizedBarrierMap hs hd hRoom L g) := by
  obtain ⟨hP,hG,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
  apply barrierFixedMap_contDiff
  unfold normalizedPhysicalChart
  exact hG.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hL) hg).comp hP)

theorem normalizedBarrierMap_phase_deck (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    {L : PhysicalSheetInput→LiftState} {g : PhysicalSheetCenter→ℝ}
    (hg : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (hL : ∀ p, physicalSheetMap L (p+(physicalSheetPhaseDeck,0))=
      physicalSheetMap L p+(physicalSheetPhaseDeck,0)) :
    ∀ p, Y.normalizedBarrierMap hs hd hRoom L g (p+barrierPhaseUnit)=
      Y.normalizedBarrierMap hs hd hRoom L g p+barrierPhaseUnit := by
  apply barrierFixedMap_phase_deck
  intro p
  have hp := phaseHeightPack_deck (φ:=Y.phaseHomeomorph hs hd hRoom)
    Y.realPhase_deck Y.criticalHeight_periodic Y.criticalLogScale_periodic p
  have hq := phaseHeightUnpack_deck (φ:=Y.phaseHomeomorph hs hd hRoom)
    Y.realPhase_deck Y.criticalHeight_periodic Y.criticalLogScale_periodic
  simp only [normalizedPhysicalChart,Function.comp_apply,hp,sheetCoordinateMap_phase_deck hg hL,hq]

theorem normalizedBarrierMap_zeroSlice (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    {L : PhysicalSheetInput→LiftState} {g : PhysicalSheetCenter→ℝ}
    (hg : ∀ z, (physicalSheetMap L (z,g z)).2=g ((physicalSheetMap L (z,g z)).1)) (θ y : ℝ) :
    (Y.normalizedBarrierMap hs hd hRoom L g (0,θ,y)).1=0 := by
  unfold normalizedBarrierMap normalizedPhysicalChart barrierFixedMap barrierFixedOutput
  simp only [Function.comp_apply]
  change (sheetCoordinateMap (physicalSheetMap L) g (_,0)).2=0
  exact sheetCoordinateMap_invariant_zero hg _

theorem normalizedBarrierMap_axis_rotation (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    {L : PhysicalSheetInput→LiftState} {g : PhysicalSheetCenter→ℝ} (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) (θ : ℝ) :
    Y.normalizedBarrierMap hs hd hRoom L g (0,θ,0)=(0,θ+α,0) := by
  change barrierFixedOutput (Y.normalizedPhysicalChart hs hd hRoom L g (Y.criticalAxisInput θ)) = _
  rw [Y.normalizedPhysicalChart_axis_rotation hs hd hRoom L g hg hS hK θ]
  rfl

/-- On the original normalized critical axis at fixed parameters,
the cutoff extension has exactly the original germ. -/
theorem normalizedBarrierMap_local_germ {k : ℕ} {δ ε η : ℝ}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn) (hReal : x.Real)
    (L : PhysicalSheetInput→LiftState) {g : PhysicalSheetCenter→ℝ} (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1) (θ : ℝ) :
    Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g =ᶠ[𝓝 (0,θ,0)]
      Y.normalizedBarrierMap hs hd hRoom L g := by
  let params := (x.2.2.2.1.re,x.2.2.2.2.re)
  let J := barrierFixedInput params
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Z := sheetZeroCoords g
  have cJ : Continuous J := by unfold J barrierFixedInput; fun_prop
  have hφ := φ.continuous
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  have cP : Continuous P :=
    (phaseHeightPack_contDiff (contDiff_zero.mpr hφ) hH hu).continuous
  have hP : P (J (0,θ,0))=Z (Y.physicalCircleInput θ) :=
    Y.critical_phaseHeightPack_axis hs hd hRoom g hS θ
  have hJ : Tendsto (P∘J) (𝓝 (0,θ,0)) (𝓝 (Z (Y.physicalCircleInput θ))) := by
    have h : Tendsto (P∘J) (𝓝 (0,θ,0)) (𝓝 (P (J (0,θ,0)))) := (cP.comp cJ).continuousAt
    rwa [hP] at h
  have hp := Y.physicalCircle_in_local_slab hs hReal hRoom hdb θ
  have hG := physicalSlab_chart_germ b k δ ε η L g hg hp
  filter_upwards [hG.comp_tendsto hJ] with p hp
  unfold normalizedBarrierMap barrierFixedMap normalizedPhysicalChart
  simp only [Function.comp_apply]
  change sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) g (P (J p)) =
    sheetCoordinateMap (physicalSheetMap L) g (P (J p)) at hp
  rw [hp]

/-- At fixed physical parameters the continuation satisfies the
axioms needed to cancel the original lower edge. The global map
here is the cutoff extension; it has the same germ at the edge. -/
theorem normalizedBarrierMap_critical_axis {k : ℕ} {δ ε η w τ : ℝ}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (hReal : x.Real) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    (hUnit : ∀ θ, HasDerivAt
      (fun y : ℝ => (Y.normalizedBarrierMap hs hd hRoom L S.graph (0,θ,y)).2.2) 1 0) :
    CriticalBarrierAxis (Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph) α ∧
      CriticalBarrierAxis (Y.normalizedBarrierMap hs hd hRoom L S.graph) α := by
  let F := Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
  have hGerm (θ : ℝ) : F =ᶠ[𝓝 (0,θ,0)] G :=
    Y.normalizedBarrierMap_local_germ b hs hd hRoom hdb hReal L S.smooth.continuous hS θ
  have hFc : ContDiff ℝ 3 F :=
    Y.normalizedBarrierMap_contDiff hs hd hReal hRoom hSmall hF S.smooth
  have hFd (θ : ℝ) : DifferentiableAt ℝ F (0,θ,0) :=
    hFc.differentiable (by norm_num) _
  have hRot (θ : ℝ) : G (0,θ,0)=(0,θ+α,0) :=
    Y.normalizedBarrierMap_axis_rotation hs hd hRoom S.smooth.continuous hS hK θ
  have hX (θ : ℝ) : (fderiv ℝ F (0,θ,0) barrierHeightUnit).1=0 := by
    let v : ℝ→BarrierRealState := fun y => (0,θ,y)
    have hv : HasDerivAt v barrierHeightUnit 0 :=
      (hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_const 0 θ).prodMk (hasDerivAt_id 0))
    have h := barrierHorizontalRead.hasFDerivAt.comp_hasDerivAt 0
      ((hFd θ).hasFDerivAt.comp_hasDerivAt 0 hv)
    have e : (fun y => barrierHorizontalRead (F (v y)))=fun _ : ℝ => (0:ℝ) :=
      funext fun y => Y.normalizedBarrierMap_zeroSlice hs hd hRoom S.invariant θ y
    change HasDerivAt (fun y => barrierHorizontalRead (F (v y)))
      (fderiv ℝ F (0,θ,0) barrierHeightUnit).1 0 at h
    rw [e] at h
    exact h.unique (hasDerivAt_const 0 0)
  have hY (θ : ℝ) : (fderiv ℝ F (0,θ,0) barrierHeightUnit).2.2=1 := by
    let v : ℝ→BarrierRealState := fun y => (0,θ,y)
    have hv : HasDerivAt v barrierHeightUnit 0 :=
      (hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_const 0 θ).prodMk (hasDerivAt_id 0))
    have h := barrierHeightRead.hasFDerivAt.comp_hasDerivAt 0
      ((hFd θ).hasFDerivAt.comp_hasDerivAt 0 hv)
    have he : Tendsto v (𝓝 0) (𝓝 (0,θ,0)) := hv.continuousAt
    have hU : HasDerivAt (fun y => barrierHeightRead (F (v y))) 1 0 := by
      apply (hUnit θ).congr_of_eventuallyEq
      filter_upwards [(hGerm θ).comp_tendsto he] with y hy
      exact congrArg barrierHeightRead hy
    exact h.unique hU
  refine ⟨⟨fun θ => (hGerm θ).eq_of_nhds.trans (hRot θ),hFd,hX,hY⟩,
    ⟨hRot,fun θ => (hFd θ).congr_of_eventuallyEq (hGerm θ).symm,?_,?_⟩⟩
  · intro θ
    rw [← (hGerm θ).fderiv_eq]
    exact hX θ
  · intro θ
    rw [← (hGerm θ).fderiv_eq]
    exact hY θ

#print axioms normalizedBarrierMap_phase_deck
#print axioms normalizedBarrierMap_local_germ
#print axioms normalizedBarrierMap_critical_axis

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
