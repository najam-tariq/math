import NT.DynamicalSystems.BasinCrisis.PhysicalBarrierAxisBudgets

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Filter Function
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

private theorem normalizedPhysicalChart_axis_germ {k : ℕ} {δ ε η : ℝ}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn) (hReal : x.Real)
    (L : PhysicalSheetInput→LiftState) {g : PhysicalSheetCenter→ℝ} (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1) (θ : ℝ) :
    Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g =ᶠ[𝓝 (Y.criticalAxisInput θ)] Y.normalizedPhysicalChart hs hd hRoom L g := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Z := sheetZeroCoords g
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  have cP : Continuous P :=
    (phaseHeightPack_contDiff (contDiff_zero.mpr φ.continuous) hH hu).continuous
  have e : P (Y.criticalAxisInput θ)=Z (Y.physicalCircleInput θ) :=
    Y.critical_phaseHeightPack_axis hs hd hRoom g hS θ
  have hP : Tendsto P (𝓝 (Y.criticalAxisInput θ)) (𝓝 (Z (Y.physicalCircleInput θ))) := by
    have hh : Tendsto P (𝓝 (Y.criticalAxisInput θ)) (𝓝 (P (Y.criticalAxisInput θ))) := cP.continuousAt
    rwa [e] at hh
  have pg := Y.physicalCircle_in_local_slab hs hReal hRoom hdb θ
  have hh := physicalSlab_chart_germ b k δ ε η L g hg pg
  filter_upwards [hh.comp_tendsto hP] with q hq
  unfold normalizedPhysicalChart
  simp only [Function.comp_apply]
  change sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) g (P q) =
    sheetCoordinateMap (physicalSheetMap L) g (P q) at hq
  rw [hq]

set_option maxHeartbeats 1900000 in
/-- Construct the moving barrier of the original normalized map.
Small first and second jet errors control the slope and its first
phase derivative. Only a uniform cubic bound is needed for the
second phase derivative. -/
theorem actual_normalized_moving_barrier {k : ℕ} {δ ε η w τ : ℝ}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (hReal : x.Real) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    (hGraphDeck : ∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z)
    (hDeck : ∀ p, physicalSheetMap (physicalSlabLocalLift k δ ε η b L) (p+(physicalSheetPhaseDeck,0))=
      physicalSheetMap (physicalSlabLocalLift k δ ε η b L) p+(physicalSheetPhaseDeck,0))
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    (hUnit : ∀ θ, HasDerivAt
      (fun y : ℝ => (Y.normalizedBarrierMap hs hd hRoom L S.graph (0,θ,y)).2.2) 1 0)
    (hk : 1 ≤ k) {e M : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hM : 1 ≤ M)
    (hNear : ∀ θ (j : ℕ), j ≤ 2 →
      ‖iteratedFDeriv ℝ j
        (Y.normalizedPhysicalChart hs hd hRoom L S.graph-physicalSheetMap (physicalReferenceFamily k δ ε η))
        (Y.criticalAxisInput θ)‖ ≤ e)
    (hSize : ∀ θ (j : ℕ), 2 ≤ j → j ≤ 3 →
      ‖iteratedFDeriv ℝ j (Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph)
        (Y.criticalAxisInput θ)‖ ≤ M) :
    let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
    let N := M+M^2
    let q := Real.exp (-Real.log 2)
    let K := ∑' n : ℕ, (1+N*((n:ℝ)+1))*q^(n+1)
    let T : MovingBarrierSeriesMajorants q N := {}
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) ∧
      (∀ θ, ‖l θ‖ ≤ e*K) ∧ (∀ θ, ‖deriv l θ‖ ≤ e*K) ∧
      (∀ θ, ‖deriv (deriv l) θ‖ ≤ ∑' n, T.second n) ∧
      ∀ θ, shiftedFeedbackHeight G (movingBarrierGraph l) 0 θ 0=0 ∧
        HasDerivAt (fun z => shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) 0 0 := by
  dsimp only
  let L' := physicalSlabLocalLift k δ ε η b L
  let F := Y.normalizedBarrierMap hs hd hRoom L' S.graph
  let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
  let V := Y.normalizedPhysicalChart hs hd hRoom L' S.graph
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let p := (x.2.2.2.1.re,x.2.2.2.2.re)
  let ref := referenceRealLift k δ p.2 ε η p.1
  obtain ⟨hAxis,hAxisG⟩ := Y.normalizedBarrierMap_critical_axis b hs hd hRoom hdb hReal hSmall
    L S hF hS hK hUnit
  have hFD : ContDiff ℝ 3 F :=
    Y.normalizedBarrierMap_contDiff hs hd hReal hRoom hSmall hF S.smooth
  have hFDeck := Y.normalizedBarrierMap_phase_deck hs hd hRoom hGraphDeck hDeck
  obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
  have hV : ContDiff ℝ 3 V := by
    unfold V normalizedPhysicalChart
    exact hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
  have hR : ContDiff ℝ 2 R := physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2)
  have hVdiff (θ : ℝ) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (V-R) (barrierFixedInput p (barrierAxisPoint θ))‖ ≤ e := by
    change ‖iteratedFDeriv ℝ j (V-R) (Y.criticalAxisInput θ)‖ ≤ e
    have hg := Y.normalizedPhysicalChart_axis_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η) b hs hd hRoom hdb hReal L S.smooth.continuous hS θ
    have hh : (V-R) =ᶠ[𝓝 (Y.criticalAxisInput θ)]
        (Y.normalizedPhysicalChart hs hd hRoom L S.graph-R) := hg.sub EventuallyEq.rfl
    rw [(hh.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hNear θ j hj
  obtain ⟨h1,h2,hM₂,hM₃⟩ := barrierFixedMap_axis_jet_budgets V R hV hR p e M hVdiff hSize
  have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨l,hPer,hC,hEq,h0,h1',h2',_⟩ := moving_barrier_from_normalized_axis_jets F ref α (4*(k:ℝ)+1) e M
    hFD (referenceRealLift_contDiff k δ p.2 ε η p.1) hAxis hFDeck (by linarith)
    he he1 hM (fun θ => (reference_barrier_axis_constants k δ p.2 ε η p.1 θ).1)
    (fun θ => (reference_barrier_axis_constants k δ p.2 ε η p.1 θ).2)
    h1 h2 hM₂ hM₃
  have hGerm (θ : ℝ) : F =ᶠ[𝓝 (0,θ,0)] G :=
    Y.normalizedBarrierMap_local_germ b hs hd hRoom hdb hReal L S.smooth.continuous hS θ
  have hSlope (θ : ℝ) : movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ := by
    have hh := hEq θ
    unfold movingBarrierMultiplier movingBarrierForcing at hh ⊢
    rw [(hGerm θ).fderiv_eq] at hh
    exact hh
  exact ⟨l,hPer,hC,hSlope,h0,h1',h2',hAxisG.bottom_double_zero (hC.differentiable (by norm_num)) hSlope⟩

#print axioms actual_normalized_moving_barrier

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
