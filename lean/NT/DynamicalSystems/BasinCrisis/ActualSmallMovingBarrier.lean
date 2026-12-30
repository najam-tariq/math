import NT.DynamicalSystems.BasinCrisis.ActualNormalizedMovingBarrier
import NT.DynamicalSystems.BasinCrisis.MovingBarrierSmallAxis
import NT.DynamicalSystems.BasinCrisis.NormalizedPostcriticalLift

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter
open scoped Topology
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

set_option maxSynthPendingDepth 25 in
set_option synthInstance.maxHeartbeats 300000 in
/-- For the actual normalized lift, a small cubic error on the
axis supplies the stronger smallness of the moving barrier used
when comparing the full upper-band dynamics. -/
theorem actual_moving_barrier_small_through_two {k : ℕ} {δ ε η w τ : ℝ}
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
    (hk : 1 ≤ k) {e M : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hM : 1 ≤ M) :
    let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
    let R := referenceRealLift k δ Y.criticalAngleParameter ε η Y.criticalHeightParameter
    let T : MovingBarrierSeriesMajorants (Real.exp (-Real.log 2)) (M+M^2) := {}
    (∀ θ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (G-R) (barrierAxisPoint θ)‖ ≤ e) →
    (∀ θ (j : ℕ), 2 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j G (barrierAxisPoint θ)‖ ≤ M) →
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) ∧
      (∀ θ, ‖l θ‖ ≤ e*∑' n,T.term n) ∧
      (∀ θ, ‖deriv l θ‖ ≤ e*∑' n,T.first n) ∧
      (∀ θ, ‖deriv (deriv l) θ‖ ≤ e*∑' n,T.second n) ∧
      ∀ θ, shiftedFeedbackHeight G (movingBarrierGraph l) 0 θ 0=0 ∧
        HasDerivAt (fun z => shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) 0 0 := by
  dsimp only
  intro hNear hSize
  let F := Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
  let R := referenceRealLift k δ Y.criticalAngleParameter ε η Y.criticalHeightParameter
  obtain ⟨hAxis,hAxisG⟩ := Y.normalizedBarrierMap_critical_axis b hs hd hRoom hdb hReal hSmall
    L S hF hS hK hUnit
  have hFc : ContDiff ℝ 3 F :=
    Y.normalizedBarrierMap_contDiff hs hd hReal hRoom hSmall hF S.smooth
  have hFD := Y.normalizedBarrierMap_phase_deck hs hd hRoom hGraphDeck hDeck
  have hRc : ContDiff ℝ 3 R := by
    rw [show R=barrierFixedMap (Y.criticalHeightParameter,Y.criticalAngleParameter)
      (physicalSheetMap (physicalReferenceFamily k δ ε η)) from rfl]
    exact barrierFixedMap_contDiff _ (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 3))
  have hGerm (θ : ℝ) : F =ᶠ[𝓝 (barrierAxisPoint θ)] G :=
    Y.normalizedBarrierMap_local_germ b hs hd hRoom hdb hReal L S.smooth.continuous hS θ
  have hDiff (θ : ℝ) (j : ℕ) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j (F-R) (barrierAxisPoint θ)‖ ≤ e := by
    rw [((hGerm θ).sub (EventuallyEq.rfl (f:=R))).iteratedFDeriv ℝ j |>.eq_of_nhds]
    exact hNear θ j hj
  have hSz (θ : ℝ) (j : ℕ) (hj₀ : 2≤j) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j F (barrierAxisPoint θ)‖ ≤ M := by
    rw [((hGerm θ).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hSize θ j hj₀ hj
  have h₁ (θ : ℝ) : ‖fderiv ℝ F (barrierAxisPoint θ)-fderiv ℝ R (barrierAxisPoint θ)‖ ≤ e := by
    have hh := hDiff θ 1 (by decide)
    rw [norm_iteratedFDeriv_one,fderiv_sub (hFc.differentiable (by norm_num) _)
      ((hRc : ContDiff ℝ 3 R).differentiable (by norm_num) _)] at hh
    exact hh
  have h₂ (θ : ℝ) : ‖sheetSecond F (barrierAxisPoint θ)-sheetSecond R (barrierAxisPoint θ)‖ ≤ e := by
    have hh := hDiff θ 2 (by decide)
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
    change ‖sheetSecond (F-R) (barrierAxisPoint θ)‖ ≤ e at hh
    rwa [chart_second_sub (hFc.of_le (by norm_num)) ((hRc : ContDiff ℝ 3 R).of_le (by norm_num))] at hh
  have hB₂ (θ : ℝ) : ‖sheetSecond F (barrierAxisPoint θ)‖ ≤ M := by
    have hh := hSz θ 2 (by decide) (by decide)
    rwa [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
  have hB₃ (θ : ℝ) : ‖fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)‖ ≤ M := by
    have hh := hSz θ 3 (by decide) (by decide)
    rwa [←norm_iteratedFDeriv_fderiv,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
  have hk₁ : (1:ℝ)≤k := by exact_mod_cast hk
  obtain ⟨l,hPer,hC,hEq,h0,h1',h2',_⟩ := moving_barrier_from_small_axis_forcing F R α (4*(k:ℝ)+1) e M
    hFc hRc hAxis hFD (by linarith only [hk₁]) he he1 hM
    (fun θ => (reference_barrier_axis_constants k δ Y.criticalAngleParameter ε η Y.criticalHeightParameter θ).1)
    (fun θ => (reference_barrier_axis_constants k δ Y.criticalAngleParameter ε η Y.criticalHeightParameter θ).2)
    h₁ h₂ (fun θ => hDiff θ 3 (by decide)) hB₂ hB₃
  have hSlope (θ : ℝ) : movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ := by
    have h := hEq θ
    unfold movingBarrierMultiplier movingBarrierForcing at h ⊢
    have he : fderiv ℝ F (0,θ,0)=fderiv ℝ G (0,θ,0) := (hGerm θ).fderiv_eq
    rw [he] at h
    exact h
  exact ⟨l,hPer,hC,hSlope,h0,h1',h2',hAxisG.bottom_double_zero (hC.differentiable (by norm_num)) hSlope⟩

#print axioms actual_moving_barrier_small_through_two

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
