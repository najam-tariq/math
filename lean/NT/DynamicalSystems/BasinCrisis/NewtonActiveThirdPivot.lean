import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonPureSlowColumns

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- A fixed-width third-pivot comparison for the literal ambient
log operator transfers to the active shrinking strips. The free
direction to which the comparison applies is the fixed interior
response; the active direction is its actual restriction. -/
theorem ambient_active_third_pivot {R r H s α ε L b d : ℝ}
    (hr : r ≤ R) (hs : s ≤ H) (hHR : H < R) (hsr : s < r) (hs₀ : 0 < s)
    (hε : 0 < ε) (hL : 0 ≤ L)
    (I : NewtonAmbientLogInputs R H α)
    (p : NewtonDirections (NewtonAnalytic R))
    (hp : newtonDirectionSize (p-newtonPureSlow R) ≤ d)
    (hJ : ∀ w, ‖(I.response hHR w).val‖ ≤ L*newtonDirectionSize w)
    (hPure : ‖(I.response hHR (newtonPureSlow R)+(2*(ε:ℂ)) • (1:NewtonAnalytic H)).val‖ ≤ b)
    (hSmall : b+L*d ≤ ε) :
    ε ≤ ‖newtonMean hs₀ ((I.restrict hr hs).response hsr (newtonDirectionRestrict hr p))‖ := by
  have hpivot := fixed_log_pivot_from_free_direction (hs₀.trans_le hs) hε hL p
    (I.response hHR) hJ hp hPure hSmall
  rw [I.response_restrict hr hs hHR hsr p,newtonRestrict_mean]
  exact hpivot

/-- Quantitative pure-input estimates on the fixed direction and
response strips. The Hessian tables are those of the nearby map. -/
structure AmbientPurePivotBounds {R H α : ℝ} (I : NewtonAmbientLogInputs R H α)
    (ε B C d a b η : ℝ) : Prop where
  Bpos : 0 ≤ B
  dpos : 0 ≤ d
  ηpos : 0 ≤ η
  reciprocal : ‖I.k.val‖ ≤ 2
  tangentFast : ‖I.tangent.2.1.val‖ ≤ 1
  tangentSlow : ‖I.tangent.2.2.val‖ ≤ 1
  phaseFast : ‖I.fast.1.val‖ ≤ B
  phaseSlow : ‖I.slow.1.val‖ ≤ B
  tableFast : NewtonAmbientColumnTableBound I.fastTable C
  tableSlow : NewtonAmbientColumnTableBound I.slowTable C
  tilt : ‖(I.PWide*I.scaleWide).val‖ ≤ d
  scale : ‖(I.scaleWide-1).val‖ ≤ d
  verticalFast : newtonVectorSup I.fastTable.stateSlow ≤ a
  verticalSlow : newtonVectorSup (I.slowTable.stateSlow -
    ((0,0,(-(2*(ε:ℂ))) • 1):NewtonAnalyticVector H)) ≤ b
  multiplier : ‖I.F.nSlow.val-1‖ ≤ η
  normalCoupling : ‖I.F.N.c.val‖ ≤ η

def ambientPurePivotError (R H ε B C d a b η : ℝ) : ℝ :=
  let e := (3+6*B)*max (d/((R-H)/2)) (C*(3*d)+max a b)
  (32/27)*(e+(1/4)*e+η*((5/4)*(2*ε+e))+η*(2*ε))

set_option maxHeartbeats 1800000 in
theorem ambient_pure_log_error {R H α ε B C d a b η : ℝ}
    (hHR : H < R) (hε : 0 < ε) (I : NewtonAmbientLogInputs R H α)
    (h : AmbientPurePivotBounds I ε B C d a b η) :
    ‖(I.response hHR (newtonPureSlow R)+(2*(ε:ℂ)) • (1:NewtonAnalytic H)).val‖ ≤
      ambientPurePivotError R H ε B C d a b η := by
  let q := newtonPureSlow R
  let Z := newtonFrameStripValues (I.deltaTangent hHR q) (I.deltaFast hHR q) (I.deltaSlow hHR q)
  let d₀ := max (d/((R-H)/2)) (C*(3*d)+max a b)
  let e := (3+6*B)*d₀
  have hZ : MovingFrameBound (Z.delta (pureSlowReferenceColumns ε)) d₀ :=
    ambient_pure_slow_columns_near hHR h.dpos I.tangentWide I.PWide I.scaleWide I.fastTable I.slowTable
      h.tableFast h.tableSlow h.tilt h.scale h.verticalFast h.verticalSlow
  have hPred : newtonIncrementBlock (I.prediction hHR q) =
      framedNormalVariation I.k.val (newtonFrameStripValues I.tangent I.fast I.slow) Z :=
    newtonNormalPrediction_apply I.k I.tangent I.fast I.slow (I.deltaTangent hHR)
      (I.deltaFast hHR) (I.deltaSlow hHR) q
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pureSlow_predicted_block_close I.k.val
    (newtonFrameStripValues I.tangent I.fast I.slow) Z h.reciprocal h.tangentFast h.tangentSlow h.phaseFast h.phaseSlow hZ
  rw [← hPred] at h₁ h₂ h₃ h₄
  have he₀ : 0 ≤ e := by
    dsimp [e,d₀]
    have hh := half_pos (sub_pos.mpr hHR)
    exact mul_nonneg (by have hb := h.Bpos; positivity) ((div_nonneg h.dpos hh.le).trans (le_max_left _ _))
  change ‖(I.F.logBlockResponse (I.prediction hHR q)+(2*(ε:ℂ)) • (1:NewtonAnalytic H)).val‖ ≤ _
  exact actual_log_pure_slow_small hε h.ηpos he₀ I.F (I.prediction hHR q) h₁ h₂ h₃ h₄ h.multiplier h.normalCoupling

/-- Sufficient quantitative third-pivot conditions for the actual
ambient operator. The active pivot retains the fixed-width bound. -/
theorem ambient_active_third_pivot_from_columns {R r H s α ε L B C d a b η u : ℝ}
    (hr : r ≤ R) (hs : s ≤ H) (hHR : H < R) (hsr : s < r) (hs₀ : 0 < s)
    (hε : 0 < ε) (hL : 0 ≤ L) (I : NewtonAmbientLogInputs R H α)
    (p : NewtonDirections (NewtonAnalytic R)) (hp : newtonDirectionSize (p-newtonPureSlow R) ≤ u)
    (hJ : ∀ w, ‖(I.response hHR w).val‖ ≤ L*newtonDirectionSize w)
    (h : AmbientPurePivotBounds I ε B C d a b η)
    (hSmall : ambientPurePivotError R H ε B C d a b η+L*u ≤ ε) :
    ε ≤ ‖newtonMean hs₀ ((I.restrict hr hs).response hsr (newtonDirectionRestrict hr p))‖ :=
  ambient_active_third_pivot hr hs hHR hsr hs₀ hε hL I p hp hJ
    (ambient_pure_log_error hHR hε I h) hSmall

#print axioms ambient_active_third_pivot
#print axioms ambient_pure_log_error
#print axioms ambient_active_third_pivot_from_columns

end
end CoupledNewtonData
end BasinCrisis
