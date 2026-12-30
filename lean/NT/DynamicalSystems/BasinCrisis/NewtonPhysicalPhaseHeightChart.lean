import NT.DynamicalSystems.BasinCrisis.PhaseHeightChartBounds

namespace BasinCrisis
namespace CoupledNewtonData

open Function
open scoped BoundedContinuousFunction
noncomputable section

namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The actual height along the reconstructed critical circle. -/
def criticalHeight (Y : x.AnalyticRead) (θ : ℝ) : ℝ := (Y.physicalCircle θ).2.2

/-- The phase and positive scale are read from the same saved
Newton limit. -/
def criticalLogScale (Y : x.AnalyticRead) : ℝ→ℝ := newtonRealAxis Y.logScale

def criticalAxisInput (_Y : x.AnalyticRead) (θ : ℝ) : PhysicalSheetInput :=
  (((θ,0),(x.2.2.2.1.re,x.2.2.2.2.re)),0)

theorem criticalScale_eq_slow_height (Y : x.AnalyticRead) {t : ℝ}
    (ht0 : 0 < t) (ht : t < s) (hr : x.Real) (N : NewtonSlowOperatorFrame t α) (θ : ℝ) :
    (newtonPhysicalSlow ht0 N (newtonRestrict ht.le Y.logScale) θ).1.1.2 =
      Real.exp (Y.criticalLogScale θ) := by
  rw [newtonPhysicalSlow_height ht0 N (newtonStripReal_restrict ht.le (Y.scale_real hr)) θ,
    ← newtonRealAxis_apply ht0,newtonRealAxis_restrict ht0 ht.le]
  rfl

theorem criticalHeight_periodic (Y : x.AnalyticRead) (θ : ℝ) :
    Y.criticalHeight (θ+1)=Y.criticalHeight θ := by
  have h := Y.realAxisLift_deck θ
  exact (congrArg (fun v : ℝ×ℝ×ℝ => v.2.2) h).trans (add_zero _)

theorem criticalLogScale_periodic (Y : x.AnalyticRead) (θ : ℝ) :
    Y.criticalLogScale (θ+1)=Y.criticalLogScale θ := by
  unfold criticalLogScale newtonRealAxis
  rw [Complex.ofReal_add,Complex.ofReal_one,stripExtend_periodic Y.logScale.property.2]

/-- Phase and height coordinates fixed by the actual critical
orbit are uniformly close to identity on bounded height bands. -/
theorem critical_phase_height_chart_bounds (Y : x.AnalyticRead)
    (hs : 0 < s) (hD₁ : D < 1) (hr : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hsmall : newtonAxisJetFactor 3 s*D ≤ 1/2) :
    let φ := Y.phaseHomeomorph hs hD₁ hRoom
    let H := Y.criticalHeight
    let u := Y.criticalLogScale
    let d := newtonAxisJetFactor 3 s*D
    ContDiff ℝ 3 (phaseHeightPack φ H u) ∧
    ContDiff ℝ 3 (phaseHeightUnpack φ H u) ∧
    (∀ p, phaseHeightPack φ H u (p+(physicalSheetPhaseDeck,0)) =
      phaseHeightPack φ H u p+(physicalSheetPhaseDeck,0)) ∧
    let Q : ℝ := 6*33^3
    ∀ p : PhysicalSheetInput, ∀ M ≥ 0, |p.1.1.2| ≤ M → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (phaseHeightPack φ H u-id) p‖ ≤ 17*d*(1+M) ∧
      ‖iteratedFDeriv ℝ j (phaseHeightUnpack φ H u-id) p‖ ≤
        (64+16*Q*(1+M)+Q+8*Q^2)*d := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (by
    have h := (newtonActive_dist_components hRoom).1
    simpa only [sub_zero] using h)
  have hd : 0 ≤ newtonAxisJetFactor 3 s*D :=
    mul_nonneg ((zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _)) hD
  obtain ⟨⟨hφ,ha⟩,⟨hH,hh⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 3
  obtain ⟨⟨_,hPlus⟩,⟨_,hMinus⟩⟩ := Y.real_axis_scale_bounds hs hr hRoom hD₁.le 3
  obtain ⟨hP,hG,hJ⟩ := phaseHeight_coordinate_jet_bounds (Y.phaseHomeomorph hs hD₁ hRoom)
    Y.criticalHeight Y.criticalLogScale hd hsmall hφ ha hH hh hu hPlus hMinus
  exact ⟨hP,hG,phaseHeightPack_deck Y.realPhase_deck Y.criticalHeight_periodic Y.criticalLogScale_periodic,hJ⟩

theorem critical_phaseHeightPack_axis (Y : x.AnalyticRead)
    (hs : 0 < s) (hD₁ : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (g : PhysicalSheetCenter→ℝ) (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (θ : ℝ) :
    phaseHeightPack (Y.phaseHomeomorph hs hD₁ hRoom) Y.criticalHeight Y.criticalLogScale
      (Y.criticalAxisInput θ) = sheetZeroCoords g (Y.physicalCircleInput θ) := by
  have hz : (Y.physicalCircleInput θ).2-g (Y.physicalCircleInput θ).1=0 := sub_eq_zero.mpr (hS θ)
  apply Prod.ext
  · change (((Y.realPhase θ,Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*0),
        (x.2.2.2.1.re,x.2.2.2.2.re))) = _
    rw [mul_zero,add_zero]
    rfl
  · exact hz.symm

/-- In these same coordinates the physical lifted circle is
exactly the zero axis with its prescribed rigid rotation. -/
theorem critical_phaseHeight_axis_rotation (Y : x.AnalyticRead)
    (hs : 0 < s) (hD₁ : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    {L : PhysicalSheetInput→LiftState} (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    (θ : ℝ) :
    let φ := Y.phaseHomeomorph hs hD₁ hRoom
    let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
    let Q := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
    Q (sheetCoordinateMap (physicalSheetMap L) g (P (Y.criticalAxisInput θ))) =
      Y.criticalAxisInput (θ+α) := by
  let φ := Y.phaseHomeomorph hs hD₁ hRoom
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
  change N.symm (sheetCoordinateMap (physicalSheetMap L) g (N (Y.criticalAxisInput θ)))=_
  have hN (t : ℝ) : N (Y.criticalAxisInput t)=sheetZeroCoords g (Y.physicalCircleInput t) :=
    Y.critical_phaseHeightPack_axis hs hD₁ hRoom g hS t
  rw [hN]
  change N.symm (sheetZeroCoords g
    (physicalSheetMap L (sheetGraphCoords g (sheetZeroCoords g (Y.physicalCircleInput θ)))))=_
  rw [(show sheetGraphCoords g (sheetZeroCoords g (Y.physicalCircleInput θ))=Y.physicalCircleInput θ from
    (sheetZeroHomeomorph g hg).left_inv _),hK,← hN,N.symm_apply_apply]

#print axioms criticalScale_eq_slow_height
#print axioms critical_phase_height_chart_bounds
#print axioms critical_phaseHeight_axis_rotation

end NewtonLimitState.AnalyticRead
end
end CoupledNewtonData
end BasinCrisis
