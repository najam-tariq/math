import NT.DynamicalSystems.BasinCrisis.PrecriticalShiftedParameterTrapping
import NT.DynamicalSystems.BasinCrisis.NewtonMovingBarrierBandTransfer

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function Metric
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

def criticalHeightParameter (_Y : x.AnalyticRead) : ℝ := x.2.2.2.1.re
def criticalAngleParameter (_Y : x.AnalyticRead) : ℝ := x.2.2.2.2.re

/-- Keep the angle parameter fixed, but allow the physical height
parameter to vary. The phase and height charts stay fixed at the
critical data, while the invariant graph is parameterized. -/
theorem normalizedPhysicalChart_varyHeight_germ
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    (p : PhysicalSheetInput) (hν : p.1.2.2=Y.criticalAngleParameter)
    (hWidth : D+max (Real.exp D*|p.1.1.2|) |p.1.2.1-Y.criticalHeightParameter|<b.rIn) :
    Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g =ᶠ[𝓝 p]
      Y.normalizedPhysicalChart hs hd hRoom L g := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Q := physicalSheetSlabProjection
  let q0 : PhysicalSheetSlabCoordinates := (0,(0,α))
  let θ := p.1.1.1
  let T := P p
  have he : Q (sheetGraphCoords g T) =
      (Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*p.1.1.2,p.1.2) := rfl
  have ek : Q (Y.physicalCircleInput θ) =
      (Y.criticalHeight θ,(Y.criticalHeightParameter,Y.criticalAngleParameter)) := rfl
  have hbase : dist (Q (Y.physicalCircleInput θ)) q0 ≤ D := by
    by_contra! h
    have hh := Y.physicalCircle_in_local_slab hs hReal hRoom h θ
    change dist (Q (Y.physicalCircleInput θ)) q0 < dist (Q (Y.physicalCircleInput θ)) q0 at hh
    exact (lt_irrefl _) hh
  have hσ : Real.exp (Y.criticalLogScale θ)≤Real.exp D := by
    have hu := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hu
    rw [sub_zero,← Y.scale] at hu
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((newtonRealAxis_value_bound hs Y.logScale θ).trans hu))
  have hstep : dist (Q (sheetGraphCoords g T)) (Q (Y.physicalCircleInput θ)) ≤
      max (Real.exp D*|p.1.1.2|) |p.1.2.1-Y.criticalHeightParameter| := by
    rw [dist_eq_norm,he,ek]
    change max ‖Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*p.1.1.2-Y.criticalHeight θ‖
      (max ‖p.1.2.1-Y.criticalHeightParameter‖ ‖p.1.2.2-Y.criticalAngleParameter‖)≤_
    rw [hν,sub_self,norm_zero,max_eq_left (norm_nonneg _),add_sub_cancel_left]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact max_le_max (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)) le_rfl
  have hp : sheetGraphCoords g T∈physicalLocalCylinder q0 b.rIn :=
    ((dist_triangle _ _ _).trans (add_le_add hstep hbase)).trans_lt (by linarith)
  have hG := physicalSlab_chart_germ b k δ ε η L g hg hp
  rw [(show sheetZeroCoords g (sheetGraphCoords g T)=T from (sheetZeroHomeomorph g hg).right_inv _)] at hG
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  have hP : Continuous P := (phaseHeightPack_contDiff (contDiff_zero.mpr φ.continuous) hH hu).continuous
  have hp' : Tendsto P (𝓝 p) (𝓝 T) := hP.continuousAt
  filter_upwards [hG.comp_tendsto hp'] with z hz
  unfold normalizedPhysicalChart
  simp only [Function.comp_apply]
  change sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) g (P z)=
    sheetCoordinateMap (physicalSheetMap L) g (P z) at hz
  rw [hz]

private theorem shiftedPhysicalInput_height_bound {l : ℝ→ℝ} {a : ℝ}
    (hℓ : ∀ θ, |l θ|≤a) (m ν x θ w : ℝ) (hw : w∈Icc 0 highTop) :
    |(shiftedPhysicalInput (movingBarrierGraph l) m ν x θ w).1.1.2|≤highTop+a := by
  have hl : |movingBarrierGraph l (x,θ)|≤a := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global _) (hℓ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  change |w+movingBarrierGraph l (x,θ)|≤highTop+a
  exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hw.1).trans_le hw.2) hl)

set_option maxHeartbeats 1600000 in
/-- Strict precritical trapping for the original parameterized
normalized map. The extension is used for differentiability
of its real germ throughout the parameter rectangle. -/
theorem actual_normalized_strict_precritical
    {k : ℕ} {δ ε η ρ w₀ τ : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w₀ τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    (param : GoodParameters ε η ρ) {Dr e a b₁ μ : ℝ}
    (hμ : -ρ≤μ) (hBefore : μ<Y.criticalHeightParameter)
    (hDr : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤Dr)
    {l : ℝ→ℝ} (hl : Differentiable ℝ l) (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b₁) (ha : a≤1)
    (hWidth : D+max (Real.exp D*(highTop+a)) (Y.criticalHeightParameter-μ)<b.rIn)
    (hParamBudget : e+(a+b₁)*e<ε)
    (hTopBudget : e+(2+ε*Dr)*a<ε*(radial highTop-2*η-ρ))
    (hVerticalBudget : e+(a+b₁)*e<1-ε*Dr) :
    let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
    let μc := Y.criticalHeightParameter
    let ν := Y.criticalAngleParameter
    let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
    (∀ z θ, |z|≤1/2 → 0≤ shiftedPhysicalHeight T (movingBarrierGraph l) μc ν z θ 0) →
    (∀ z θ w, |z|≤1/2 → w∈Icc 0 highTop →
      let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν z θ w
      ‖T p-R p‖≤e) →
    (∀ m z θ w, m∈Icc μ μc → |z|≤1/2 → w∈Icc 0 highTop →
      let p := shiftedPhysicalInput (movingBarrierGraph l) m ν z θ w
      ‖fderiv ℝ T p-fderiv ℝ R p‖≤e) →
    ∀ z θ w, |z|≤1/2 → w∈Icc 0 highTop →
      (ε-e-(a+b₁)*e)*(μc-μ)≤ shiftedPhysicalHeight T (movingBarrierGraph l) μ ν z θ w ∧
      shiftedPhysicalHeight T (movingBarrierGraph l) μ ν z θ w∈Ioo 0 highTop := by
  dsimp only
  intro hCritical h0 h1
  let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
  let U := Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let μc := Y.criticalHeightParameter
  let ν := Y.criticalAngleParameter
  have hUc : ContDiff ℝ 3 U := by
    obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
    unfold U normalizedPhysicalChart
    exact hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
  have hSmooth (m z θ w : ℝ) (hm : m∈Icc μ μc) (_ : |z|≤1/2) (hw : w∈Icc 0 highTop) :
      DifferentiableAt ℝ T (shiftedPhysicalInput (movingBarrierGraph l) m ν z θ w) := by
    let p := shiftedPhysicalInput (movingBarrierGraph l) m ν z θ w
    have hW : |p.1.1.2|≤highTop+a := shiftedPhysicalInput_height_bound hℓ m ν z θ w hw
    have hμW : |p.1.2.1-μc|≤μc-μ := by
      change |m-μc|≤μc-μ
      rw [abs_of_nonpos (sub_nonpos.mpr hm.2)]
      linarith only [hm.1]
    have hW' : D+max (Real.exp D*|p.1.1.2|) |p.1.2.1-μc|<b.rIn :=
      (add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg D)) hμW) D).trans_lt hWidth
    have hGerm : U =ᶠ[𝓝 p] T := Y.normalizedPhysicalChart_varyHeight_germ
      (k:=k) (δ:=δ) (ε:=ε) (η:=η) b hs hd hReal hRoom L S.graph S.smooth.continuous p rfl hW'
    exact (hUc.differentiable (by norm_num) p).congr_of_eventuallyEq hGerm.symm
  exact shiftedPhysicalHeight_strict_precritical T k δ ν μc μ param hμ hBefore hDr
    hl hℓ hℓ₁ ha hParamBudget hTopBudget hVerticalBudget hCritical hSmooth h0 h1

#print axioms normalizedPhysicalChart_varyHeight_germ
#print axioms actual_normalized_strict_precritical

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
