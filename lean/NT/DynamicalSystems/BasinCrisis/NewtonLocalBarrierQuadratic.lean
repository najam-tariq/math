import NT.DynamicalSystems.BasinCrisis.ActualNormalizedMovingBarrier
import NT.DynamicalSystems.BasinCrisis.MovingBarrierLocalQuadratic
import NT.DynamicalSystems.BasinCrisis.PhysicalBarrierAxisCurvature

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Filter Function Set Metric
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- A uniform horizontal interval in the moving lower edge stays
inside the original physical slab. The parameter pair stays fixed
and the perturbation from the real critical circle is only height. -/
theorem normalizedBarrierBottom_inner_eq
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ)
    {l : ℝ→ℝ} (hℓ : ∀ θ, |l θ| ≤ 1) (z θ : ℝ)
    (hz : |z| ≤ (b.rIn-D)/(4*Real.exp D)) :
    shiftedFeedbackHeight (Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g)
      (movingBarrierGraph l) z θ 0 =
      shiftedFeedbackHeight (Y.normalizedBarrierMap hs hd hRoom L g) (movingBarrierGraph l) z θ 0 := by
  let a := (x.2.2.2.1.re,x.2.2.2.2.re)
  let w := movingBarrierProfile z*l θ
  let Q := physicalSheetSlabProjection
  let Z := sheetGraphCoords g
  let P := phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale
  let p := barrierFixedInput a (barrierUnshift (movingBarrierGraph l) (z,θ,0))
  have eP : Q (Z (P p))=(Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*w,a) := by
    change (Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*(0+w),a)=_
    rw [zero_add]
  have eK : Q (Y.physicalCircleInput θ)=(Y.criticalHeight θ,a) := rfl
  have hq : ‖Q (Z (P p))-Q (Y.physicalCircleInput θ)‖ ≤ Real.exp D*|z| := by
    rw [eP,eK]
    change max ‖Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*w-Y.criticalHeight θ‖ ‖a-a‖ ≤ _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),add_sub_cancel_left,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hu := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hu
    rw [sub_zero,← Y.scale] at hu
    have hu' : Y.criticalLogScale θ ≤ D :=
      (le_abs_self _).trans ((newtonRealAxis_value_bound hs Y.logScale θ).trans hu)
    have hW : |w|≤|z| := by
      rw [show w=movingBarrierProfile z*l θ from rfl,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hℓ θ)).trans (movingBarrierProfile_abs_le z)
    exact mul_le_mul (Real.exp_le_exp.mpr hu') hW (abs_nonneg _) (Real.exp_nonneg _)
  have hstep : dist (Q (Z (P p))) (Q (Y.physicalCircleInput θ)) ≤ (b.rIn-D)/4 := by
    rw [dist_eq_norm]
    have h := hq.trans (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg D))
    exact h.trans_eq (by field_simp [(Real.exp_pos D).ne'])
  have hk : dist (Q (Y.physicalCircleInput θ)) (0,(0,α)) < (D+b.rIn)/2 :=
    Y.physicalCircle_in_local_slab hs hReal hRoom (by linarith) θ
  have hp : Q (Z (P p)) ∈ closedBall (0,(0,α)) b.rIn := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ _ _).trans (by linarith)
  have hh := physicalSlabLocalLift_map_eq_of_inner k δ ε η b L hp
  unfold shiftedFeedbackHeight normalizedBarrierMap barrierFixedMap normalizedPhysicalChart
  simp only [Function.comp_apply,sheetCoordinateMap]
  change (barrierShift (movingBarrierGraph l)
    (barrierFixedOutput (phaseHeightUnpack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale
      (sheetZeroCoords g (physicalSheetMap (physicalSlabLocalLift k δ ε η b L) (Z (P p))))))).2.2 = _
  rw [hh]

/-- A strict curvature margin on the exact normalized axis gives a
quadratic bottom residual for the original map, uniformly in the
phase. The cutoff is only used to produce a smooth periodic extension;
it is absent on the returned lower-edge interval. -/
theorem actual_normalized_barrier_positive_near_axis
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ)
    {l : ℝ→ℝ} (hℓ : ∀ θ, |l θ| ≤ 1) (hl : ContDiff ℝ 2 l) (hPer : Periodic l 1) :
    let F := Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g
    let G := Y.normalizedBarrierMap hs hd hRoom L g
    ContDiff ℝ 2 F → CriticalBarrierAxis F α →
    (∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit) →
    (∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ) →
    ∀ {κ : ℝ}, 0 < κ →
      (∀ θ, κ ≤ deriv (deriv (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0)) 0) →
    ∃ a : ℝ, 0 < a ∧ ∀ z θ, |z|≤a →
      κ/4*z^2 ≤ shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0 := by
  dsimp only
  intro hF hAxis hDeck hSlope κ hκ hCurv
  obtain ⟨a,ha,hBound⟩ := moving_barrier_local_quadratic_of_axis_curvature hF hAxis hDeck hl hPer hSlope hκ hCurv
  let r := (b.rIn-D)/(4*Real.exp D)
  have hr : 0 < r := div_pos (sub_pos.mpr hdb) (by positivity)
  refine ⟨min a r,lt_min ha hr,fun z θ hz => ?_⟩
  have h₀ := hBound z θ (hz.trans (min_le_left _ _))
  rwa [Y.normalizedBarrierBottom_inner_eq b hs hd hReal hRoom hdb L g hℓ z θ
    (hz.trans (min_le_right _ _))] at h₀

/-- The positive margin can be supplied by the concrete reference
forcing and the small slope and first phase derivative. No
smallness of the second phase derivative enters this axis test. -/
theorem actual_normalized_barrier_quadratic_of_reference_budget
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ)
    {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) (hPer : Periodic l 1)
    {B M a b₁ e : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b₁)
    (ha0 : ∀ θ, |l θ|≤a) (hb0 : ∀ θ, |deriv l θ|≤b₁) :
    let F := Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g
    let G := Y.normalizedBarrierMap hs hd hRoom L g
    let ref := referenceRealLift k δ x.2.2.2.2.re ε η x.2.2.2.1.re
    let κ := ε*η*(2*Real.pi)^2-e-3*M*a-2*B^2*b₁
    ContDiff ℝ 2 F → CriticalBarrierAxis F α →
    (∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit) →
    (∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ) →
    (∀ θ, ‖fderiv ℝ F (0,θ,0)‖ ≤ B) → (∀ θ, ‖sheetSecond F (0,θ,0)‖ ≤ M) →
    (∀ θ, ‖sheetSecond F (0,θ,0)-sheetSecond ref (0,θ,0)‖ ≤ e) →
    0 < κ →
    ∃ r : ℝ, 0 < r ∧ ∀ z θ, |z|≤r →
      κ/4*z^2 ≤ shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0 := by
  dsimp only
  intro hF hAxis hDeck hSlope hB hM hE hκ
  refine Y.actual_normalized_barrier_positive_near_axis b hs hd hReal hRoom hdb L g
    (fun θ => (ha0 θ).trans ha₁) hl hPer hF hAxis hDeck hSlope hκ (fun θ => ?_)
  exact hAxis.bottom_second_lower_of_reference hF hl k δ x.2.2.2.2.re ε η x.2.2.2.1.re θ
    ha ha₁ hb (ha0 θ) (ha0 (θ+α)) (hb0 (θ+α)) (hB θ) (hM θ) (hE θ)

#print axioms normalizedBarrierBottom_inner_eq
#print axioms actual_normalized_barrier_positive_near_axis
#print axioms actual_normalized_barrier_quadratic_of_reference_budget

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
