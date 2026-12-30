import NT.DynamicalSystems.BasinCrisis.NewtonFourierPhysicalBasin
import NT.DynamicalSystems.BasinCrisis.ActualPrecriticalFullLift

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- The strict precritical margins hold with a single small
slope and jet allowance. -/
theorem precritical_moving_budget {ε η ρ Dr : ℝ} (param : GoodParameters ε η ρ)
    (hεD : ε*Dr < 1) :
    ∃ b > 0, b ≤ 1/4 ∧ ∀ a e : ℝ, a ∈ Icc 0 b → e ∈ Icc 0 b →
      e+(a+a)*e < ε ∧ e+(2+ε*Dr)*a < ε*(radial highTop-2*η-ρ) ∧ e+(a+a)*e < 1-ε*Dr := by
  let m := ε*(radial highTop-2*η-ρ)
  have hm : 0 < m := mul_pos param.positive_step (by linarith only [param.high_inward])
  let b := min (1/4) (min (ε/8) (min (m/8) ((1-ε*Dr)/8)))
  have hb : 0 < b := lt_min (by norm_num) (lt_min
    (div_pos param.positive_step (by norm_num)) (lt_min (div_pos hm (by norm_num))
      (div_pos (sub_pos.mpr hεD) (by norm_num))))
  have hb₁ : b ≤ 1/4 := min_le_left _ _
  have hb₂ : b ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ m/8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb₄ : b ≤ (1-ε*Dr)/8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨b,hb,hb₁,fun a e ha he => ?_⟩
  have hsmall : e+(a+a)*e ≤ 3*b := by
    calc
      _ ≤ e+2*e := add_le_add_right (mul_le_mul_of_nonneg_right
        (by linarith only [ha.2,hb₁]) he.1) e
      _ ≤ 3*b := by linarith only [he.2]
  have htop : e+(2+ε*Dr)*a ≤ 4*b := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hεD] : 2+ε*Dr ≤ 3) ha.1
    linarith only [h,ha.2,he.2]
  exact ⟨by linarith only [hsmall,hb₂,param.positive_step],
    by change _ < m; linarith only [htop,hb₃,hm],
    by linarith only [hsmall,hb₄,hεD]⟩

set_option maxHeartbeats 2200000 in
/-- For the same barrier that traps at criticality, decreasing
the height parameter gives strict trapping on the full real lift. -/
theorem FourierMovingBarrierRead.strict_precritical_trapping
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η ρ Dr α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H radius e band) (hCrit : FourierCriticalTrap P)
    (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2)
    (param : GoodParameters ε η ρ) (hDr : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z| ≤ Dr)
    (hX : ∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0))
    (he : e ≤ 1) (hPar : band+(e+e)*band < ε)
    (hTop : band+(2+ε*Dr)*e < ε*(radial highTop-2*η-ρ))
    (hVert : band+(e+e)*band < 1-ε*Dr)
    {μ : ℝ} (hμ : -ρ ≤ μ) (hBefore : μ < H.read.criticalHeightParameter)
    (hWidth : H.read.criticalHeightParameter-μ ≤ radius) :
    let F := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
    ∀ x θ y, y ∈ Icc 0 highTop →
      (ε-band-(e+e)*band)*(H.read.criticalHeightParameter-μ) ≤
        shiftedFeedbackHeight F (movingBarrierGraph P.slope) x θ y ∧
      shiftedFeedbackHeight F (movingBarrierGraph P.slope) x θ y ∈ Ioo 0 highTop := by
  dsimp only
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let ν' := Y.criticalAngleParameter
  let T := Y.normalizedPhysicalChart ht hd H.near_seed L S.graph
  let l := P.slope
  have hν' : ν'=ν := H.physical_angle
  have hL0 (θ : ℝ) : |l θ| ≤ e := by simpa only [Real.norm_eq_abs] using (P.slope_small θ).1
  have hL1 (θ : ℝ) : |deriv l θ| ≤ e := by simpa only [Real.norm_eq_abs] using (P.slope_small θ).2.1
  have hRad (u : ℝ) (hu : u ∈ Icc μ μc) : |u-μc| ≤ radius := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith only [hWidth,hu.1]
  have hBounds := (P.band_room μ (hRad μ ⟨le_rfl,hBefore.le⟩)).2
  have hIn : D+max (Real.exp D*(highTop+e)) (μc-μ) < H.bump.rIn := by
    rw [abs_of_nonpos (sub_nonpos.mpr hBefore.le),neg_sub] at hBounds
    refine lt_of_le_of_lt ?_ hBounds
    exact add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left
      (by change (1/4:ℝ)+e ≤ 2; linarith only [he]) (Real.exp_nonneg D)) le_rfl) D
  have hp (x θ y : ℝ) (hy : y ∈ Icc 0 highTop) :
      (barrierUnshift (movingBarrierGraph l) (x,θ,y)).2.2 ∈ Icc (-2:ℝ) 2 := by
    have hL : |movingBarrierGraph l (x,θ)| ≤ e := by
      rw [movingBarrierGraph,abs_mul]
      exact (mul_le_mul_of_nonneg_right (movingBarrierProfile_abs_global x) (abs_nonneg _)).trans
        ((one_mul _).le.trans (hL0 θ))
    change y+movingBarrierGraph l (x,θ) ∈ Icc (-2:ℝ) 2
    have hy' : y ≤ 1/4 := hy.2
    exact ⟨by linarith only [hy.1,(abs_le.mp hL).1,he],
      by linarith only [hy', (abs_le.mp hL).2,he]⟩
  have hNear0 (x θ y : ℝ) (_ : |x| ≤ 1/2) (hy : y ∈ Icc 0 highTop) :
      let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν' x θ y
      ‖T p-physicalSheetMap (physicalReferenceFamily k δ ε η) p‖ ≤ band := by
    have hh := (P.band_value_and_derivative hCost (hRad μ ⟨le_rfl,hBefore.le⟩) (hp x θ y hy)).1
    simpa only [shiftedPhysicalInput,barrierFixedInput,barrierUnshift,hν'] using hh
  have hNear1 (u x θ y : ℝ) (hu : u ∈ Icc μ μc) (_ : |x| ≤ 1/2) (hy : y ∈ Icc 0 highTop) :
      let p := shiftedPhysicalInput (movingBarrierGraph l) u ν' x θ y
      ‖fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖ ≤ band := by
    have hh := (P.band_value_and_derivative hCost (hRad u hu) (hp x θ y hy)).2.1
    simpa only [shiftedPhysicalInput,barrierFixedInput,barrierUnshift,hν'] using hh
  have hCrit0 (x θ : ℝ) (_ : |x| ≤ 1/2) :
      0 ≤ shiftedPhysicalHeight T (movingBarrierGraph l) μc ν' x θ 0 :=
    (hCrit.2 x θ 0 (by constructor <;> norm_num)).1.1
  have hFund := actual_normalized_strict_precritical H.bump Y ht hd H.is_real H.near_seed hCost
    L S (H.cutoff_smooth.of_le (by norm_num)) param hμ hBefore hDr
    (P.smooth.differentiable (by norm_num)) hL0 hL1 he hIn hPar hTop hVert hCrit0 hNear0 hNear1
  exact normalized_precritical_margin_all_horizontal_lifts Y ht hd H.near_seed L S.graph
    (4*(k:ℤ)+1) hX l μ ν' ((ε-band-(e+e)*band)*(μc-μ)) highTop hFund

#print axioms precritical_moving_budget
#print axioms FourierMovingBarrierRead.strict_precritical_trapping

end
end CoupledNewtonData
end BasinCrisis
