import NT.DynamicalSystems.BasinCrisis.NewtonFourierCriticalSheets
import NT.DynamicalSystems.BasinCrisis.CommonPhysicalJetBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function MeasureTheory NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- A common height parameter window leaves room for the entire
height band of radius two in the normalized chart. -/
theorem fixed_height_band_room {R : ℝ} (hR : 2 < R) :
    ∃ a > 0, a ≤ 1/4 ∧ ∀ D μc μ : ℝ, 0 ≤ D → D ≤ a → |μc| ≤ D → |μ-μc| ≤ a →
      |μ| ≤ 1 ∧ D+max (Real.exp D*2) |μ-μc| < R := by
  let f (d : ℝ) := d+max (Real.exp d*2) d
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0=2 := by norm_num [f]
  obtain ⟨b,hb,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=0)) (R-2) (sub_pos.mpr hR)
  let a := min (b/2) (1/4)
  have ha : 0 < a := lt_min (half_pos hb) (by norm_num)
  have haa : a ≤ 1/4 := min_le_right _ _
  have haB : dist a 0 < b := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hb)
  have hfa := h haB
  rw [hf0,Real.dist_eq] at hfa
  have hs : f a < R := by linarith only [hfa,le_abs_self (f a-2)]
  refine ⟨a,ha,haa,fun D μc μ _ hD hμc hμ => ⟨?_,?_⟩⟩
  · have hmc : |μc-0| ≤ a := by simpa only [sub_zero] using hμc.trans hD
    have hh := (abs_sub_le μ μc 0).trans (add_le_add hμ hmc)
    rw [sub_zero] at hh
    linarith only [hh,haa]
  · exact (add_le_add hD (max_le_max
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) (by norm_num)) hμ)).trans_lt hs

/-- The small moving barrier and a uniform comparison on a real
height parameter interval, both for an already checked critical sheet. -/
structure FourierMovingBarrierRead
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {k : ℕ} {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν : ℝ}
    (H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν)
    (radius small band : ℝ) where
  slope : ℝ→ℝ
  periodic : Periodic slope 1
  smooth : ContDiff ℝ 2 slope
  equation : let G := H.read.normalizedBarrierMap ht hd H.near_seed L H.sheet.graph
    ∀ θ, movingBarrierMultiplier G θ*slope (θ+α)=slope θ+movingBarrierForcing G θ
  slope_small : ∀ θ, ‖slope θ‖ ≤ small ∧ ‖deriv slope θ‖ ≤ small ∧ ‖deriv (deriv slope) θ‖ ≤ small
  bottom_double_zero : let G := H.read.normalizedBarrierMap ht hd H.near_seed L H.sheet.graph
    ∀ θ, shiftedFeedbackHeight G (movingBarrierGraph slope) 0 θ 0=0 ∧
      HasDerivAt (fun z => shiftedFeedbackHeight G (movingBarrierGraph slope) z θ 0) 0 0
  band_room : ∀ μ, |μ-H.read.criticalHeightParameter| ≤ radius →
    |μ| ≤ 1 ∧ D+max (Real.exp D*2) |μ-H.read.criticalHeightParameter| < H.bump.rIn
  band_jets :
    let T := H.read.normalizedPhysicalChart ht hd H.near_seed L H.sheet.graph
    let T₀ := physicalSheetMap (physicalReferenceFamily k δ ε η)
    ∀ μ, |μ-H.read.criticalHeightParameter| ≤ radius →
      let F := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
      let F₀ := referenceRealLift k δ ν ε η μ
      ∀ p : LiftState, p.2.2 ∈ Icc (-2) 2 → ∀ j : ℕ, j ≤ 3 →
        ‖iteratedFDeriv ℝ j (T-T₀) (barrierFixedInput (μ,ν) p)‖ ≤ band ∧
        ‖iteratedFDeriv ℝ j (F-F₀) p‖ ≤ band

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4100000 in
/-- At one fixed degree, choose arbitrarily small real band-jet
errors and slopes, before opening the Fourier coefficient ball.
The moving barriers are attached to the same critical sheets and
circle parameters that supply the positive-measure angle set. -/
theorem open_fourier_family_with_moving_barriers
    (modes : ι→NewtonFourierMode)
    {δ ε η a W s t w τ K R : ℝ} {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (hb0 : 2 < b0.rIn)
    (hε : 0 < ε) (haW : a < W) (ht₀ : 0 < t) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n)
    (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ lo hi : ℝ, lo < hi →
      ∀ radiusGoal σGoal slopeGoal bandGoal : ℝ,
      0 < radiusGoal → 0 < σGoal → 0 < slopeGoal → 0 < bandGoal →
      ∃ (D w₀ : ℝ) (hd : D < 1), 0 < D ∧ D ≤ radiusGoal ∧ newtonAxisJetFactor 3 t*D ≤ 1/2 ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ radius > 0, ∃ γ > 0, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0 ∈ U ∧ ∀ c ∈ U,
        let A := FourierCoefficientAmbient k δ ε η modes c
        let L := FourierCoefficientLift k δ ε η modes c
        ContDiff ℝ 4 L ∧
        (∀ p, ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σGoal) ∧
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
        (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
        ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
          ∀ ν ∈ V, ∃ α ∈ Ioo lo hi ∩ diophantineAngles γ τ,
            ∃ H : FourierCriticalSheetRead A L k δ ε η α t D w₀ (1/2) bandGoal ht₀ hd b0 ν,
              Nonempty (FourierMovingBarrierRead H radius slopeGoal bandGoal) := by
  obtain ⟨k₀,hk₀,hSheets⟩ :=
    open_fourier_family_with_critical_sheets (δ:=δ) (η:=η) (hw:=hw) modes b0
      hε haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  obtain ⟨r,hr,_,hWidth⟩ := fixed_height_band_room hb0
  refine ⟨k₀,hk₀,fun k hk lo hi hab radiusGoal σGoal slopeGoal bandGoal hRadius hσGoal hSlope hBandGoal => ?_⟩
  obtain ⟨b,hb,hLocal⟩ := actual_common_cubic_barrier_and_band δ ε η b0
    slopeGoal bandGoal hSlope hBandGoal k (hk₀.trans hk)
  let β := min b (1/51)
  have hβ : 0 < β := lt_min hb (by norm_num)
  have hβ₁ : β ≤ b := min_le_left _ _
  have hβ₃ : β ≤ 1/51 := min_le_right _ _
  let J := newtonAxisJetFactor 3 t
  have hJ : 0 < J := zero_lt_one.trans_le (newtonAxisJetFactor_one_le _ _)
  let target := min radiusGoal (min r (β/J))
  have htarget : 0 < target := lt_min hRadius (lt_min hr (div_pos hβ hJ))
  let σ₀ := min σGoal β
  have hσ₀ : 0 < σ₀ := lt_min hσGoal hβ
  have hβW : β ≤ 1 := hβ₃.trans (by norm_num)
  obtain ⟨D,hD,hd,hTarget,_,γ,hγ,U,hU,hU₀,hFamily⟩ :=
    hSheets k hk lo hi hab target σ₀ β (1/2) bandGoal htarget hσ₀ hβ hβW (by norm_num) (by norm_num) hBandGoal
  have hDr : D ≤ r := hTarget.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCost : J*D ≤ β := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp (hTarget.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCost₁ : J*D ≤ 1/2 := hCost.trans (hβ₃.trans (by norm_num))
  refine ⟨D,β,hd,hD,hTarget.trans (min_le_left _ _),hCost₁,hβ,hβW,r,hr,γ,hγ,U,hU,hU₀,fun c hc => ?_⟩
  obtain ⟨hL,hJet,hPhase,hFast,V,hVC,hVpos,hData⟩ := hFamily c hc
  refine ⟨hL,fun p j hj => (hJet p j hj).trans (min_le_left _ _),hPhase,hFast,V,hVC,hVpos,?_⟩
  intro ν hν
  obtain ⟨α,hα,⟨H⟩⟩ := hData ν hν
  refine ⟨α,hα,H,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let L := FourierCoefficientLift k δ ε η modes c
  have hKorbit := H.read.physicalCircle_step_full ht₀ H.is_real H.in_tube H.orbit
    (fun _ _ => (rfl : L _ = physicalReadNewton (A.G (physicalInputNewton _))))
  have hUnit (θ : ℝ) : HasDerivAt
      (fun y : ℝ => (H.read.normalizedBarrierMap ht₀ hd H.near_seed L H.sheet.graph (0,θ,y)).2.2) 1 0 :=
    H.unit_height θ
  obtain ⟨⟨l,hPer,hDiff,hEq,hL0,hL1,hL2,hDouble⟩,hBand⟩ :=
    hLocal H.bump H.inner_radius H.outer_radius H.read ht₀ hd H.is_real H.near_seed
      (hCost.trans hβ₁) H.room R σ₀ β (1/2) L (H.outer_radius.symm ▸ hR)
      ⟨hσ₀.le,(min_le_right _ _).trans hβ₁⟩ ⟨hβ.le,hβ₁⟩ hL.contDiffOn
      (fun p _ j hj => hJet p j hj) (fun p _ => hPhase p) H.sheet H.sheet_periodic H.on_sheet hKorbit hUnit
  have hRoom (μ : ℝ) (hμ : |μ-H.read.criticalHeightParameter| ≤ r) :
      |μ| ≤ 1 ∧ D+max (Real.exp D*2) |μ-H.read.criticalHeightParameter| < H.bump.rIn := by
    rw [H.inner_radius]
    have hμc := (H.read.critical_parameter_seed_error H.near_seed).1
    exact hWidth D H.read.criticalHeightParameter μ hD.le hDr (by simpa only [sub_zero] using hμc) hμ
  refine ⟨⟨l,hPer,hDiff,hEq,fun θ => ⟨hL0 θ,hL1 θ,hL2 θ⟩,hDouble,hRoom,?_⟩⟩
  dsimp only
  intro μ hμ p hp j hj
  obtain ⟨hT,hF⟩ := hBand μ (hRoom μ hμ).1 (hRoom μ hμ).2 p hp j hj
  have hθ : H.read.criticalAngleParameter=ν := H.physical_angle
  refine ⟨?_,?_⟩
  · exact (by simpa only [hθ] using hT : _ ≤ bandGoal/2).trans (by linarith only [hBandGoal])
  · exact hF ν μ (by rw [hθ,sub_self,abs_zero,sub_self,mul_zero,abs_zero,max_self]; positivity)

#print axioms fixed_height_band_room
#print axioms open_fourier_family_with_moving_barriers

end
end CoupledNewtonData
end BasinCrisis
