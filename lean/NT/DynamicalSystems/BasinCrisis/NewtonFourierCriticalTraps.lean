import NT.DynamicalSystems.BasinCrisis.NewtonFourierMovingBarriers
import NT.DynamicalSystems.BasinCrisis.ActualNormalizedFullLiftTrapping
import NT.DynamicalSystems.BasinCrisis.MovingUpperPhysicalLaw
import NT.DynamicalSystems.BasinCrisis.FrozenReferenceParameters

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

private theorem movingBarrier_band_point {l : ℝ→ℝ} {b : ℝ}
    (hb : b ≤ 1/4) (hl : ∀ θ, |l θ| ≤ b) (x θ w : ℝ) (hw : w ∈ Icc 0 highTop) :
    (barrierUnshift (movingBarrierGraph l) (x,θ,w)).2.2 ∈ Icc (-2:ℝ) 2 := by
  have hL : |movingBarrierProfile x*l θ| ≤ b := by
    rw [abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (movingBarrierProfile_abs_global x) (abs_nonneg _)).trans
      ((mul_one _).le.trans (hl θ))
  change w+movingBarrierProfile x*l θ ∈ Icc (-2:ℝ) 2
  obtain ⟨hlo,hhi⟩ := abs_le.mp hL
  constructor
  · linarith only [hw.1,hlo,hb]
  · have hw' : w ≤ 1/4 := hw.2
    linarith only [hw',hhi,hb]

/-- Exact trapping and the bottom equality for the normalized lift
on every horizontal representative. -/
def FourierCriticalTrap {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {k : ℕ} {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    {a e band : ℝ} (P : FourierMovingBarrierRead H a e band) : Prop :=
  let G := shiftedFeedbackHeight (H.read.normalizedBarrierMap ht hd H.near_seed L H.sheet.graph)
    (movingBarrierGraph P.slope)
  (∃ q > 0, ∀ x θ, |x| ≤ 1/2 → q*x^2 ≤ G x θ 0) ∧
  ∀ x θ y, y ∈ Icc 0 highTop →
    G x θ y ∈ Ico 0 highTop ∧ (G x θ y=0 ↔ (∃ j : ℤ, x=(j:ℝ)) ∧ y=0)

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4300000 in
/-- Critical trapping holds for these same open coefficient slices,
with exact lower-edge contact on all lifted horizontal copies.
The trapping error is chosen before the coefficient ball. -/
theorem open_fourier_family_with_critical_trapping
    (modes : ι→NewtonFourierMode)
    {δ ε η ρ Dr a W s t w τ K R : ℝ} {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (hb0 : 2 < b0.rIn)
    (param : GoodParameters ε η ρ) (hεD : ε*Dr < 1)
    (hDr : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z| ≤ Dr)
 (haW : a < W) (ht₀ : 0 < t) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n)
    (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ lo hi : ℝ, lo < hi →
      ∀ radiusGoal σGoal slopeGoal bandGoal : ℝ,
      0 < radiusGoal → 0 < σGoal → 0 < slopeGoal → 0 < bandGoal →
      ∃ (D w₀ : ℝ) (hd : D < 1), 0 < D ∧ D ≤ radiusGoal ∧ newtonAxisJetFactor 3 t*D ≤ 1/2 ∧
        0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ radius > 0, ∃ e sBand : ℝ, 0 < e ∧ e ≤ slopeGoal ∧ 0 < sBand ∧ sBand ≤ bandGoal ∧
      ∃ γ > 0, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0 ∈ U ∧ ∀ c ∈ U,
        let A := FourierCoefficientAmbient k δ ε η modes c
        let L := FourierCoefficientLift k δ ε η modes c
        ContDiff ℝ 4 L ∧
        (∀ p, ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σGoal) ∧
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
        (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
        ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
          ∀ ν ∈ V, ∃ α ∈ Ioo lo hi ∩ diophantineAngles γ τ,
            ∃ H : FourierCriticalSheetRead A L k δ ε η α t D w₀ (1/2) sBand ht₀ hd b0 ν,
              ∃ P : FourierMovingBarrierRead H radius e sBand, FourierCriticalTrap P := by
  obtain ⟨k₀,hk₀,hBarriers⟩ :=
    open_fourier_family_with_moving_barriers (δ:=δ) (η:=η) (hw:=hw) modes b0 hb0
      param.positive_step haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  obtain ⟨Bref,hBref,hRefJets⟩ := reference_frozen_positive_three_jets δ 0 ε η
  refine ⟨k₀,hk₀,fun k hk lo hi hab radiusGoal σGoal slopeGoal bandGoal hRadius hσGoal hSlope hBandGoal => ?_⟩
  let B := max Bref (4*(k:ℝ)+1)
  have hB : 1 ≤ B := hBref.trans (le_max_left _ _)
  have hB₀ : 0 ≤ B+1 := by linarith only [hB]
  obtain ⟨r,e₀,hr,hr₁,he₀,hRobust⟩ :=
    actual_normalized_critical_trapping_uniform (k:=k) (δ:=δ) param hεD
      (B:=B+1) (M:=B+1) (c:=1) (K:=1) hB₀ hB₀ zero_le_one zero_le_one hDr
  let e := min e₀ (min slopeGoal (1/4))
  have he : 0 < e := lt_min he₀ (lt_min hSlope (by norm_num))
  have he₁ : e ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let sBand := min bandGoal (e/2)
  have hsBand : 0 < sBand := lt_min hBandGoal (half_pos he)
  let cε := max 1 |ε|
  have hcε : 1 ≤ cε := le_max_left _ _
  let goal := min radiusGoal (e/(2*cε))
  have hGoal : 0 < goal := lt_min hRadius (div_pos he (by linarith only [hcε]))
  obtain ⟨D,w₀,hd,hD,hDgoal,hCost,hw₀,hw₁,radius,hradius,γ,hγ,U,hU,hU0,hFamily⟩ :=
    hBarriers k hk lo hi hab goal σGoal e sBand hGoal hσGoal he hsBand
  have hεcost : |ε| * D ≤ e/2 := by
    have hBcost : D*(2*cε) ≤ e := (le_div_iff₀ (by linarith only [hcε] : 0 < 2*cε)).mp
      (hDgoal.trans (min_le_right _ _))
    have hh := mul_le_mul_of_nonneg_right (show |ε| ≤ cε from le_max_right _ _) hD.le
    nlinarith only [hBcost,hh]
  refine ⟨D,w₀,hd,hD,hDgoal.trans (min_le_left _ _),hCost,hw₀,hw₁,radius,hradius,
    e,sBand,he,(min_le_right _ _).trans (min_le_left _ _),hsBand,min_le_left _ _,γ,hγ,U,hU,hU0,fun c hc => ?_⟩
  obtain ⟨hL,hJet,hPhase,hFast,V,hVc,hVpos,hData⟩ := hFamily c hc
  refine ⟨hL,hJet,hPhase,hFast,V,hVc,hVpos,fun ν hν => ?_⟩
  obtain ⟨α,hα,H,⟨P⟩⟩ := hData ν hν
  refine ⟨α,hα,H,P,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let L := FourierCoefficientLift k δ ε η modes c
  let Y := H.read
  let S := H.sheet
  let l := P.slope
  let μc := Y.criticalHeightParameter
  let G := Y.normalizedBarrierMap ht₀ hd H.near_seed L S.graph
  let F := Y.normalizedBarrierMap ht₀ hd H.near_seed (physicalSlabLocalLift k δ ε η H.bump L) S.graph
  let ref := referenceRealLift k δ ν ε η 0
  have hRefC : ContDiff ℝ 3 ref := by
    unfold ref
    rw [←barrierFixedMap_literal_reference k δ ε η (0,ν)]
    exact barrierFixedMap_contDiff _ (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 3))
  have hF₃ : ContDiff ℝ 3 F :=
    Y.normalizedBarrierMap_contDiff ht₀ hd H.is_real H.near_seed hCost
      (H.cutoff_smooth.of_le (by norm_num)) S.smooth
  have hμ0 : |μc-Y.criticalHeightParameter| ≤ radius := by
    dsimp only [μc]; rw [sub_self,abs_zero]; exact hradius.le
  have hWidth := (P.band_room μc hμ0).2
  have hGerm (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) : F =ᶠ[𝓝 p] G :=
    Y.frozenNormalizedLift_physicalBand_germ H.bump ht₀ hd H.is_real H.near_seed L S.graph
      S.smooth.continuous μc hWidth p hp
  have hAt (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) (j : ℕ) (hj : j ≤ 3) :
      ContDiffAt ℝ j G p :=
    ((hF₃.of_le (by exact_mod_cast hj)).contDiffAt).congr_of_eventuallyEq (hGerm p hp).symm
  have hParam : |μc| ≤ D := (Y.critical_parameter_seed_error H.near_seed).1
  have hJets (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j (G-ref) p‖ ≤ e := by
    have h := (P.band_jets μc hμ0 p hp j hj).2
    have hB' := frozen_reference_jet_error_shift (ν₀:=ν) (μ₀:=0) (hAt p hp j hj) h
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),zero_sub,abs_mul,abs_neg] at hB'
    exact hB'.trans ((add_le_add (min_le_right _ _) ((mul_le_mul_of_nonneg_left hParam (abs_nonneg _)).trans hεcost)).trans_eq (by ring))
  have hRef₁ (p : LiftState) : ‖fderiv ℝ ref p‖ ≤ B := by
    rw [←norm_iteratedFDeriv_one]
    unfold ref
    rw [reference_frozen_parameter_positive_jet_eq k δ ν 0 ε η 0 0 p (j:=1) le_rfl]
    exact hRefJets k 0 p 1 le_rfl (by norm_num)
  have hRef₂ (p : LiftState) : ‖sheetSecond ref p‖ ≤ B := by
    change ‖fderiv ℝ (fderiv ℝ ref) p‖ ≤ B
    rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    unfold ref
    rw [reference_frozen_parameter_positive_jet_eq k δ ν 0 ε η 0 0 p (j:=2) (by norm_num)]
    exact hRefJets k 0 p 2 (by norm_num) (by norm_num)
  have hFirst (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) :
      ‖fderiv ℝ G p-fderiv ℝ ref p‖ ≤ e := by
    have hh := hJets p hp 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one,fderiv_sub ((hAt p hp 1 (by norm_num)).differentiableAt_one)
      (hRefC.differentiable (by norm_num) _)] at hh
  have hSecond (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) :
      ‖sheetSecond G p-sheetSecond ref p‖ ≤ e := by
    have hh := hJets p hp 2 (by norm_num)
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
    change ‖sheetSecond (G-ref) p‖ ≤ e at hh
    have hS₁ : sheetSecond (F-ref) p=sheetSecond (G-ref) p :=
      ((hGerm p hp).sub (EventuallyEq.rfl (f:=ref))).fderiv.fderiv_eq
    have hS₂ : sheetSecond F p=sheetSecond G p := (hGerm p hp).fderiv.fderiv_eq
    rw [←hS₁,chart_second_sub (hF₃.of_le (by norm_num)) (hRefC.of_le (by norm_num)),
      hS₂] at hh
    exact hh
  have hh₀ : (0:ℝ) ∈ Icc 0 highTop := by constructor <;> norm_num
  have hSlope' (θ : ℝ) : |l θ| ≤ e := by simpa only [Real.norm_eq_abs] using (P.slope_small θ).1
  have hPt (x θ y : ℝ) (hy : y ∈ Icc 0 highTop) :
      (barrierUnshift (movingBarrierGraph l) (x,θ,y)).2.2 ∈ Icc (-2:ℝ) 2 :=
    movingBarrier_band_point he₁ hSlope' x θ y hy
  have hBottom (θ x : ℝ) : (movingBarrierBottomInput l θ x).2.2 ∈ Icc (-2:ℝ) 2 := by
    simpa only [barrierUnshift,movingBarrierGraph,movingBarrierBottomInput,zero_add] using hPt x θ 0 hh₀
  have hWidth' : D+Real.exp D*(highTop+1*e) < H.bump.rIn := by
    refine lt_of_le_of_lt ?_ hWidth
    apply add_le_add_right
    apply le_max_of_le_left
    exact mul_le_mul_of_nonneg_left (by change (1/4:ℝ)+1*e ≤ 2; linarith only [he₁]) (Real.exp_nonneg _)
  have hKorbit := Y.physicalCircle_step_full ht₀ H.is_real H.in_tube H.orbit
    (fun _ _ => (rfl : L _ = physicalReadNewton (A.G (physicalInputNewton _))))
  have hTrap := hRobust H.bump Y ht₀ hd H.is_real H.near_seed H.room hCost L S
    (H.cutoff_smooth.of_le (by norm_num)) H.on_sheet hKorbit H.unit_height
    (l:=l) P.smooth P.equation (e:=e) ⟨he.le,min_le_left _ _⟩ hWidth'
  have hL0 (θ : ℝ) : |l θ| ≤ 1*e := by rw [one_mul]; exact hSlope' θ
  have hL1 (θ : ℝ) : |deriv l θ| ≤ 1*e := by simpa only [one_mul,Real.norm_eq_abs] using (P.slope_small θ).2.1
  have hL2 (θ : ℝ) : |deriv (deriv l) θ| ≤ 1 :=
    (by simpa only [Real.norm_eq_abs] using (P.slope_small θ).2.2 : |deriv (deriv l) θ| ≤ e).trans
      (he₁.trans (by norm_num))
  have hν' : H.state.2.2.2.2.re=ν := H.physical_angle
  have hBottom₁ (θ z : ℝ) (_ : |z| ≤ r) : ‖fderiv ℝ G (movingBarrierBottomInput l θ z)‖ ≤ B+1 := by
    let p := movingBarrierBottomInput l θ z
    have hN : ‖fderiv ℝ G p‖ ≤ ‖fderiv ℝ G p-fderiv ℝ ref p‖+‖fderiv ℝ ref p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ G p-fderiv ℝ ref p) (fderiv ℝ ref p)
    exact hN.trans ((add_le_add (hFirst p (hBottom θ z)) (hRef₁ p)).trans (by linarith only [he₁]))
  have hBottom₂ (θ z : ℝ) (_ : |z| ≤ r) : ‖sheetSecond G (movingBarrierBottomInput l θ z)‖ ≤ B+1 := by
    let p := movingBarrierBottomInput l θ z
    have hN : ‖sheetSecond G p‖ ≤ ‖sheetSecond G p-sheetSecond ref p‖+‖sheetSecond ref p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (sheetSecond G p-sheetSecond ref p) (sheetSecond ref p)
    exact hN.trans ((add_le_add (hSecond p (hBottom θ z)) (hRef₂ p)).trans (by linarith only [he₁]))
  have hDone := hTrap hL0 hL1 hL2 hBottom₁ hBottom₂
    (fun θ z _ => by simpa only [hν'] using hSecond _ (hBottom θ z))
    (fun x θ y _ hy => by
      have hh := hJets _ (hPt x θ y hy) 0 (by norm_num)
      simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply,hν'] using hh)
    (fun x θ y _ hy => by simpa only [hν'] using hFirst _ (hPt x θ y hy))
  refine ⟨hDone.1,?_⟩
  apply normalizedBarrierMap_trapping_all_horizontal_lifts Y ht₀ hd H.near_seed L S.graph
    (4*(k:ℤ)+1) _ l hDone.2
  intro p
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hFast p

#print axioms open_fourier_family_with_critical_trapping

end
end CoupledNewtonData
end BasinCrisis
