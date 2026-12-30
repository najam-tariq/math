import NT.DynamicalSystems.BasinCrisis.NewtonFourierPrecriticalTrap
import NT.DynamicalSystems.BasinCrisis.ActualMovingUpperPhysicalLaw

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory Real NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- For a fixed physical reference, the only parameter cost on the
frozen band is the constant shift of its zeroth jet. -/
theorem FourierMovingBarrierRead.frozen_reference_jet
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H radius e band)
    (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2)
    {μ : ℝ} (hμ : |μ-H.read.criticalHeightParameter| ≤ radius)
    (ν₀ μ₀ : ℝ) (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ-
      referenceRealLift k δ ν₀ ε η μ₀) p‖ ≤ band+max |ν-ν₀| |ε*(μ₀-μ)| := by
  have hWidth := (P.band_room μ hμ).2
  have hGerm := H.read.frozenNormalizedLift_physicalBand_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η) H.bump ht hd H.is_real H.near_seed
    L H.sheet.graph H.sheet.smooth.continuous μ hWidth p hp
  have hCut := H.read.frozenNormalizedLift_contDiff ht hd H.is_real H.near_seed hCost
    (H.cutoff_smooth.of_le (by norm_num)) H.sheet.smooth μ
  have hF : ContDiffAt ℝ j (H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ) p :=
    ((hCut.of_le (by exact_mod_cast hj)).contDiffAt).congr_of_eventuallyEq hGerm.symm
  exact frozen_reference_jet_error_shift hF (P.band_jets μ hμ p hp j hj).2

/-- Precritical invariance and an ergodic law with a full relative
physical upper basin on the same real height interval. -/
structure FourierPrecriticalPhysicalRead
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν r e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H r e band)
    (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2) (radius : ℝ) : Prop where
  strict_trapping : ∀ μ, μ < H.read.criticalHeightParameter →
    H.read.criticalHeightParameter-μ ≤ radius →
    let f := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
    ∀ x θ y, y ∈ Icc 0 highTop →
      (ε-band-(e+e)*band)*(H.read.criticalHeightParameter-μ) ≤
        shiftedFeedbackHeight f (movingBarrierGraph P.slope) x θ y ∧
      shiftedFeedbackHeight f (movingBarrierGraph P.slope) x θ y ∈ Ioo 0 highTop
  physical_law : ∀ μ, μ < H.read.criticalHeightParameter →
    H.read.criticalHeightParameter-μ ≤ radius →
    let G := quotientPhysicalLift (barrierFixedMap (μ,H.read.criticalAngleParameter) (physicalSheetMap L))
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μ
    ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
      IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆Q '' movingUpperOpen P.slope ∧
      (∃ p : State, p.1=0 ∧ Q p ∈ (m : Measure State).support) ∧
      ∀ᵐ p ∂((volume : Measure State).restrict (Q '' movingUpperBand P.slope)),
        p ∈ forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4600000 in
/-- One open Fourier family has strict precritical trapping and a
physical law with full relative basin, exact critical frontier
contact, and almost-sure postcritical low capture. The angular
interval is chosen around a fixed quarter-sheet reference after
the degree and before the coefficient ball. -/
theorem open_fourier_family_with_physical_transition_bounded_angle
    (modes : ι→NewtonFourierMode)
    {δ ν₀ ε η ρ Dr a W s t w τ K R : ℝ} {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (hb0 : 2 < b0.rIn)
    (param : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν₀ : δ/(8*π) ≤ ν₀) (hν₀' : ν₀ < δ/(4*π))
    (hεD : ε*Dr < 1) (hDr : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z| ≤ Dr)
    (haW : a < W) (ht₀ : 0 < t) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ angleGoal radiusGoal σGoal slopeGoal bandGoal : ℝ,
      0 < angleGoal → 0 < radiusGoal → 0 < σGoal → 0 < slopeGoal → 0 < bandGoal →
      ∃ (D w₀ : ℝ) (hd : D < 1) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2),
        0 < D ∧ D ≤ radiusGoal ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ angular > 0, angular ≤ angleGoal ∧ ∃ radius > 0, ∃ rBand > 0, ∃ e sBand : ℝ,
        0 < e ∧ e ≤ slopeGoal ∧ 0 < sBand ∧ sBand ≤ bandGoal ∧
      ∃ γ > 0, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0 ∈ U ∧ ∀ c ∈ U,
        let A := FourierCoefficientAmbient k δ ε η modes c
        let L := FourierCoefficientLift k δ ε η modes c
        ContDiff ℝ 4 L ∧
        (∀ p, ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σGoal) ∧
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
        (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
        ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
          ∀ ν ∈ V, ∃ α ∈ Ioo (ν₀-angular) (ν₀+angular) ∩ diophantineAngles γ τ,
            ∃ H : FourierCriticalSheetRead A L k δ ε η α t D w₀ (1/2) sBand ht₀ hd b0 ν,
              ∃ P : FourierMovingBarrierRead H rBand e sBand, FourierCriticalTrap P ∧
                FourierPhysicalBasinRead P hCost radius ∧ FourierPrecriticalPhysicalRead P hCost radius := by
  obtain ⟨k₁,hk₁,hFamily⟩ := open_fourier_family_with_physical_frontier_and_capture (δ:=δ) (hw:=hw)
    modes b0 hb0 param hεD hDr haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  obtain ⟨k₂,hLaws⟩ := actual_moving_upper_physical_law_uniform param hδ hδ' hν₀ hν₀' hεD hDr
  obtain ⟨b,hb,hb₁,hBudget⟩ := precritical_moving_budget param hεD
  let k₀ := max k₁ k₂
  refine ⟨k₀,hk₁.trans (le_max_left _ _),fun k hk angleGoal radiusGoal σGoal slopeGoal bandGoal
    hAngleGoal hRadius hσ hSlope hBand => ?_⟩
  obtain ⟨rL,hrL,hLaw⟩ := hLaws k ((le_max_right _ _).trans hk)
  let η₀ := min angleGoal (rL/8)
  have hη : 0 < η₀ := lt_min hAngleGoal (by positivity)
  have hηr : η₀ ≤ rL/8 := min_le_right _ _
  let cε := max 1 |ε|
  have hcε : 0 < cε := zero_lt_one.trans_le (le_max_left _ _)
  let a₀ := min (ρ/4) (rL/(8*cε))
  have ha₀ : 0 < a₀ := lt_min (by positivity [param.positive_window]) (by positivity)
  let g := min radiusGoal (min η₀ a₀)
  let l := min slopeGoal (min b (rL/(8*π)))
  let j := min bandGoal (min b (rL/2))
  have hg : 0 < g := lt_min hRadius (lt_min hη ha₀)
  have hl : 0 < l := lt_min hSlope (lt_min hb (by positivity))
  have hj : 0 < j := lt_min hBand (lt_min hb (half_pos hrL))
  obtain ⟨D,w₀,hd,hCost,hD,hDg,hw₀,hw₁,radius',hR',rBand,hRband,hRB,e,sBand,he,hel,hSb,hSb',
    γ,hγ,U,hU,hUzero,hSlices⟩ :=
    hFamily k ((le_max_left _ _).trans hk) (ν₀-η₀) (ν₀+η₀) (by linarith only [hη])
      g σGoal l j hg hσ hl hj
  let radius := min radius' a₀
  have hradius : 0 < radius := lt_min hR' ha₀
  have hDa : D ≤ a₀ := hDg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRa : radius ≤ a₀ := min_le_right _ _
  have hEb : e ≤ b := hel.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBb : sBand ≤ b := hSb'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEr : 8*π*e ≤ rL := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*π)).mp
      (hel.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBr : sBand ≤ rL/2 := hSb'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hShrink (μ : ℝ) (hx : |μ| ≤ D+radius) : |ε*μ| ≤ rL/4 := by
    have hh : (D+radius)*(8*cε) ≤ 2*rL := by
      have hsum := add_le_add (hDa.trans (min_le_right _ _)) (hRa.trans (min_le_right _ _))
      have hx := (le_div_iff₀ (by positivity : 0 < 8*cε)).mp
        (le_trans hsum (show rL/(8*cε)+rL/(8*cε) ≤ (2*rL)/(8*cε) by rw [←add_div]; ring_nf; exact le_rfl))
      exact hx
    have hp := mul_le_mul (show |ε| ≤ cε from le_max_right _ _) hx (abs_nonneg _) hcε.le
    rw [abs_mul]
    nlinarith only [hh,hp]
  obtain ⟨hPar,hTop,hVert⟩ := hBudget e sBand ⟨he.le,hEb⟩ ⟨hSb.le,hBb⟩
  refine ⟨D,w₀,hd,hCost,hD,hDg.trans (min_le_left _ _),hw₀,hw₁,η₀,hη,min_le_left _ _,radius,hradius,rBand,hRband,
    e,sBand,he,hel.trans (min_le_left _ _),hSb,hSb'.trans (min_le_left _ _),γ,hγ,U,hU,hUzero,fun c hc => ?_⟩
  obtain ⟨hL,hJet,hPhase,hFast,V,hVC,hVpos,hData⟩ := hSlices c hc
  refine ⟨hL,hJet,hPhase,hFast,V,hVC,hVpos,fun ν hν => ?_⟩
  obtain ⟨α,hα,H,P,hTrap,M⟩ := hData ν hν
  refine ⟨α,hα,H,P,hTrap,⟨M.critical_frontier,fun μ hμ hΔ =>
    M.postcritical_capture μ hμ (hΔ.trans (min_le_left _ _))⟩,?_⟩
  let L := FourierCoefficientLift k δ ε η modes c
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  have hXi (p : PhysicalSheetInput) : L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hFast p
  have hMuC : |μc| ≤ D := (Y.critical_parameter_seed_error H.near_seed).1
  have hMu (μ : ℝ) (hh : |μ-μc| ≤ radius) : |μ| ≤ D+radius := by
    have h := abs_sub_le μ μc 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add hh hMuC).trans_eq (add_comm _ _))
  have hBeforeBand (μ : ℝ) (hBefore : μ < μc) (hΔ : μc-μ ≤ radius) :
      |μ-μc| ≤ radius ∧ -ρ ≤ μ := by
    have hμ : |μ-μc| ≤ radius := by rw [abs_of_nonpos (sub_nonpos.mpr hBefore.le),neg_sub]; exact hΔ
    have hMu' := abs_le.mp (hMu μ hμ)
    have hDρ := hDa.trans (show a₀ ≤ ρ/4 from min_le_left _ _)
    have hRρ := hRa.trans (show a₀ ≤ ρ/4 from min_le_left _ _)
    exact ⟨hμ,by linarith only [hMu'.1,hDρ,hRρ,param.positive_window]⟩
  have hStrict (μ : ℝ) (hBefore : μ < μc) (hΔ : μc-μ ≤ radius) :
      let f := Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μ
      ∀ x θ y, y ∈ Icc 0 highTop →
        (ε-sBand-(e+e)*sBand)*(μc-μ) ≤ shiftedFeedbackHeight f (movingBarrierGraph P.slope) x θ y ∧
        shiftedFeedbackHeight f (movingBarrierGraph P.slope) x θ y ∈ Ioo 0 highTop := by
    obtain ⟨_,hLower⟩ := hBeforeBand μ hBefore hΔ
    exact P.strict_precritical_trapping hTrap hCost param hDr hXi
      (hEb.trans (hb₁.trans (by norm_num))) hPar hTop hVert hLower hBefore
      (hΔ.trans ((min_le_left _ _).trans hRB))
  refine ⟨hStrict,fun μ hBefore hΔ => ?_⟩
  obtain ⟨hμ,_⟩ := hBeforeBand μ hBefore hΔ
  have hWin : |μ-μc| ≤ rBand := hμ.trans ((min_le_left _ _).trans hRB)
  have hAngle : |ν-ν₀| ≤ rL/4 := by
    have ha : |α-ν₀| ≤ η₀ := abs_le.mpr ⟨by linarith only [hα.1.1],by linarith only [hα.1.2]⟩
    have hνseed : |ν-α| ≤ D := by
      simpa only [H.physical_angle,Y] using (H.read.critical_parameter_seed_error H.near_seed).2
    have hh := (abs_sub_le ν α ν₀).trans (add_le_add hνseed ha)
    have hDη := hDg.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hh,hDη,hηr]
  have hμref : |ε*(0-μ)| ≤ rL/4 := by
    rw [zero_sub,mul_neg,abs_neg]
    exact hShrink μ (hMu μ hμ)
  have hRef (p : LiftState) (hp : p.2.2 ∈ Icc (-1) (highTop+1)) (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μ-
        referenceRealLift k δ ν₀ ε η 0) p‖ ≤ rL := by
    have hp' : p.2.2 ∈ Icc (-2:ℝ) 2 := ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hp.1,
      hp.2.trans (by norm_num)⟩
    exact (P.frozen_reference_jet hCost hWin ν₀ 0 p hp' n (hn.trans (by norm_num))).trans
      ((add_le_add hBr (max_le hAngle hμref)).trans (by linarith only [hrL]))
  exact hLaw Y ht₀ hd H.is_real H.near_seed hCost L (hL.of_le (by norm_num)) S.graph S.smooth
    H.sheet_periodic hXi hPhase P.slope P.periodic P.smooth e he.le hEr
    (fun t => (P.slope_small t).1) (fun t => (P.slope_small t).2.1) (fun t => (P.slope_small t).2.2)
    μ hRef (fun x θ y hy => (hStrict μ hBefore hΔ x θ y hy).2)

set_option maxHeartbeats 4600000 in
/-- One open Fourier family has strict precritical trapping and a
physical law with full relative basin, exact critical frontier
contact, and almost-sure postcritical low capture. The angular
interval is chosen around a fixed quarter-sheet reference after
the degree and before the coefficient ball. -/
theorem open_fourier_family_with_physical_transition
    (modes : ι→NewtonFourierMode)
    {δ ν₀ ε η ρ Dr a W s t w τ K R : ℝ} {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (hb0 : 2 < b0.rIn)
    (param : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν₀ : δ/(8*π) ≤ ν₀) (hν₀' : ν₀ < δ/(4*π))
    (hεD : ε*Dr < 1) (hDr : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z| ≤ Dr)
    (haW : a < W) (ht₀ : 0 < t) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ radiusGoal σGoal slopeGoal bandGoal : ℝ,
      0 < radiusGoal → 0 < σGoal → 0 < slopeGoal → 0 < bandGoal →
      ∃ (D w₀ : ℝ) (hd : D < 1) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2),
        0 < D ∧ D ≤ radiusGoal ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ angular > 0, ∃ radius > 0, ∃ rBand > 0, ∃ e sBand : ℝ,
        0 < e ∧ e ≤ slopeGoal ∧ 0 < sBand ∧ sBand ≤ bandGoal ∧
      ∃ γ > 0, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0 ∈ U ∧ ∀ c ∈ U,
        let A := FourierCoefficientAmbient k δ ε η modes c
        let L := FourierCoefficientLift k δ ε η modes c
        ContDiff ℝ 4 L ∧
        (∀ p, ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σGoal) ∧
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
        (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
        ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
          ∀ ν ∈ V, ∃ α ∈ Ioo (ν₀-angular) (ν₀+angular) ∩ diophantineAngles γ τ,
            ∃ H : FourierCriticalSheetRead A L k δ ε η α t D w₀ (1/2) sBand ht₀ hd b0 ν,
              ∃ P : FourierMovingBarrierRead H rBand e sBand, FourierCriticalTrap P ∧
                FourierPhysicalBasinRead P hCost radius ∧ FourierPrecriticalPhysicalRead P hCost radius := by
  obtain ⟨k₀,hk₀,h⟩ :=
    open_fourier_family_with_physical_transition_bounded_angle (hw:=hw) modes b0 hb0 param hδ hδ' hν₀ hν₀'
      hεD hDr haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  refine ⟨k₀,hk₀,fun k hk radiusGoal σGoal slopeGoal bandGoal hRadius hσ hSlope hBand => ?_⟩
  obtain ⟨D,w₀,hd,hCost,hD,hDg,hw₀,hw₁,angular,hAngular,_,radius,hRadius',h⟩ :=
    h k hk 1 radiusGoal σGoal slopeGoal bandGoal zero_lt_one hRadius hσ hSlope hBand
  exact ⟨D,w₀,hd,hCost,hD,hDg,hw₀,hw₁,angular,hAngular,radius,hRadius',h⟩

#print axioms FourierMovingBarrierRead.frozen_reference_jet
#print axioms open_fourier_family_with_physical_transition
#print axioms open_fourier_family_with_physical_transition_bounded_angle

end
end CoupledNewtonData
end BasinCrisis
