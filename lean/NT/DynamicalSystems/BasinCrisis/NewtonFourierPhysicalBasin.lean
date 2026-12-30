import NT.DynamicalSystems.BasinCrisis.NewtonFourierCriticalTraps
import NT.DynamicalSystems.BasinCrisis.NewtonFourierLocalFold
import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary
import NT.DynamicalSystems.BasinCrisis.ActualPostcriticalPhysicalCoordinates

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- Critical entry-basin frontier and postcritical low capture in
the original physical coordinates of one checked member. -/
structure FourierPhysicalBasinRead
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν r e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H r e band)
    (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2) (radius : ℝ) : Prop where
  critical_frontier :
    let μc := H.read.criticalHeightParameter
    let G := quotientPhysicalLift (barrierFixedMap (μc,H.read.criticalAngleParameter) (physicalSheetMap L))
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μc
    trapCore G (Q '' movingUpperBand P.slope)∩frontier (Enters G (Q '' movingUpperBand P.slope))=
      Q '' range contact
  postcritical_capture : ∀ μ, H.read.criticalHeightParameter < μ →
    μ-H.read.criticalHeightParameter ≤ radius →
    let Q := quotientPhysicalLift (H.read.normalizedToPhysicalLift ht hd H.near_seed H.sheet.graph μ)
    let G := quotientPhysicalLift (barrierFixedMap (μ,H.read.criticalAngleParameter) (physicalSheetMap L))
    ∀ᵐ p ∂((volume : Measure State).restrict (Q '' physicalWindow (-2) 2)),
      ∃ N : ℕ, ∀ n ≥ N, (G^[n]) p ∈ Q '' lowBand

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4700000 in
/-- The original physical maps from one open Fourier ball have exact
critical frontier contact and an open postcritical height interval
of almost-sure low capture. The laws use actual physical volume,
and the angles are the same positive-measure critical slices. -/
theorem open_fourier_family_with_physical_frontier_and_capture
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
      ∃ (D w₀ : ℝ) (hd : D < 1) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2),
        0 < D ∧ D ≤ radiusGoal ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ radius > 0, ∃ rBand > 0, radius ≤ rBand ∧ ∃ e sBand : ℝ, 0 < e ∧ e ≤ slopeGoal ∧ 0 < sBand ∧ sBand ≤ bandGoal ∧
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
              ∃ P : FourierMovingBarrierRead H rBand e sBand,
                FourierCriticalTrap P ∧ FourierPhysicalBasinRead P hCost radius := by
  obtain ⟨k₁,hk₁,hFamily⟩ := open_fourier_family_with_critical_trapping (δ:=δ) (hw:=hw) modes b0 hb0
    param hεD hDr haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  obtain ⟨rP,k₂,dP,hrP,hrP₁,hdP,hPost⟩ := actual_normalized_postcritical_low_capture_uniform δ param
  obtain ⟨rC,hrC,hrC₁,hFold⟩ := fourier_local_center_fold
  obtain ⟨dC,hdC,hOuterC⟩ := exists_postcritical_outer_margins param hrC hrC₁
  let k₀ := max k₁ k₂
  refine ⟨k₀,hk₁.trans (le_max_left _ _),fun k hk lo hi hab g σGoal lGoal bandGoal hg hσ hl hb => ?_⟩
  let d := min dP dC
  have hd₀ : 0 < d := lt_min hdP hdC
  let cε := max 1 |ε|
  have hcε : 0 < cε := zero_lt_one.trans_le (le_max_left _ _)
  let rCut := d/(4*cε)
  have hrCut : 0 < rCut := div_pos hd₀ (by positivity)
  let g' := min g rCut
  let l' := min lGoal (1/2)
  let b' := min bandGoal (min (d/2) (min (ε/2) 1))
  have hb' : 0 < b' := lt_min hb (lt_min (half_pos hd₀) (lt_min (half_pos param.positive_step) zero_lt_one))
  obtain ⟨D,w₀,hd,hD,hGoal,hCost,hw₀,hw₁,rBand,hrBand,e,sBand,he,he',hBand,hBand',
    γ,hγ,U,hU,hU₀,hSlices⟩ :=
    hFamily k ((le_max_left _ _).trans hk) lo hi hab g' σGoal l' b'
      (lt_min hg hrCut) hσ (lt_min hl (by norm_num)) hb'
  let radius := min rBand rCut
  have hRadius : 0 < radius := lt_min hrBand hrCut
  have hDcut : D ≤ rCut := hGoal.trans (min_le_right _ _)
  have heHalf : e ≤ 1/2 := he'.trans (min_le_right _ _)
  have hbHalf : sBand ≤ d/2 := hBand'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbE : sBand < ε := (hBand'.trans (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_left _ _))).trans_lt (half_lt_self param.positive_step)
  have hbOne : sBand ≤ 1 := hBand'.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hεcap (x : ℝ) (hx : |x| ≤ D+radius) : |ε*x| ≤ d/2 := by
    have hx' : |x| ≤ 2*rCut := by
      have hh := add_le_add hDcut (show radius ≤ rCut from min_le_right _ _)
      linarith only [hh,hx]
    rw [abs_mul]
    calc
      _ ≤ cε*(2*rCut) := mul_le_mul (le_max_right _ _) hx' (abs_nonneg _) hcε.le
      _ = d/2 := by dsimp only [rCut]; field_simp; ring
  refine ⟨D,w₀,hd,hCost,hD,hGoal.trans (min_le_left _ _),hw₀,hw₁,radius,hRadius,rBand,hrBand,min_le_left _ _,
    e,sBand,he,he'.trans (min_le_left _ _),hBand,hBand'.trans (min_le_left _ _),γ,hγ,
    U,hU,hU₀,fun c hc => ?_⟩
  obtain ⟨hL,hJet,hPhase,hFast,V,hVC,hVpos,hData⟩ := hSlices c hc
  refine ⟨hL,hJet,hPhase,hFast,V,hVC,hVpos,fun ν hν => ?_⟩
  obtain ⟨α,hα,H,P,hTrap⟩ := hData ν hν
  refine ⟨α,hα,H,P,hTrap,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let L := FourierCoefficientLift k δ ε η modes c
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let ν' := Y.criticalAngleParameter
  let T := Y.normalizedPhysicalChart ht₀ hd H.near_seed L S.graph
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have hν' : ν'=ν := H.physical_angle
  have hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p)) := fun _ _ => rfl
  have hMuC : |μc| ≤ D := (Y.critical_parameter_seed_error H.near_seed).1
  have hMu (μ : ℝ) (hh : |μ-μc| ≤ radius) : |μ| ≤ D+radius := by
    have h := abs_sub_le μ μc 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add hh hMuC).trans_eq (add_comm _ _))
  have hWin (μ : ℝ) (hh : |μ-μc| ≤ radius) : |μ-μc| ≤ rBand :=
    hh.trans (min_le_left _ _)
  have hμc : |μc-μc| ≤ radius := by rw [sub_self,abs_zero]; exact hRadius.le
  have hKorbit := Y.physicalCircle_step_full ht₀ H.is_real H.in_tube H.orbit hRead
  have hXi (p : PhysicalSheetInput) : L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hFast p
  have hUnit (θ : ℝ) : HasDerivAt (physicalCenterHeight T ν' μc θ) 1 0 := H.unit_height θ
  have h2 (θ z : ℝ) (hz : z ∈ Icc (-2:ℝ) 2) :
      ‖iteratedFDeriv ℝ 2 (T-ref) (physicalCenterInput μc ν' θ z)‖ ≤ sBand := by
    have hh := (P.band_jets μc (hWin μc hμc) (0,θ,z) hz 2 (by norm_num)).1
    simpa only [physicalCenterInput,barrierFixedInput,hν'] using hh
  have h1 (u θ z : ℝ) (hu : |u-μc| ≤ radius) (hz : z ∈ Icc (-2:ℝ) 2) :
      ‖fderiv ℝ T (physicalCenterInput u ν' θ z)-fderiv ℝ ref (physicalCenterInput u ν' θ z)‖ ≤ sBand := by
    have hh := (P.band_value_and_derivative hCost (hWin u hu) (p:=(0,θ,z)) hz).2.1
    simpa only [physicalCenterInput,barrierFixedInput,hν'] using hh
  have hFν (μ : ℝ) (hu : |μ-μc| ≤ radius) (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) :
      let F := Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μ
      ‖F p-referenceRealLift k δ ν' ε η 0 p‖ ≤ d ∧
      ‖fderiv ℝ F p-fderiv ℝ (referenceRealLift k δ ν' ε η 0) p‖ ≤ 1 := by
    obtain ⟨hv,hf⟩ := (P.band_value_and_derivative hCost (hWin μ hu) hp).2.2
    dsimp only
    rw [hν']
    exact ⟨hv.trans ((add_le_add hbHalf (hεcap μ (hMu μ hu))).trans_eq (by ring)),hf.trans hbOne⟩
  have hCouter := hOuterC k δ ν'
    (Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μc)
    (fun p hp => (hFν μc hμc p hp).1.trans (min_le_right _ _))
  have hCinner (θ z : ℝ) (_ : z ∈ Icc lowTop 2) (hz : |z| ≤ rC) :
      (Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μc (0,θ,z)).2.2 ≤ z-((ε-sBand)/2)*z^2 := by
    have hh := ((hFold P hRead hCost hBand.le hbE μc (hWin μc hμc)).2 le_rfl θ z hz).2
    change (Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μc (0,θ,z)).2.2-z ≤
      -(ε-sBand)*(μc-μc)-((ε-sBand)/2)*z^2 at hh
    rw [sub_self,mul_zero,zero_sub] at hh
    linarith only [hh]
  have hCWidth : D+Real.exp D*2 < H.bump.rIn :=
    (add_le_add_right (le_max_left _ _) D).trans_lt (P.band_room μc (hWin μc hμc)).2
  refine ⟨?_,?_⟩
  · exact actual_critical_core_frontier_in_physical_coordinates H.bump Y ht₀ hd H.is_real H.near_seed
      hCost L hL.continuous S H.sheet_periodic hXi hPhase hCWidth H.on_sheet hKorbit hrC hdC
      (half_pos (sub_pos.mpr hbE)) P.periodic P.smooth
      (fun θ => (by simpa only [Real.norm_eq_abs] using (P.slope_small θ).1 : |P.slope θ| ≤ e).trans heHalf)
      hCouter hCinner hTrap.2
  · intro μ hAfter hΔ
    have hm : |μ-μc| ≤ radius := by rwa [abs_of_nonneg (sub_nonneg.mpr hAfter.le)]
    have hW : D+max (Real.exp D*2) (μ-μc) < H.bump.rIn := by
      have hh := (P.band_room μ (hWin μ hm)).2
      rwa [abs_of_nonneg (sub_nonneg.mpr hAfter.le)] at hh
    have hPcap := hPost k ((le_max_right _ _).trans hk) H.bump Y ht₀ hd H.is_real H.near_seed hCost
      L w₀ (1/2) S (H.cutoff_smooth.of_le (by norm_num)) H.sheet_periodic hFast hPhase
      H.on_sheet hKorbit hUnit μ sBand hAfter hBand.le hbE hW
      (fun θ z hz => h2 θ z (abs_le.mp (hz.trans (hrP₁.trans (by norm_num)))))
      (fun θ z u hz hu => h1 u θ z (by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        exact (sub_le_sub_right hu.2 _).trans hΔ)
        (abs_le.mp (hz.trans (hrP₁.trans (by norm_num)))))
      (fun p hp => (hFν μ hm p hp).1.trans (min_le_left _ _))
      (fun p hp => (hFν μ hm p hp).2)
    exact Y.actual_postcritical_capture_in_physical_coordinates ht₀ hd H.is_real H.near_seed hCost
      S.smooth H.sheet_periodic μ L (4*(k:ℤ)+1) hXi hPhase hPcap.2

#print axioms open_fourier_family_with_physical_frontier_and_capture

end
end CoupledNewtonData
end BasinCrisis
