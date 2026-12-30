import NT.DynamicalSystems.BasinCrisis.NewtonFourierApproachingSupports
import NT.DynamicalSystems.BasinCrisis.CriticalLawContact
import NT.DynamicalSystems.BasinCrisis.MovingCoreFixedPoint

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory Real NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

private theorem fixed_band_uniform_near {G R : LiftState→LiftState} (hG : ContDiff ℝ 2 G)
    (hR : ContDiff ℝ 2 R) {lo hi d : ℝ}
    (h : ∀ p : LiftState, p.2.2 ∈ Icc lo hi → ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (G-R) p‖ ≤ d) :
    UniformLiftJetNear G R lo hi d := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using h p hp 0 (by norm_num)
  · intro p hp
    have hh := h p hp 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one, fderiv_sub (hG.differentiable (by norm_num) _)
      (hR.differentiable (by norm_num) _)] at hh
  · intro p hp
    have hh := h p hp 2 le_rfl
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
    change ‖sheetSecond (G-R) p‖ ≤ d at hh
    rwa [chart_second_sub hG hR] at hh

/-- The critical physical law itself reaches the aperiodic
contact, and the upper core has no irrational rotation factor. -/
structure FourierCriticalSupportRead
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν r e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H r e band)
    (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2) (cap : ℝ) : Prop where
  law :
    let μc := H.read.criticalHeightParameter
    let G := quotientPhysicalLift (barrierFixedMap (μc,H.read.criticalAngleParameter) (physicalSheetMap L))
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μc
    ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
      IsCompact (m : Measure State).support ∧ Q '' range contact⊆(m : Measure State).support ∧
      (m : Measure State).support⊆Q '' movingUpperBand P.slope ∧
      PhysicalRecurrentExpandingOrbit
        (barrierFixedMap (μc,H.read.criticalAngleParameter) (physicalSheetMap L)) (m : Measure State).support ∧
      ∀ᵐ p ∂((volume : Measure State).restrict (Q '' movingUpperBand P.slope)),
        p ∈ forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support
  aperiodic :
    let μc := H.read.criticalHeightParameter
    let G := quotientPhysicalLift (barrierFixedMap (μc,H.read.criticalAngleParameter) (physicalSheetMap L))
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μc
    ∀ θ : Circle, ∀ n : ℕ, 0 < n → (G^[n]) (Q (contact θ))≠Q (contact θ)
  no_factor :
    let μc := H.read.criticalHeightParameter
    let G := quotientPhysicalLift (barrierFixedMap (μc,H.read.criticalAngleParameter) (physicalSheetMap L))
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μc
    ∀ β : ℝ, Irrational β → ∀ f : State→Circle,
      ¬∀ p ∈ trapCore G (Q '' movingUpperBand P.slope), f (G p)=f p+(β:Circle)
  precritical_support_approach :
    FourierPrecriticalSupportApproach P hCost cap

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4900000 in
/-- The same open coefficient family also has a critical physical
law supported on the closed upper band and containing every phase
of the aperiodic contact circle. A continued interior fixed point
rules out a global irrational rotation factor on that critical core. -/
theorem open_fourier_family_with_critical_physical_support
    (modes : ι→NewtonFourierMode)
    {δ ν₀ ε η ρ Dr a W s t w τ K R : ℝ} {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) (hb0 : 2 < b0.rIn)
    (param : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν₀ : δ/(8*π) ≤ ν₀) (hν₀' : ν₀ < δ/(4*π))
    (hεD : ε*Dr < 1) (hDr : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z| ≤ Dr)
    (haW : a < W) (ht₀ : 0 < t) (ht : t < s) (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ radiusGoal σGoal slopeGoal bandGoal : ℝ,
      0 < radiusGoal → 0 < σGoal → 0 < slopeGoal → 0 < bandGoal →
      ∃ (D w₀ : ℝ) (hd : D < 1) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2),
        0 < D ∧ D ≤ radiusGoal ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∃ angular > 0, ∃ radius > 0, ∃ rBand > 0, ∃ cap > 0, ∃ e sBand : ℝ,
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
                FourierPhysicalBasinRead P hCost radius ∧ FourierPrecriticalPhysicalRead P hCost radius ∧
                FourierCriticalSupportRead P hCost cap := by
  obtain ⟨k₁,hk₁,hFamily⟩ := open_fourier_family_with_physical_transition_bounded_angle (hw:=hw)
    modes b0 hb0 param hδ hδ' hν₀ hν₀' hεD hDr haW ht₀ ht hsw hOuter hτ hn hK hGap hR
  obtain ⟨k₂,hLaw⟩ := fixed_reference_moving_upper_physical_law_closed param hδ hδ' hν₀ hν₀' hεD hDr
  obtain ⟨rC,hrC,hrC₁,hFold⟩ := fourier_local_center_fold
  obtain ⟨d,hd₀,hOuterC⟩ := exists_postcritical_outer_margins param hrC hrC₁
  have hνpos : 0 < ν₀ := (div_pos hδ (by positivity)).trans_le hν₀
  let k₀ := max k₁ k₂
  refine ⟨k₀,hk₁.trans (le_max_left _ _),fun k hk g σGoal lGoal bGoal hg hσ hl hb => ?_⟩
  have hk₁' : 1 ≤ k := (hk₁.trans (le_max_left _ _)).trans hk
  obtain ⟨rLaw,hrLaw,hLaw'⟩ := hLaw k ((le_max_right _ _).trans hk)
  obtain ⟨u,hu,rFix,hrFix,hFix⟩ := moving_upper_core_no_irrational_factor_near_reference
    param hδ hδ' hνpos hν₀' hεD hDr (μ:=0) le_rfl
    (by simpa only [abs_zero] using param.positive_window.le) (zero_lt_one.trans_le hk₁')
  let j := min rLaw (min rFix d)
  have hj : 0 < j := lt_min hrLaw (lt_min hrFix hd₀)
  have hjL : j ≤ rLaw := min_le_left _ _
  have hjF : j ≤ rFix := (min_le_right _ _).trans (min_le_left _ _)
  have hjd : j ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  let cε := max 1 |ε|
  have hcε : 1 ≤ cε := le_max_left _ _
  let g' := min g (j/(8*cε))
  let e' := min lGoal (min u (rLaw/(8*π)))
  let b' := min bGoal (min (j/2) (ε/2))
  have hg' : 0 < g' := lt_min hg (div_pos hj (by linarith only [hcε]))
  have he' : 0 < e' := lt_min hl (lt_min hu (by positivity))
  have hb' : 0 < b' := lt_min hb (lt_min (half_pos hj) (half_pos param.positive_step))
  obtain ⟨D,w₀,hd,hCost,hD,hDg,hw₀,hw₁,angular,hAngular,hAng,radius,hRadius,rBand,hRBand,
    e,sBand,he,he₀,hB,hb₀,γ,hγ,U,hU,hUzero,hSlices⟩ :=
    hFamily k ((le_max_left _ _).trans hk) (j/8) g' σGoal e' b' (by positivity) hg' hσ he' hb'
  have hEr : 8*π*e ≤ rLaw := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*π)).mp
      (he₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hEu : e ≤ u := he₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBandε : sBand < ε := (hb₀.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
    (half_lt_self param.positive_step)
  have hBandj : sBand ≤ j/2 := hb₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDj : D ≤ j/(8*cε) := hDg.trans (min_le_right _ _)
  have hDj' : D ≤ j/8 := by
    have h := (le_div_iff₀ (by linarith only [hcε] : 0 < 8*cε)).mp hDj
    have hh := mul_le_mul_of_nonneg_left hcε (by positivity : 0 ≤ 8*D)
    nlinarith only [h,hh]
  let cFold := ε-sBand
  let MFold := ε+sBand
  have hcFold : 0<cFold := sub_pos.mpr hBandε
  have hMFold : 0<MFold := add_pos param.positive_step hB
  let b := Real.sqrt (4*MFold/cFold)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hDen : 0<b+1 := by linarith only [hb]
  let root := rC/(b+1)
  have hroot : 0<root := div_pos hrC hDen
  let cap := min radius (min rBand (min (j/(8*cε)) (root^2)))
  have hcap : 0<cap := lt_min hRadius (lt_min hRBand
    (lt_min (div_pos hj (by linarith only [hcε])) (sq_pos_of_pos hroot)))
  have hCapR : cap≤radius := min_le_left _ _
  have hCapB : cap≤rBand := (min_le_right _ _).trans (min_le_left _ _)
  have hCapj : cap≤j/(8*cε) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hCapRoot : cap≤root^2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hRoot (u : ℝ) (hu : u∈Ioc 0 cap) : Real.sqrt (4*MFold/cFold)*Real.sqrt u≤rC := by
    change b*Real.sqrt u≤rC
    have hSqrt : Real.sqrt u≤root :=
      (Real.sqrt_le_sqrt (hu.2.trans hCapRoot)).trans_eq (Real.sqrt_sq hroot.le)
    calc
      _ ≤ b*root := mul_le_mul_of_nonneg_left hSqrt hb
      _ ≤ (b+1)*root := mul_le_mul_of_nonneg_right (by linarith only) hroot.le
      _ = rC := by dsimp only [root]; field_simp
  refine ⟨D,w₀,hd,hCost,hD,hDg.trans (min_le_left _ _),hw₀,hw₁,angular,hAngular,
    radius,hRadius,rBand,hRBand,cap,hcap,e,sBand,he,he₀.trans (min_le_left _ _),hB,hb₀.trans (min_le_left _ _),
    γ,hγ,U,hU,hUzero,fun c hc => ?_⟩
  obtain ⟨hL,hJets,hPhase,hFast,V,hVC,hVpos,hData⟩ := hSlices c hc
  refine ⟨hL,hJets,hPhase,hFast,V,hVC,hVpos,fun ν hν => ?_⟩
  obtain ⟨α,hα,H,P,hTrap,hAfter,hBefore⟩ := hData ν hν
  refine ⟨α,hα,H,P,hTrap,hAfter,hBefore,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let L := FourierCoefficientLift k δ ε η modes c
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let ν' := Y.criticalAngleParameter
  let F := Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μc
  let G := quotientPhysicalLift (barrierFixedMap (μc,ν') (physicalSheetMap L))
  let Q := Y.physicalQuotientNormalization ht₀ hd H.is_real H.near_seed hCost S.smooth H.sheet_periodic μc
  have hIrr := irrational_of_mem_diophantineAngles hγ hα.2
  have hν' : ν'=ν := H.physical_angle
  have hMuC : |μc| ≤ D := (Y.critical_parameter_seed_error H.near_seed).1
  have hMuW : |μc-Y.criticalHeightParameter| ≤ rBand := by
    change |μc-μc| ≤ rBand
    rw [sub_self,abs_zero]
    exact hRBand.le
  have hWin := (P.band_room μc hMuW).2
  have hAngle : |ν-ν₀| ≤ j/4 := by
    have hb : |α-ν₀| ≤ angular := abs_le.mpr ⟨by linarith only [hα.1.1],by linarith only [hα.1.2]⟩
    have ha : |ν-α| ≤ D := by
      simpa only [H.physical_angle] using (H.read.critical_parameter_seed_error H.near_seed).2
    have hc := (abs_sub_le ν α ν₀).trans (add_le_add ha hb)
    linarith only [hc,hDj',hAng]
  have hHeight : |ε*(0-μc)| ≤ j/8 := by
    rw [zero_sub,mul_neg,abs_neg,abs_mul]
    have hd' : D*(8*cε) ≤ j := (le_div_iff₀ (by linarith only [hcε] : 0 < 8*cε)).mp hDj
    have hh := mul_le_mul (show |ε| ≤ cε from le_max_right _ _) hMuC (abs_nonneg _) (by linarith only [hcε])
    nlinarith only [hd',hh]
  have hXi (p : PhysicalSheetInput) : L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hFast p
  have hDeck := Y.frozenNormalizedLift_exact_deck ht₀ hd H.near_seed L S.graph (4*(k:ℤ)+1) μc
    H.sheet_periodic hXi (physicalSheetMap_phase_unit_of_lift hPhase)
  have hF₂ : ContDiff ℝ 2 F :=
    (Y.frozenNormalizedLift_contDiff ht₀ hd H.is_real H.near_seed hCost
      (hL.of_le (by norm_num)) S.smooth μc).of_le (by norm_num)
  have hRef (p : LiftState) (hp : p.2.2 ∈ Icc (-2:ℝ) 2) (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (F-referenceRealLift k δ ν₀ ε η 0) p‖ ≤ j := by
    exact (P.frozen_reference_jet hCost hMuW ν₀ 0 p hp i (hi.trans (by norm_num))).trans
      ((add_le_add hBandj (max_le hAngle (hHeight.trans (by linarith only [hj])))).trans (by linarith only [hj]))
  have hRefL (p : LiftState) (hp : p.2.2 ∈ Icc (-1:ℝ) (highTop+1)) (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (F-referenceRealLift k δ ν₀ ε η 0) p‖ ≤ rLaw :=
    (hRef p ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hp.1,hp.2.trans (by norm_num)⟩ i hi).trans hjL
  have hClosed (x θ w : ℝ) (hw : w ∈ Icc 0 highTop) :
      shiftedFeedbackHeight F (movingBarrierGraph P.slope) x θ w ∈ Icc 0 highTop :=
    Ico_subset_Icc_self (hTrap.2 x θ w hw).1
  obtain ⟨m,hE,hComp,hSupp,_,hMeet,hBasin,hInf,⟨aCone,bCone,kCone,hCone⟩⟩ :=
    hLaw' F hF₂ hDeck P.slope P.periodic P.smooth e he.le hEr
      (fun θ => (P.slope_small θ).1) (fun θ => (P.slope_small θ).2.1)
      (fun θ => (P.slope_small θ).2.2) hRefL hClosed
  have hF := quotientPhysicalLift_continuous hF₂.continuous hDeck
  have hO := hOuterC k δ ν' F (fun p hp => by
    have hh := (P.band_value_and_derivative hCost hMuW hp).2.2.1
    rw [hν']
    have hb : |ε*μc| ≤ j/8 := by simpa only [zero_sub,mul_neg,abs_neg] using hHeight
    exact hh.trans ((add_le_add hBandj hb).trans (by linarith only [hj,hjd])))
  have hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p)) := fun _ _ => rfl
  have hIn (θ z : ℝ) (_ : z ∈ Icc lowTop 2) (hz : |z| ≤ rC) :
      (F (0,θ,z)).2.2 ≤ z-((ε-sBand)/2)*z^2 := by
    have h := ((hFold P hRead hCost hB.le hBandε μc hMuW).2 le_rfl θ z hz).2
    change (F (0,θ,z)).2.2-z ≤ -(ε-sBand)*(μc-μc)-((ε-sBand)/2)*z^2 at h
    rw [sub_self,mul_zero,zero_sub] at h
    linarith only [h]
  have hAxis := Y.frozenNormalizedLift_original_axis_invariant H.bump ht₀ hd H.is_real H.near_seed L S μc hWin
  have hOrbit := Y.physicalCircle_step_full ht₀ H.is_real H.in_tube H.orbit hRead
  have hRot := Y.normalizedBarrierMap_axis_rotation ht₀ hd H.near_seed S.smooth.continuous
    H.on_sheet hOrbit
  have hContact := critical_contact_subset_of_compact_support hDeck hIrr hRot hO hd₀
    (half_pos (sub_pos.mpr hBandε)) hAxis hIn P.periodic hComp hSupp
    (invariant_probability_support_forward hF m hE.toMeasurePreserving) hMeet
  have hTransport := Y.physicalQuotientNormalization_semiconj ht₀ hd H.is_real H.near_seed hCost
    S.smooth H.sheet_periodic μc L (4*(k:ℤ)+1) hXi hPhase
  have hGC : Continuous G := by
    have hh : G=Q ∘ quotientPhysicalLift F ∘ Q.symm := by
      funext p
      change G p=Q (quotientPhysicalLift F (Q.symm p))
      exact (congrArg G (Q.apply_symm_apply p).symm).trans (hTransport (Q.symm p)).symm
    rw [hh]
    exact Q.continuous.comp (hF.comp Q.symm.continuous)
  obtain ⟨hAc,hBc,hAD,hBD,hInv,hInv'⟩ := Y.actual_physical_coordinate_maps ht₀ hd H.is_real H.near_seed
    hCost S.smooth H.sheet_periodic μc
  have hQ : Measure.QuasiMeasurePreserving Q.symm (volume : Measure State) volume :=
    quotientPhysicalLift_inverse_quasiMeasurePreserving hAD hBD
      (hAc.differentiable (by norm_num)) hBc.continuous hInv hInv'
  obtain ⟨hE',hS',hAE'⟩ := physical_supported_basin_change_coordinates Q hTransport hGC hQ hE
    (movingUpperBand_compact P.periodic P.smooth).isClosed.measurableSet hBasin
  have hRefC : ContDiff ℝ 2 (referenceRealLift k δ ν₀ ε η 0) := referenceRealLift_contDiff k δ ν₀ ε η 0
  have hNearFix := fixed_band_uniform_near hF₂ hRefC (lo:=0) (hi:=highTop) (d:=rFix)
    (fun p hp i hi => (hRef p ⟨(by norm_num : (-2:ℝ) ≤ 0).trans hp.1,
      hp.2.trans (by norm_num)⟩ i hi).trans hjF)
  obtain ⟨p,hp,hpFix,_⟩ := hFix P.slope P.periodic
    (fun θ => (by simpa only [Real.norm_eq_abs] using (P.slope_small θ).1 : |P.slope θ| ≤ e).trans hEu)
    F hF₂ hDeck hNearFix
  let m' := m.map Q.continuous.measurable.aemeasurable
  have hGrow := P.physical_recurrent_expanding_orbit hCost (hL.of_le (by norm_num)) m' μc hGC hE' (hS' ▸ hInf.image Q.injective.injOn)
    (hS' ▸ image_mono hSupp) hClosed hCone
  refine ⟨⟨m',hE',hS' ▸ hComp.image Q.continuous,hS' ▸ image_mono hContact,hS' ▸ image_mono hSupp,hGrow,hAE'⟩,
    ?_,?_,?_⟩
  · dsimp only
    intro θ n hn hPer
    have hIT := (hTransport.iterate_right n) (contact θ)
    have hCycle : ((quotientPhysicalLift F)^[n]) (contact θ)=contact θ :=
      Q.injective (hIT.trans hPer)
    have hRotI (i : ℕ) : ((quotientPhysicalLift F)^[i]) (contact θ)=contact (θ+i • (α:Circle)) := by
      induction i with
      | zero => simp
      | succ i ih => rw [iterate_succ_apply',ih,quotient_axis_rotation hDeck α hRot,succ_nsmul,add_assoc]
    have hh := congrArg (fun q : State => q.2.1) ((hRotI n).symm.trans hCycle)
    change θ+n • (α:Circle)=θ at hh
    exact irrational_period_exclusion hIrr hn (add_left_cancel (hh.trans (add_zero θ).symm))
  · dsimp only
    intro β hβ f
    -- The obstruction uses an irrational rotation of any angle,
    -- independent of the seed angle of this critical orbit.
    have hFixG : G (Q p)=Q p := (hTransport p).symm.trans (congrArg Q hpFix)
    exact trapCore_no_irrational_factor_of_fixed_point
      (mem_image_of_mem Q (movingUpperOpen_subset P.slope hp)) hFixG hβ f

  · apply P.precritical_support_approach hCost hIrr (hL.of_le (by norm_num)) (4*(k:ℤ)+1)
      hCapB hd₀ hcFold hMFold hXi hPhase hRead hRoot
    dsimp only
    intro μ hμ
    have hGap : μc-μ≤radius := hμ.2.trans hCapR
    have hBeforeμ : μ<μc := sub_pos.mp hμ.1
    have hμB : |μ-μc|≤rBand := by
      rw [abs_of_nonpos (sub_nonpos.mpr hBeforeμ.le),neg_sub]
      exact hμ.2.trans hCapB
    have hμsize : |μ|≤D+cap := by
      have hh := abs_sub_le μ μc 0
      simp only [sub_zero] at hh
      have h₀ : |μ-μc|≤cap := by
        rw [abs_of_nonpos (sub_nonpos.mpr hBeforeμ.le),neg_sub]
        exact hμ.2
      exact hh.trans ((add_le_add h₀ hMuC).trans_eq (add_comm _ _))
    have hεμ : |ε*μ|≤j/4 := by
      have hh : (D+cap)*(8*cε)≤2*j := by
        have hs := add_le_add hDj hCapj
        exact (le_div_iff₀ (by linarith only [hcε] : 0<8*cε)).mp
          (hs.trans_eq (by rw [←add_div]; ring))
      have hp := mul_le_mul (show |ε|≤cε from le_max_right _ _) hμsize (abs_nonneg _)
        (by linarith only [hcε])
      rw [abs_mul]
      nlinarith only [hh,hp]
    let Fμ := Y.frozenNormalizedLift ht₀ hd H.near_seed L S.graph μ
    have hOuterμ := hOuterC k δ ν' Fμ (fun p hp => by
      rw [hν']
      exact ((P.band_value_and_derivative hCost hμB hp).2.2.1).trans
        ((add_le_add hBandj hεμ).trans (by linarith only [hj,hjd])))
    have hLocal (θ z : ℝ) (hz : z∈Icc 0 rC) :
        (Fμ (0,θ,z)).2.2≤z+MFold*(μc-μ)-(cFold/2)*z^2 := by
      have hz' : |z|≤rC := by rw [abs_of_nonneg hz.1]; exact hz.2
      have hk := ((hFold P hRead hCost hB.le hBandε μ hμB).1 hBeforeμ.le θ z hz').2
      change (Fμ (0,θ,z)).2.2-z≤MFold*(μc-μ)-(cFold/2)*z^2 at hk
      linarith only [hk]
    have hStrict (x θ z : ℝ) (hz : z∈Icc 0 highTop) :
        shiftedFeedbackHeight Fμ (movingBarrierGraph P.slope) x θ z∈Ioo 0 highTop :=
      (hBefore.strict_trapping μ hBeforeμ hGap x θ z hz).2
    have hNear (p : LiftState) (hp : p.2.2∈Icc (-1:ℝ) (highTop+1)) (i : ℕ) (hi : i≤2) :
        ‖iteratedFDeriv ℝ i (Fμ-referenceRealLift k δ ν₀ ε η 0) p‖≤rLaw := by
      have hp' : p.2.2∈Icc (-2:ℝ) 2 := ⟨(by norm_num : (-2:ℝ)≤-1).trans hp.1,
        hp.2.trans (by norm_num)⟩
      have hh := P.frozen_reference_jet hCost hμB ν₀ 0 p hp' i (hi.trans (by norm_num))
      rw [zero_sub,mul_neg,abs_neg] at hh
      exact hh.trans ((add_le_add hBandj (max_le hAngle hεμ)).trans
        ((by linarith only [hj] : j/2+j/4≤j).trans hjL))
    have hFμc : ContDiff ℝ 2 Fμ :=
      (Y.frozenNormalizedLift_contDiff ht₀ hd H.is_real H.near_seed hCost
        (hL.of_le (by norm_num)) S.smooth μ).of_le (by norm_num)
    have hDμ := Y.frozenNormalizedLift_exact_deck ht₀ hd H.near_seed L S.graph (4*(k:ℤ)+1) μ
      H.sheet_periodic hXi (physicalSheetMap_phase_unit_of_lift hPhase)
    obtain ⟨mμ,hEμ,_,_,hOpenμ,hMeetμ,hBasinμ,hInfμ,hConeμ⟩ :=
      hLaw' Fμ hFμc hDμ P.slope P.periodic P.smooth e he.le hEr
        (fun θ => (P.slope_small θ).1) (fun θ => (P.slope_small θ).2.1)
        (fun θ => (P.slope_small θ).2.2) hNear
        (fun x θ z hz => Ioo_subset_Icc_self (hStrict x θ z hz))
    exact ⟨hStrict,hOuterμ,hLocal,mμ,hEμ,hOpenμ hStrict,hMeetμ,hBasinμ,hInfμ,hConeμ⟩

#print axioms open_fourier_family_with_critical_physical_support

end
end CoupledNewtonData
end BasinCrisis
