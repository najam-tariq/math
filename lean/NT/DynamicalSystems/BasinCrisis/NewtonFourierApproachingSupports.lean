import NT.DynamicalSystems.BasinCrisis.NewtonFourierPhysicalLaw
import NT.DynamicalSystems.BasinCrisis.ActualSupportFoldApproach
import NT.DynamicalSystems.BasinCrisis.FourierPhysicalExpandingOrbit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory Real NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- Selected full-basin laws for any sequence approaching the
critical parameter from below accumulate at every physical phase
of the contact circle. -/
def FourierPrecriticalSupportApproach
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H radius e band) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2)
    (cap : ℝ) : Prop :=
  let μc := H.read.criticalHeightParameter
  let Q (μ : ℝ) := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
    H.sheet.smooth H.sheet_periodic μ
  let G (μ : ℝ) := quotientPhysicalLift (barrierFixedMap (μ,H.read.criticalAngleParameter) (physicalSheetMap L))
  ∀ μ : ℕ→ℝ, (∀ n, μc-μ n ∈ Ioc 0 cap) → Tendsto μ atTop (𝓝 μc) →
    ∃ m : ℕ→ProbabilityMeasure State,
      (∀ n, Ergodic (G (μ n)) (m n : Measure State) ∧ IsCompact (m n : Measure State).support ∧
        (m n : Measure State).support⊆Q (μ n) '' movingUpperOpen P.slope ∧
        PhysicalRecurrentExpandingOrbit
          (barrierFixedMap (μ n,H.read.criticalAngleParameter) (physicalSheetMap L))
          (m n : Measure State).support ∧
        ∀ᵐ p ∂((volume : Measure State).restrict (Q (μ n) '' movingUpperBand P.slope)),
          p ∈ forwardBasin (G (μ n)) (m n) ∧ forwardClusterSet (G (μ n)) p=(m n : Measure State).support) ∧
      ∀ θ : Circle, ∀ d > 0, ∀ᶠ n in atTop, ∃ p ∈ (m n : Measure State).support,
        dist p (Q μc (contact θ)) < d

set_option maxHeartbeats 3000000 in
/-- Use the actual selected normalized laws and the shrinking
square-root fold strip, then transfer the very same measures and
their supports to physical space. -/
theorem FourierMovingBarrierRead.precritical_support_approach
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H radius e band) (hCost : newtonAxisJetFactor 3 t*D ≤ 1/2)
    (hIrr : Irrational α) (hL : ContDiff ℝ 3 L) (degree : ℤ)
    {cap r d c M : ℝ} (hCap : cap ≤ radius) (hd₀ : 0 < d) (hc : 0 < c) (hM : 0 < M)
    (hX : ∀ p, L (p+(0,1))=L p+((degree:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p)))
    (hBr : ∀ u ∈ Ioc 0 cap, Real.sqrt (4*M/c)*Real.sqrt u ≤ r) :
    let μc := H.read.criticalHeightParameter
    let LF (μ : ℝ) := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
    (∀ μ, μc-μ ∈ Ioc 0 cap →
      (∀ x θ y, y ∈ Icc 0 highTop →
        shiftedFeedbackHeight (LF μ) (movingBarrierGraph P.slope) x θ y ∈ Ioo 0 highTop) ∧
      PostcriticalOuterMargins (LF μ) r d ∧
      (∀ θ z, z ∈ Icc 0 r → (LF μ (0,θ,z)).2.2 ≤ z+M*(μc-μ)-(c/2)*z^2) ∧
      ∃ m : ProbabilityMeasure State, Ergodic (quotientPhysicalLift (LF μ)) (m : Measure State) ∧
        (m : Measure State).support⊆movingUpperOpen P.slope ∧
        (∃ p ∈ (m : Measure State).support, p.1=0) ∧
        (∀ᵐ p ∂((volume : Measure State).restrict (movingUpperBand P.slope)),
          p∈forwardBasin (quotientPhysicalLift (LF μ)) m ∧
            forwardClusterSet (quotientPhysicalLift (LF μ)) p=(m : Measure State).support) ∧
        (m : Measure State).support.Infinite ∧
        ∃ A B K : ℝ, HorizontalConeJetBounds
          (barrierShift (movingBarrierGraph P.slope) ∘ LF μ ∘ barrierUnshift (movingBarrierGraph P.slope))
          (liftHeightBand 0 highTop) (4*(k:ℝ)) A B K) →
    FourierPrecriticalSupportApproach P hCost cap := by
  dsimp only
  intro hFamily μ hΔ hμ
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let LF (u : ℝ) := Y.frozenNormalizedLift ht hd H.near_seed L S.graph u
  let Q (u : ℝ) := Y.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost S.smooth H.sheet_periodic u
  let G (u : ℝ) := quotientPhysicalLift (barrierFixedMap (u,Y.criticalAngleParameter) (physicalSheetMap L))
  have hDeck (u : ℝ) := Y.frozenNormalizedLift_exact_deck ht hd H.near_seed L S.graph degree u
    H.sheet_periodic hX (physicalSheetMap_phase_unit_of_lift hΘ)
  have hRot := Y.normalizedBarrierMap_axis_rotation ht hd H.near_seed S.smooth.continuous H.on_sheet
    (Y.physicalCircle_step_full ht H.is_real H.in_tube H.orbit hRead)
  have hData (n : ℕ) := hFamily (μ n) (hΔ n)
  let dN (n : ℕ) := μc-μ n
  choose m hm using fun n => (hData n).2.2.2
  have hE (n : ℕ) := (hm n).1
  have hOpen (n : ℕ) := (hm n).2.1
  have hMeet (n : ℕ) := (hm n).2.2.1
  have hBasin (n : ℕ) := (hm n).2.2.2.1
  have hInv (n : ℕ) : MapsTo (quotientPhysicalLift (LF (μ n))) (movingUpperBand P.slope)
      (movingUpperBand P.slope) :=
    movingUpperBand_map_of_height (hDeck (μ n)) P.periodic
      (fun x θ z hz => Ioo_subset_Icc_self ((hData n).1 x θ z hz))
  have hAxis (n : ℕ) : ∀ θ z, z ∈ Icc (-2:ℝ) 2 → (LF (μ n) (0,θ,z)).1=0 := by
    have hu : |μ n-μc| ≤ radius := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (sub_pos.mp (hΔ n).1))),neg_sub]
      exact (hΔ n).2.trans hCap
    exact Y.frozenNormalizedLift_original_axis_invariant H.bump ht hd H.is_real H.near_seed L S (μ n)
      (P.band_room _ hu).2
  have hD : Tendsto dN atTop (𝓝 0) := by
    have htC : Tendsto (fun _ : ℕ => μc) atTop (𝓝 μc) := tendsto_const_nhds
    have htμ : Tendsto μ atTop (𝓝 μc) := hμ
    simpa only [dN,sub_self] using htC.sub htμ
  have hShrink : Tendsto (fun n => Real.sqrt (4*M/c)*Real.sqrt (dN n)+M*dN n) atTop (𝓝 0) := by
    have hC₁ : Tendsto (fun _ : ℕ => Real.sqrt (4*M/c)) atTop (𝓝 (Real.sqrt (4*M/c))) :=
      tendsto_const_nhds
    have hC₂ : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    have hS : Tendsto (fun n => Real.sqrt (dN n)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hD
    have hh := (hC₁.mul hS).add (hC₂.mul hD)
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using hh
  have hNear := actual_physical_selected_support_approaches_contact Y ht hd H.is_real H.near_seed hCost
    L hL.continuous S.smooth H.sheet_periodic degree hDeck hIrr μ hμ hRot P.periodic P.smooth m
    (fun _ => r) dN (fun _ => c) (fun _ => M) (fun _ => d)
    (fun n => (hE n).toMeasurePreserving) hInv
    (fun n => (hOpen n).trans (movingUpperOpen_subset _)) hMeet hAxis
    (fun n => ⟨(hΔ n).1,hc,hM,hd₀,(hData n).2.1⟩)
    (fun n => (hData n).2.2.1) (fun n => hBr _ (hΔ n)) hShrink
  let m' (n : ℕ) := (m n).map (Q (μ n)).continuous.measurable.aemeasurable
  refine ⟨m',?_,hNear⟩
  intro n
  let u := μ n
  have hTransport := Y.physicalQuotientNormalization_semiconj ht hd H.is_real H.near_seed hCost
    S.smooth H.sheet_periodic u L degree hX hΘ
  have hF := quotientPhysicalLift_continuous
    (Y.frozenNormalizedLift_continuous_of_lift ht hd H.near_seed L hL.continuous S.graph S.smooth.continuous u) (hDeck u)
  have hGC : Continuous (G u) := by
    have hh : G u=Q u ∘ quotientPhysicalLift (LF u) ∘ (Q u).symm := by
      funext p
      change G u p=Q u (quotientPhysicalLift (LF u) ((Q u).symm p))
      exact (congrArg (G u) ((Q u).apply_symm_apply p).symm).trans (hTransport ((Q u).symm p)).symm
    rw [hh]
    exact (Q u).continuous.comp (hF.comp (Q u).symm.continuous)
  obtain ⟨hAc,hBc,hAD,hBD,hLeft,hRight⟩ := Y.actual_physical_coordinate_maps ht hd H.is_real H.near_seed
    hCost S.smooth H.sheet_periodic u
  have hQ : Measure.QuasiMeasurePreserving (Q u).symm (volume : Measure State) volume :=
    quotientPhysicalLift_inverse_quasiMeasurePreserving hAD hBD
      (hAc.differentiable (by norm_num)) hBc.continuous hLeft hRight
  obtain ⟨hE',hS',hBasin'⟩ := physical_supported_basin_change_coordinates (Q u) hTransport hGC hQ
    (hE n) (movingUpperBand_compact P.periodic P.smooth).isClosed.measurableSet (hBasin n)
  have hComp : IsCompact (m n : Measure State).support :=
    (movingUpperBand_compact P.periodic P.smooth).of_isClosed_subset
      (m n : Measure State).isClosed_support ((hOpen n).trans (movingUpperOpen_subset _))
  obtain ⟨a,b,k',hCone⟩ := (hm n).2.2.2.2.2
  have hInf : (m' n : Measure State).support.Infinite :=
    hS' ▸ ((hm n).2.2.2.2.1.image (Q u).injective.injOn)
  have hGrow := P.physical_recurrent_expanding_orbit hCost hL (m' n) u hGC hE' hInf
    (hS' ▸ image_mono ((hOpen n).trans (movingUpperOpen_subset _)))
    (fun x θ z hz => Ioo_subset_Icc_self ((hData n).1 x θ z hz)) hCone
  exact ⟨hE',hS' ▸ hComp.image (Q u).continuous,hS' ▸ image_mono (hOpen n),hGrow,hBasin'⟩

#print axioms FourierMovingBarrierRead.precritical_support_approach

end
end CoupledNewtonData
end BasinCrisis
