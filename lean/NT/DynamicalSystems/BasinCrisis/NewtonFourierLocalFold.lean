import NT.DynamicalSystems.BasinCrisis.NewtonFourierParameterJets
import NT.DynamicalSystems.BasinCrisis.PhysicalCenterFoldComparisons

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

set_option maxHeartbeats 2100000 in
/-- The actual frozen lift has the quadratic fold comparison on a
common centre strip. It uses the same corrected unit-height ray and
the same moving-barrier band's joint parameter jets. -/
theorem fourier_local_center_fold :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
      {δ ε η α t D w τ ξ : ℝ} {ht : 0 < t} {hd : D < 1}
      {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius small band : ℝ}
      {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
      (P : FourierMovingBarrierRead H radius small band),
      (∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
        L p=physicalReadNewton (A.G (physicalInputNewton p))) →
      newtonAxisJetFactor 3 t*D ≤ 1/2 → 0 ≤ band → band < ε →
      ∀ μ, |μ-H.read.criticalHeightParameter| ≤ radius →
      let μc := H.read.criticalHeightParameter
      let F := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
      (μ ≤ μc → ∀ θ z, |z| ≤ r →
        (ε-band)*(μc-μ)-((3*ε+band)/2)*z^2 ≤ (F (0,θ,z)).2.2-z ∧
        (F (0,θ,z)).2.2-z ≤ (ε+band)*(μc-μ)-((ε-band)/2)*z^2) ∧
      (μc ≤ μ → ∀ θ z, |z| ≤ r →
        -(ε+band)*(μ-μc)-((3*ε+band)/2)*z^2 ≤ (F (0,θ,z)).2.2-z ∧
        (F (0,θ,z)).2.2-z ≤ -(ε-band)*(μ-μc)-((ε-band)/2)*z^2) := by
  obtain ⟨r,hr,hr₁,hFold⟩ := physical_center_fold_comparisons
  refine ⟨r,hr,hr₁,?_⟩
  intro A L k δ ε η α t D w τ ξ ht hd b0 ν radius small band H P hRead hCost he heε μ hμ
  dsimp only
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let ν' := Y.criticalAngleParameter
  let L' := physicalSlabLocalLift k δ ε η H.bump L
  let T := Y.normalizedPhysicalChart ht hd H.near_seed L S.graph
  let U := Y.normalizedPhysicalChart ht hd H.near_seed L' S.graph
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have hν : ν'=ν := H.physical_angle
  have hU : ContDiff ℝ 2 U := by
    obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds ht hd H.is_real H.near_seed hCost
    exact (hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff
      (H.cutoff_smooth.of_le (by norm_num))) S.smooth).comp hP)).of_le (by norm_num)
  have hμc : |μc-Y.criticalHeightParameter| ≤ radius := by
    have h := abs_nonneg (μ-Y.criticalHeightParameter)
    simpa only [μc,sub_self,abs_zero] using h.trans hμ
  have hAbs {u : ℝ} (hu : u ∈ Icc (min μ μc) (max μ μc)) :
      |u-μc| ≤ radius := by
    change |μ-μc| ≤ radius at hμ
    apply abs_le.mpr
    have hμ' := abs_le.mp hμ
    have hr₀ : 0 ≤ radius := (abs_nonneg _).trans hμ
    have hLo : μc-radius ≤ min μ μc := le_min (by linarith only [hμ'.1]) (by linarith only [hr₀])
    have hHi : max μ μc ≤ μc+radius := max_le (by linarith only [hμ'.2]) (by linarith only [hr₀])
    exact ⟨by linarith only [hLo,hu.1],by linarith only [hHi,hu.2]⟩
  have hGerm (u θ z : ℝ) (hz : |z| ≤ r) (hu : |u-μc| ≤ radius) :
      U =ᶠ[𝓝 (physicalCenterInput u ν' θ z)] T := by
    have hRoom := (P.band_room u hu).2
    have hW : D+max (Real.exp D*|z|) |u-μc| < H.bump.rIn :=
      (add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left
        (hz.trans (hr₁.trans (by norm_num))) (Real.exp_nonneg D)) le_rfl) D).trans_lt hRoom
    exact Y.normalizedPhysicalChart_varyHeight_germ H.bump ht hd H.is_real H.near_seed L S.graph
      S.smooth.continuous (physicalCenterInput u ν' θ z) rfl hW
  have hRot := Y.physicalCircle_step_full ht H.is_real H.in_tube H.orbit hRead
  have hUnit (θ : ℝ) :
      HasDerivAt (physicalCenterHeight T ν' μc θ) 1 0 := H.unit_height θ
  have hBaseCritical (θ : ℝ) : physicalCenterHeight T ν' μc θ 0=0 :=
    congrArg (fun p : PhysicalSheetInput => p.1.1.2)
      (Y.normalizedPhysicalChart_axis_rotation ht hd H.near_seed L S.graph S.smooth.continuous H.on_sheet hRot θ)
  have hZero (θ : ℝ) : physicalCenterHeight U ν' μc θ 0=0 := by
    unfold physicalCenterHeight at hBaseCritical ⊢
    rw [(hGerm μc θ 0 (by simpa using hr.le) hμc).eq_of_nhds]
    exact hBaseCritical θ
  have hTan (θ : ℝ) : deriv (physicalCenterHeight U ν' μc θ) 0=1 := by
    let p := physicalCenterInput μc ν' θ
    have hp : Continuous p := by unfold p physicalCenterInput; fun_prop
    have heq : physicalCenterHeight U ν' μc θ =ᶠ[𝓝 0] physicalCenterHeight T ν' μc θ := by
      filter_upwards [(hGerm μc θ 0 (by simpa using hr.le) hμc).comp_tendsto
        (show Tendsto p (𝓝 0) (𝓝 (p 0)) from hp.continuousAt)] with y hy
      exact congrArg (fun z : PhysicalSheetInput => z.1.1.2) hy
    rw [heq.deriv_eq]
    exact (hUnit θ).deriv
  have h2 (θ z : ℝ) (hz : |z| ≤ r) :
      ‖iteratedFDeriv ℝ 2 (U-R) (physicalCenterInput μc ν' θ z)‖ ≤ band := by
    have hp : z ∈ Icc (-2:ℝ) 2 := abs_le.mp (hz.trans (hr₁.trans (by norm_num)))
    have hh := (P.band_jets μc hμc (0,θ,z) hp 2 (by norm_num)).1
    have hh' : ‖iteratedFDeriv ℝ 2 (T-R) (physicalCenterInput μc ν' θ z)‖ ≤ band := by
      simpa only [physicalCenterInput,barrierFixedInput,hν] using hh
    rw [((hGerm μc θ z hz hμc).sub EventuallyEq.rfl).iteratedFDeriv ℝ 2 |>.eq_of_nhds]
    exact hh'
  have h1 (θ z u : ℝ) (hz : |z| ≤ r) (hu : u ∈ Icc (min μ μc) (max μ μc)) :
      ‖fderiv ℝ U (physicalCenterInput u ν' θ z)-fderiv ℝ R (physicalCenterInput u ν' θ z)‖ ≤ band := by
    have hp : z ∈ Icc (-2:ℝ) 2 := abs_le.mp (hz.trans (hr₁.trans (by norm_num)))
    have hh := (P.band_value_and_derivative hCost (hAbs hu) (p:=(0,θ,z)) hp).2.1
    rw [(hGerm u θ z hz (hAbs hu)).fderiv_eq]
    simpa only [physicalCenterInput,barrierFixedInput,hν] using hh
  obtain ⟨hBefore,hAfter⟩ := hFold U hU k δ ε η ν' μc μ band he heε hZero hTan h2 h1
  have hSame (θ z : ℝ) (hz : |z| ≤ r) :
      physicalCenterHeight U ν' μ θ z=physicalCenterHeight T ν' μ θ z :=
    congrArg (fun p : PhysicalSheetInput => p.1.1.2) (hGerm μ θ z hz hμ).eq_of_nhds
  exact ⟨fun h θ z hz => by simpa only [hSame θ z hz] using hBefore h θ z hz,
    fun h θ z hz => by simpa only [hSame θ z hz] using hAfter h θ z hz⟩

#print axioms fourier_local_center_fold

end
end CoupledNewtonData
end BasinCrisis
