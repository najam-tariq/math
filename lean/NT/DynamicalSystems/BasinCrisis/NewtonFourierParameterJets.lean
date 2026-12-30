import NT.DynamicalSystems.BasinCrisis.NewtonFourierMovingBarriers
import NT.DynamicalSystems.BasinCrisis.FrozenReferenceParameters

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

namespace FourierMovingBarrierRead

variable {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0<t} {hd : D<1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius small band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}

set_option maxHeartbeats 1800000 in
/-- Read the band estimates as actual value and derivative
comparisons, including the parameter derivative of the original
real lift. Freezing the reference height at zero adds only the
value error from the parameter shift. -/
theorem band_value_and_derivative (P : FourierMovingBarrierRead H radius small band)
    (hCost : newtonAxisJetFactor 3 t*D≤1/2)
    {μ : ℝ} (hμ : |μ-H.read.criticalHeightParameter|≤radius)
    {p : LiftState} (hp : p.2.2∈Icc (-2:ℝ) 2) :
    let T := H.read.normalizedPhysicalChart ht hd H.near_seed L H.sheet.graph
    let T₀ := physicalSheetMap (physicalReferenceFamily k δ ε η)
    let q := barrierFixedInput (μ,ν) p
    let F := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
    let F₀ := referenceRealLift k δ ν ε η 0
    ‖T q-T₀ q‖≤band ∧ ‖fderiv ℝ T q-fderiv ℝ T₀ q‖≤band ∧
    ‖F p-F₀ p‖≤band+|ε*μ| ∧ ‖fderiv ℝ F p-fderiv ℝ F₀ p‖≤band := by
  dsimp only
  let Y := H.read
  let S := H.sheet
  let L' := physicalSlabLocalLift k δ ε η H.bump L
  let T := Y.normalizedPhysicalChart ht hd H.near_seed L S.graph
  let T' := Y.normalizedPhysicalChart ht hd H.near_seed L' S.graph
  let T₀ := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let F := Y.frozenNormalizedLift ht hd H.near_seed L S.graph μ
  let F' := Y.frozenNormalizedLift ht hd H.near_seed L' S.graph μ
  let G := referenceRealLift k δ ν ε η μ
  let F₀ := referenceRealLift k δ ν ε η 0
  let q := barrierFixedInput (μ,ν) p
  have hν : Y.criticalAngleParameter=ν := H.physical_angle
  have hWidth := (P.band_room μ hμ).2
  have hq : D+max (Real.exp D*|q.1.1.2|) |q.1.2.1-Y.criticalHeightParameter|<H.bump.rIn := by
    change D+max (Real.exp D*|p.2.2|) |μ-Y.criticalHeightParameter|<H.bump.rIn
    exact (add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left (abs_le.mpr hp)
      (Real.exp_nonneg _)) le_rfl) _).trans_lt hWidth
  have hT' : ContDiff ℝ 3 T' :=
    ((Y.critical_phase_height_chart_bounds ht hd H.is_real H.near_seed hCost).2.1).comp
      ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff (H.cutoff_smooth.of_le (by norm_num)))
        S.smooth).comp
        (Y.critical_phase_height_chart_bounds ht hd H.is_real H.near_seed hCost).1)
  have hTg : T' =ᶠ[𝓝 q] T :=
    Y.normalizedPhysicalChart_varyHeight_germ H.bump ht hd H.is_real H.near_seed L S.graph
      S.smooth.continuous q hν.symm hq
  have hT : DifferentiableAt ℝ T q :=
    (hT'.differentiable (by norm_num) q).congr_of_eventuallyEq hTg.symm
  have hT₀ : DifferentiableAt ℝ T₀ q :=
    (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 3)).differentiable (by norm_num) q
  have hF' : ContDiff ℝ 3 F' :=
    Y.frozenNormalizedLift_contDiff ht hd H.is_real H.near_seed hCost
      (H.cutoff_smooth.of_le (by norm_num)) S.smooth μ
  have hFg : F' =ᶠ[𝓝 p] F :=
    Y.frozenNormalizedLift_physicalBand_germ H.bump ht hd H.is_real H.near_seed L S.graph
      S.smooth.continuous μ hWidth p hp
  have hF : DifferentiableAt ℝ F p :=
    (hF'.differentiable (by norm_num) p).congr_of_eventuallyEq hFg.symm
  have hG : DifferentiableAt ℝ G p :=
    (referenceRealLift_contDiff k δ ν ε η μ).differentiable (by norm_num) p
  have hF₀ : DifferentiableAt ℝ F₀ p :=
    (referenceRealLift_contDiff k δ ν ε η 0).differentiable (by norm_num) p
  obtain ⟨hTval,hFval⟩ := P.band_jets μ hμ p hp 0 (by norm_num)
  obtain ⟨hTnear,hFnear⟩ := P.band_jets μ hμ p hp 1 (by norm_num)
  change ‖iteratedFDeriv ℝ 1 (T-T₀) q‖≤band at hTnear
  change ‖iteratedFDeriv ℝ 1 (F-G) p‖≤band at hFnear
  rw [norm_iteratedFDeriv_one, fderiv_sub hT hT₀] at hTnear
  rw [norm_iteratedFDeriv_one, fderiv_sub hF hG] at hFnear
  have hD0 : fderiv ℝ G p=fderiv ℝ F₀ p := by
    have hh := congrArg (fun f : LiftState→LiftState => fderiv ℝ f p)
      (reference_frozen_parameter_sub k δ ν ν ε η μ 0)
    change fderiv ℝ (G-F₀) p=fderiv ℝ (Function.const LiftState ((0,ν-ν,ε*(0-μ)):LiftState)) p at hh
    rw [fderiv_sub hG hF₀,fderiv_const] at hh
    exact sub_eq_zero.mp hh
  have hFc₀ : ContDiffAt ℝ 0 F p :=
    ((hF'.of_le (by norm_num)).contDiffAt).congr_of_eventuallyEq hFg.symm
  have hFval0 := frozen_reference_jet_error_shift (ν₀:=ν) (μ₀:=0) (μ:=μ) (j:=0)
    hFc₀ hFval
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply,sub_self,abs_zero,max_eq_right (abs_nonneg _),
    zero_sub,mul_neg,abs_neg] at hFval0
  refine ⟨?_,hTnear,hFval0,?_⟩
  · simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using hTval
  · rwa [hD0] at hFnear

end FourierMovingBarrierRead

#print axioms FourierMovingBarrierRead.band_value_and_derivative

end
end CoupledNewtonData
end BasinCrisis
