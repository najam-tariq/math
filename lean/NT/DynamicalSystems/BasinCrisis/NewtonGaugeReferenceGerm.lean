import NT.DynamicalSystems.BasinCrisis.NewtonReferenceShearGauge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem referenceGaugeLinear_leftInverse (κ : ℂ) :
    LeftInverse (referenceGaugeLinear (-κ)) (referenceGaugeLinear κ) := by
  intro p
  simp only [referenceGaugeLinear_apply]
  have he : p.1.1+κ*p.1.2.1+-κ*p.1.2.1=p.1.1 := by ring
  rw [he]

def referenceGaugeEquiv (κ : ℂ) : NewtonParameterizedState ≃L[ℂ] NewtonParameterizedState :=
  (LinearEquiv.ofInjectiveEndo (referenceGaugeLinear κ).toLinearMap
    (referenceGaugeLinear_leftInverse κ).injective).toContinuousLinearEquiv

@[simp] theorem referenceGaugeEquiv_toCLM (κ : ℂ) :
    (referenceGaugeEquiv κ : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) =
      referenceGaugeLinear κ := rfl

theorem complexAugmentedReference_axis_value (m δ ε η : ℝ) (θ z μ ν : ℂ) :
    complexAugmentedReference m δ ε η ((θ,0,z),μ,ν) =
      ((θ+ν,0,z-(ε:ℂ)*complexReferenceRadial z-(ε:ℂ)*μ),μ,ν) := by
  unfold complexAugmentedReference complexLiteralReference
  simp only [mul_zero,Complex.sin_zero,Complex.cos_zero,zero_mul,add_zero,sub_self,zero_sub,mul_neg]
  rfl

private theorem gauge_analytic_strict_deriv (m δ : ℝ) (θ z μ ν : ℂ)
    (hD : referenceGaugeD m ν ≠ 0) :
    HasStrictFDerivAt (complexReferenceGauge m δ)
      (referenceGaugeEquiv (referenceGaugeSlope m δ ν θ) :
        NewtonParameterizedState →L[ℂ] NewtonParameterizedState) (((θ,0,z),μ,ν):NewtonParameterizedState) := by
  have hA := complexReferenceGauge_analyticAt m δ (p := ((θ,0,z),μ,ν)) hD
  rw [referenceGaugeEquiv_toCLM,←(complexReferenceGauge_axis_hasFDerivAt m δ θ z μ ν hD).fderiv]
  exact hA.hasStrictFDerivAt

theorem complexReferenceGauge_has_analytic_inverse_at_axis (m δ : ℝ) (θ z μ ν : ℂ)
    (hD : referenceGaugeD m ν ≠ 0) :
    let y : NewtonParameterizedState := ((θ,0,z),μ,ν)
    let f := complexReferenceGauge m δ
    let I := referenceGaugeEquiv (referenceGaugeSlope m δ ν θ)
    ∃ inv : NewtonParameterizedState→NewtonParameterizedState,
      inv y=y ∧ AnalyticAt ℂ inv y ∧
      HasFDerivAt inv (I.symm : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) y ∧
      (∀ᶠ p in 𝓝 y, inv (f p)=p) ∧ (∀ᶠ p in 𝓝 y, f (inv p)=p) := by
  dsimp only
  let y : NewtonParameterizedState := ((θ,0,z),μ,ν)
  let f := complexReferenceGauge m δ
  let I := referenceGaugeEquiv (referenceGaugeSlope m δ ν θ)
  have hfy : f y=y := complexReferenceGauge_axis m δ θ z μ ν
  have hA : AnalyticAt ℂ f y := complexReferenceGauge_analyticAt m δ hD
  have hF : HasStrictFDerivAt f (I : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) y :=
    gauge_analytic_strict_deriv m δ θ z μ ν hD
  let T := hF.toOpenPartialHomeomorph f
  have hy : y∈T.source := hF.mem_toOpenPartialHomeomorph_source
  have hAinv : AnalyticAt ℂ T.symm (f y) := T.analyticAt_symm' hy hA hF.hasFDerivAt.fderiv
  have hL : ∀ᶠ p in 𝓝 y, T.symm (f p)=p := hF.eventually_left_inverse
  have hR : ∀ᶠ p in 𝓝 (f y), f (T.symm p)=p := hF.eventually_right_inverse
  have hInv := hF.to_localInverse.hasFDerivAt
  change HasFDerivAt T.symm (I.symm : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) (f y) at hInv
  rw [hfy] at hAinv hR hInv
  refine ⟨T.symm,?_,hAinv,hInv,hL,hR⟩
  have h := hL.self_of_nhds
  rwa [hfy] at h

set_option maxHeartbeats 1300000 in
/-- The repaired reference equation as an analytic germ at any
vertical-axis point. Its value and complete first derivative
match the zero-shear reference, through an actual locally
invertible analytic chart of the original reference. -/
theorem complex_reference_shear_free_germ (m δ ε η : ℝ) (θ z μ ν : ℂ)
    (hD : referenceGaugeD m ν ≠ 0) :
    let p : NewtonParameterizedState := ((θ,0,z),μ,ν)
    let T := complexReferenceGauge m δ
    ∃ F : NewtonParameterizedState→NewtonParameterizedState,
      F p=complexAugmentedReference m 0 ε η p ∧ AnalyticAt ℂ F p ∧
      HasFDerivAt F (complexAugmentedAxisJet m 0 ε θ z) p ∧
      T ∘ F =ᶠ[𝓝 p] complexAugmentedReference m δ ε η ∘ T := by
  dsimp only
  let p : NewtonParameterizedState := ((θ,0,z),μ,ν)
  let T := complexReferenceGauge m δ
  let Q := complexAugmentedReference m δ ε η
  let z' := z-(ε:ℂ)*complexReferenceRadial z-(ε:ℂ)*μ
  let y : NewtonParameterizedState := ((θ+ν,0,z'),μ,ν)
  let I := referenceGaugeEquiv (referenceGaugeSlope m δ ν (θ+ν))
  have hTp : T p=p := complexReferenceGauge_axis m δ θ z μ ν
  have hQp : Q p=y := complexAugmentedReference_axis_value m δ ε η θ z μ ν
  have hQ₀ : complexAugmentedReference m 0 ε η p=y :=
    complexAugmentedReference_axis_value m 0 ε η θ z μ ν
  have hAref : AnalyticAt ℂ Q p :=
    ((complexLiteralReference_analytic m δ ε η) _ (mem_univ _)).prod
      ((ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)).analyticAt p)
  have hTA : AnalyticAt ℂ T p := complexReferenceGauge_analyticAt m δ hD
  let P := Q ∘ T
  have hPp : P p=y := by
    change Q (T p)=y
    rw [hTp,hQp]
  have hAref' : AnalyticAt ℂ Q (T p) := hTp.symm ▸ hAref
  have hPar : AnalyticAt ℂ P p := hAref'.comp hTA
  obtain ⟨inv,hI₀,hIA,hID,_,hG⟩ := complexReferenceGauge_has_analytic_inverse_at_axis m δ (θ+ν) z' μ ν hD
  change inv y=y at hI₀
  let F := inv ∘ P
  have hF₀ : F p=y := by unfold F; rw [Function.comp_apply,hPp,hI₀]
  have hFp : AnalyticAt ℂ F p := by
    have hIA' : AnalyticAt ℂ inv (P p) := hPp.symm ▸ hIA
    exact hIA'.comp hPar
  have hQD : HasFDerivAt Q (complexAugmentedAxisJet m δ ε θ z) (T p) := hTp.symm ▸
    complexAugmentedReference_axis_hasFDerivAt m δ ε η θ z μ ν
  have hPD := hQD.comp p (complexReferenceGauge_axis_hasFDerivAt m δ θ z μ ν hD)
  have hinv : HasFDerivAt inv (I.symm : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) (P p) :=
    hPp.symm ▸ hID
  have hFD := hinv.comp p hPD
  have hLin : (I.symm : NewtonParameterizedState →L[ℂ] NewtonParameterizedState).comp
      ((complexAugmentedAxisJet m δ ε θ z).comp (referenceGaugeLinear (referenceGaugeSlope m δ ν θ))) =
      complexAugmentedAxisJet m 0 ε θ z := by
    rw [complexReferenceGauge_axis_intertwines m δ ε ν θ z hD]
    apply ContinuousLinearMap.ext
    intro v
    change I.symm (I (complexAugmentedAxisJet m 0 ε θ z v))=_
    exact I.symm_apply_apply _
  refine ⟨F,hF₀.trans hQ₀.symm,hFp,hFD.congr_fderiv hLin,?_⟩
  have hPt : Tendsto P (𝓝 p) (𝓝 y) := hPp ▸ hPar.continuousAt.tendsto
  exact hPt.eventually hG

#print axioms complexReferenceGauge_has_analytic_inverse_at_axis
#print axioms complex_reference_shear_free_germ

end
end CoupledNewtonData
end BasinCrisis
