import NT.DynamicalSystems.BasinCrisis.NewtonGaugeReferenceAmbient
import NT.DynamicalSystems.BasinCrisis.NewtonCompactPhysicalAngleFamily
import NT.DynamicalSystems.BasinCrisis.NewtonSeedHessianNeighborhood
import Mathlib.Analysis.Complex.RealDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

/-- The conjugated reference has the same seed values and first
jets as the literal zero-shear reference along the full vertical
axis. Keep the interval of passive angles explicit. -/
def GaugeAxisReferenceAgreement (B : NewtonDeckAmbient) (m ε η W : ℝ)
    (S : Set ℝ) : Prop :=
  ∀ ν∈S, ∀ θ∈fourierStrip W, ∀ z μ : ℂ,
    let p : NewtonParameterizedState := ((θ,0,z),μ,(ν:ℂ))
    p∈B.tube ∧ B.G p=complexLiteralReference m 0 ε η p ∧
      B.first p=complexReferenceAxisJet m 0 ε θ z

/-- Differentiate the checked comparison along the complex
vertical line. This obtains the complete slow-direction Hessian
column, without a new smallness assumption. -/
theorem GaugeAxisReferenceAgreement.vertical_second
    {B : NewtonDeckAmbient} {m ε η W : ℝ} {S : Set ℝ}
    (hB : GaugeAxisReferenceAgreement B m ε η W S)
    {ν : ℝ} (hν : ν∈S) {θ : ℂ} (hθ : θ∈fourierStrip W) (z μ : ℂ) :
    let p : NewtonParameterizedState := ((θ,0,z),μ,(ν:ℂ))
    B.second p ambientSlowDirection =
      fderiv ℂ (fderiv ℂ (complexLiteralReference m 0 ε η)) p ambientSlowDirection := by
  dsimp only
  let u (y : ℂ) : NewtonParameterizedState := ((θ,0,y),μ,(ν:ℂ))
  let V := literalReferenceDeckAmbient m 0 ε η (univ:Set NewtonParameterizedState) isOpen_univ
    (mapsTo_univ _ _)
  have hu : HasDerivAt u ambientSlowDirection z := by
    exact ((((hasDerivAt_const z θ).prodMk
      ((hasDerivAt_const z (0:ℂ)).prodMk (hasDerivAt_id z))).prodMk
      ((hasDerivAt_const z μ).prodMk (hasDerivAt_const z (ν:ℂ)))))
  have h₁ : HasDerivAt (B.first ∘ u) (B.second (u z) ambientSlowDirection) z :=
    ((B.first_analytic _ (hB ν hν θ hθ z μ).1).differentiableAt.hasFDerivAt.comp_hasDerivAt z hu)
  have h₂ : HasDerivAt (V.first ∘ u) (V.second (u z) ambientSlowDirection) z :=
    ((V.first_analytic _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hu)
  have hEq : B.first ∘ u = V.first ∘ u := funext fun y =>
    (hB ν hν θ hθ y μ).2.2.trans
      (complexLiteralReference_axis_deriv m 0 ε η θ y μ (ν:ℂ)).fderiv.symm
  rw [hEq] at h₁
  exact h₁.unique h₂

set_option synthInstance.maxHeartbeats 500000 in
set_option maxSynthPendingDepth 40 in
set_option maxHeartbeats 1800000 in
/-- Differentiating the first-jet comparison along the real
parameter interval gives a zero angular Hessian column in the
gauged reference at every interior seed. -/
theorem GaugeAxisReferenceAgreement.angular_second
    {B : NewtonDeckAmbient} {m ε η W : ℝ} {S : Set ℝ}
    (hB : GaugeAxisReferenceAgreement B m ε η W S)
    {ν : ℝ} (hν : S∈𝓝 ν) {θ : ℂ} (hθ : θ∈fourierStrip W) (z μ : ℂ) :
    B.second (((θ,0,z),μ,(ν:ℂ)):NewtonParameterizedState) newtonAmbientAngleUnit = 0 := by
  let u (β : ℂ) : NewtonParameterizedState := ((θ,0,z),μ,β)
  have hu : HasDerivAt u newtonAmbientAngleUnit (ν:ℂ) := by
    exact (((hasDerivAt_const (ν:ℂ) ((θ,0,z):NewtonFrameVec)).prodMk
      ((hasDerivAt_const (ν:ℂ) μ).prodMk (hasDerivAt_id (ν:ℂ)))))
  have hν₀ : ν∈S := mem_of_mem_nhds hν
  have hh : HasDerivAt (B.first ∘ u) (B.second (u ν) newtonAmbientAngleUnit) (ν:ℂ) :=
    ((B.first_analytic _ (hB ν hν₀ θ hθ z μ).1).differentiableAt.hasFDerivAt.comp_hasDerivAt (ν:ℂ) hu)
  have hreal : HasDerivAt (fun β : ℝ => (B.first ∘ u) (β:ℂ))
      (B.second (u ν) newtonAmbientAngleUnit) ν := by
    have h := (hh.complexToReal_fderiv').comp_hasDerivAt ν Complex.ofRealCLM.hasDerivAt
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,Complex.one_re,
      Complex.one_im,one_smul,zero_smul,smul_zero,add_zero] using h
  have hEq : (fun _ : ℝ => complexReferenceAxisJet m 0 ε θ z) =ᶠ[𝓝 ν]
      (fun β : ℝ => (B.first ∘ u) (β:ℂ)) := by
    filter_upwards [show ∀ᶠ β in 𝓝 ν, β∈S from hν] with β hβ
    exact (hB β hβ θ hθ z μ).2.2.symm
  exact hreal.unique ((hasDerivAt_const ν (complexReferenceAxisJet m 0 ε θ z)).congr_of_eventuallyEq hEq.symm)

theorem reference_zero_shear_angle_column (m ε : ℝ) (θ z : ℂ) :
    complexReferenceAxisJet m 0 ε θ z newtonAmbientAngleUnit=newtonTangentUnit := by
  change ((0:ℂ)+1+complexReferenceShear 0 θ*0,(m:ℂ)*0,
    (1-(ε:ℂ)*complexReferenceRadialDerivative z)*0-(ε:ℂ)*0) = _
  simp [newtonTangentUnit]

theorem complexReferenceGauge_has_exact_analytic_seed_tests {m : ℝ} (hm : 1 < m)
    (δ ε η W lo hi : ℝ) :
    ∃ B : NewtonDeckAmbient, NewtonAmbientReal B ∧ GaugeAxisReferenceAgreement B m ε η W (Icc lo hi) ∧
      (∀ p∈B.tube, complexReferenceGauge m δ (B.G p,p.2)=
        complexAugmentedReference m δ ε η (complexReferenceGauge m δ p)) ∧
      ∀ ν∈Ioo lo hi, ∀ θ∈fourierStrip W,
        let p := newtonSeedInput ν θ
        B.G p = complexLiteralReference m 0 ε η p ∧
        B.first p newtonAmbientAngleUnit = newtonTangentUnit ∧
        B.second p newtonAmbientAngleUnit = 0 ∧
        B.second p ambientSlowDirection ambientFastDirection = 0 ∧
        B.second p ambientSlowDirection ambientSlowDirection = (0,0,-(2*(ε:ℂ))) := by
  obtain ⟨B,hReal,hConj,hB⟩ := complexReferenceGauge_reference_ambient hm δ ε η W
    (isCompact_Icc (a:=lo) (b:=hi))
  refine ⟨B,hReal,hB,hConj,?_⟩
  intro ν hν θ hθ
  dsimp only
  have hAgree : GaugeAxisReferenceAgreement B m ε η W (Icc lo hi) := hB
  have hν' : ν∈Icc lo hi := Ioo_subset_Icc_self hν
  have hνN : Icc lo hi∈𝓝 ν := mem_of_superset (isOpen_Ioo.mem_nhds hν) Ioo_subset_Icc_self
  have hS := hAgree.vertical_second hν' hθ 0 0
  refine ⟨(hB ν hν' θ hθ 0 0).2.1,?_,hAgree.angular_second hνN hθ 0 0,?_,?_⟩
  · rw [show B.first (newtonSeedInput ν θ)=complexReferenceAxisJet m 0 ε θ 0 from (hB ν hν' θ hθ 0 0).2.2]
    exact reference_zero_shear_angle_column m ε θ 0
  · exact (congrArg (fun g : NewtonParameterizedState→L[ℂ] NewtonFrameVec => g ambientFastDirection)
      hS).trans ((literalReferenceHessian_vertical m 0 ε η ν θ univ isOpen_univ
        (mapsTo_univ _ _) (mem_univ _)).1)
  · exact (congrArg (fun g : NewtonParameterizedState→L[ℂ] NewtonFrameVec => g ambientSlowDirection)
      hS).trans ((literalReferenceHessian_vertical m 0 ε η ν θ univ isOpen_univ
        (mapsTo_univ _ _) (mem_univ _)).2)

#print axioms GaugeAxisReferenceAgreement.vertical_second
#print axioms GaugeAxisReferenceAgreement.angular_second
#print axioms complexReferenceGauge_has_exact_analytic_seed_tests

end
end CoupledNewtonData
end BasinCrisis
