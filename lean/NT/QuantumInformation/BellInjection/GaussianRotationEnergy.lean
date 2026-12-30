import NT.QuantumInformation.BellInjection.GaussianRotation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma gaussianRotatePair_hasDerivAt (p : E×E) (t : ℝ) :
    HasDerivAt (fun s => (gaussianRotatePair s p).1) (gaussianRotatePair t p).2 t := by
  exact ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)

lemma stdGaussian_lintegral_sq_dual (L : StrongDual ℝ E) :
    (∫⁻ x,ENNReal.ofReal ((L x)^2) ∂stdGaussian E) = ENNReal.ofReal (‖L‖^2) := by
  have hL : MemLp (fun x => L x) 2 (stdGaussian E) := L.comp_memLp' IsGaussian.memLp_two_id
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (L x)),stdGaussian_integral_sq_dual]

/-- A measurable field of linear forms retains its exact integrated
directional energy under the Gaussian rotation, with the tangent
component integrated out by independence. -/
theorem gaussianRotation_directionalEnergy (D : E → StrongDual ℝ E) (hD : Measurable D) (t : ℝ) :
    (∫⁻ p : E×E,ENNReal.ofReal ((D (gaussianRotatePair t p).1 (gaussianRotatePair t p).2)^2)
      ∂((stdGaussian E).prod (stdGaussian E))) =
    ∫⁻ x,ENNReal.ofReal (‖D x‖^2) ∂stdGaussian E := by
  let F : E×E → ℝ≥0∞ := fun p => ENNReal.ofReal ((D p.1 p.2)^2)
  have ha : Continuous (fun z : (StrongDual ℝ E)×E => z.1 z.2) := by fun_prop
  have hf : Measurable F :=
    ((ha.measurable.comp ((hD.comp measurable_fst).prodMk measurable_snd)).pow_const _).ennreal_ofReal
  have hr := gaussianRotatePair_preserving (E := E) t
  change (∫⁻ p,F (gaussianRotatePair t p) ∂((stdGaussian E).prod (stdGaussian E))) = _
  rw [← lintegral_map hf hr.measurable,hr.map_eq,lintegral_prod F hf.aemeasurable]
  exact lintegral_congr (fun x => stdGaussian_lintegral_sq_dual (D x))

/-- The derivative field of an L-Lipschitz real observable costs at
most L² after the independent Gaussian tangent is integrated out. -/
theorem gaussianRotation_lipschitz_energy_le {f : E → ℝ} {L : ℝ≥0} (h : LipschitzWith L f)
    (t : ℝ) :
    (∫⁻ p : E×E,ENNReal.ofReal
      ((fderiv ℝ f (gaussianRotatePair t p).1 (gaussianRotatePair t p).2)^2)
      ∂((stdGaussian E).prod (stdGaussian E))) ≤ (L:ℝ≥0∞)^2 := by
  rw [gaussianRotation_directionalEnergy (fderiv ℝ f) (measurable_fderiv ℝ f) t]
  calc
    _ ≤ ∫⁻ _ : E,(L:ℝ≥0∞)^2 ∂stdGaussian E := by
      apply lintegral_mono
      intro x
      have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
      exact (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) L.coe_nonneg).mpr hn)).trans_eq
        (by simp [ENNReal.ofReal_pow L.coe_nonneg])
    _ = _ := by simp

/-- The squared difference of independent copies is twice the variance.
This identifies the endpoints of the Gaussian rotation with the
variance of the original observable. -/
theorem iid_integral_sq_sub_eq_twice_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ z : Ω×Ω,(f z.1-f z.2)^2 ∂μ.prod μ) = 2*variance f μ := by
  let g := fun x => (f x)^2
  let a := ∫ x,g x ∂μ
  let b := ∫ x,f x ∂μ
  let C := fun z : Ω×Ω => f z.1*f z.2
  have h₁ : Integrable (fun z : Ω×Ω => g z.1) (μ.prod μ) :=
    (measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable hf.integrable_sq
  have h₂ : Integrable (fun z : Ω×Ω => g z.2) (μ.prod μ) :=
    (measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable hf.integrable_sq
  have hi := hf.integrable (by norm_num)
  have hC : Integrable C (μ.prod μ) := hi.mul_prod hi
  have ha₁ : (∫ z : Ω×Ω,g z.1 ∂μ.prod μ)=a := by simp [integral_fun_fst,a]
  have ha₂ : (∫ z : Ω×Ω,g z.2 ∂μ.prod μ)=a := by simp [integral_fun_snd,a]
  have hb₁ : (∫ z : Ω×Ω,C z ∂μ.prod μ)=b*b := integral_prod_mul f f
  have hb₂ : (∫ z : Ω×Ω,(2:ℝ)*C z ∂μ.prod μ)=2*(b*b) :=
    (integral_const_mul (2:ℝ) C).trans (congrArg (fun r : ℝ => 2*r) hb₁)
  calc
    _ = ∫ z : Ω×Ω,(g z.1+g z.2)-(2:ℝ)*C z ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by unfold g C; ring
    _ = (∫ z : Ω×Ω,g z.1+g z.2 ∂μ.prod μ) - (∫ z : Ω×Ω,(2:ℝ)*C z ∂μ.prod μ) :=
      integral_sub (h₁.add h₂) (hC.const_mul 2)
    _ = a+a-2*(b*b) := by
      have hAdd : (∫ z : Ω×Ω,g z.1+g z.2 ∂μ.prod μ) =
          (∫ z : Ω×Ω,g z.1 ∂μ.prod μ)+(∫ z : Ω×Ω,g z.2 ∂μ.prod μ) := integral_add h₁ h₂
      rw [hAdd,ha₁,ha₂,hb₂]
    _ = _ := by
      rw [variance_eq_sub hf]
      change _ = 2*(a-b^2)
      ring

#print axioms iid_integral_sq_sub_eq_twice_variance
#print axioms gaussianRotatePair_hasDerivAt
#print axioms gaussianRotation_directionalEnergy
#print axioms gaussianRotation_lipschitz_energy_le

end
end FastScramblers
