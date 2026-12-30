import NT.Shared.KontsevichIntegrals.Moments
import Mathlib.MeasureTheory.Integral.Pi

namespace KontsevichPotential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def productPDF (w : ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 (w i) (x i)

theorem productPDF_nonneg (w : ι → ℝ≥0) (x : ι → ℝ) : 0 ≤ productPDF w x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem productPDF_integrable (w : ι → ℝ≥0) : Integrable (productPDF w) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i => gaussianPDFReal 0 (w i)) fun i =>
    integrable_gaussianPDFReal 0 (w i)

private theorem indicator_productPDF (w : ι → ℝ≥0) (s : ι → Set ℝ) (x : ι → ℝ) :
    (Set.pi Set.univ s).indicator (productPDF w) x =
      ∏ i, (s i).indicator (gaussianPDFReal 0 (w i)) (x i) := by
  classical
  by_cases h : ∀ i, x i ∈ s i
  · have hx : x ∈ Set.pi Set.univ s := fun i _ => h i
    rw [indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) _).symm
  · have hx : x ∉ Set.pi Set.univ s := fun he => h (fun i => he i (mem_univ i))
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [indicator_of_notMem hx,Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]

/-- The product of the independent normalized Gaussians has the product
density with respect to ordinary Lebesgue measure on the coordinate space. -/
theorem gaussianProduct_eq_withDensity (w : ι → ℝ≥0) (hw : ∀ i, w i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (w i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (productPDF w x)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  let box := Set.pi Set.univ s
  have hb : MeasurableSet box := MeasurableSet.pi countable_univ (fun i _ => hs i)
  have h₀ : 0 ≤ᵐ[volume] box.indicator (productPDF w) :=
    ae_of_all _ fun x => (indicator_nonneg (s := box) (fun y _ => productPDF_nonneg w y)) x
  have h₁ : Integrable (box.indicator (productPDF w)) :=
    (productPDF_integrable w).indicator hb
  calc
    _ = ∫⁻ x in box, ENNReal.ofReal (productPDF w x) := withDensity_apply _ hb
    _ = ∫⁻ x, ENNReal.ofReal (box.indicator (productPDF w) x) := by
      rw [← lintegral_indicator hb]
      congr 1
      funext x
      by_cases hx : x ∈ box <;> simp [hx]
    _ = ENNReal.ofReal (∫ x, box.indicator (productPDF w) x) :=
      (ofReal_integral_eq_lintegral_ofReal h₁ h₀).symm
    _ = ENNReal.ofReal (∏ i, ∫ x in s i, gaussianPDFReal 0 (w i) x) := by
      simp only [box,indicator_productPDF]
      congr 1
      rw [volume_pi]
      rw [integral_fintype_prod_eq_prod (f := fun i => (s i).indicator (gaussianPDFReal 0 (w i)))]
      simp_rw [integral_indicator (hs _)]
    _ = _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
      exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral 0 (hw i) (s i)).symm)

end

#print axioms gaussianProduct_eq_withDensity

end KontsevichPotential
