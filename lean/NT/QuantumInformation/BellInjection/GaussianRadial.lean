import NT.QuantumInformation.BellInjection.SphereMeasure
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory ProbabilityTheory Set WithLp Metric
open scoped Classical BigOperators ENNReal NNReal
namespace FastScramblers
noncomputable section

lemma measurePreserving_withDensity_comp {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {e : S → T} {μ : Measure S} {ν : Measure T} (he : MeasurePreserving e μ ν)
    {w : T → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving e (μ.withDensity (w ∘ e)) (ν.withDensity w) := by
  refine ⟨he.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply he.measurable hs,withDensity_apply _ (he.measurable hs),withDensity_apply _ hs,
    ← he.map_eq,setLIntegral_map hs hw he.measurable]
  rfl

/-- Product density of independent standard real Gaussians, identified
on the finite-coordinate rectangles. -/
theorem pi_standardGaussian_density (I : Type*) [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) =
      (volume : Measure (I → ℝ)).withDensity (fun x => ∏ i,gaussianPDF 0 1 (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  let ν (i : I) : Measure ℝ := (volume : Measure ℝ).restrict (s i)
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  have hf (i : I) : Integrable f (ν i) := (integrable_gaussianPDFReal _ _).integrableOn
  have hn (x : I → ℝ) : 0 ≤ ∏ i,f (x i) :=
    Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  calc
    (∫⁻ x : I → ℝ,∏ i,gaussianPDF 0 1 (x i) ∂(Measure.pi ν)) =
        ENNReal.ofReal (∫ x : I → ℝ,∏ i,f (x i) ∂(Measure.pi ν)) := by
      simp_rw [gaussianPDF_def,← ENNReal.ofReal_prod_of_nonneg
        (fun i _ => gaussianPDFReal_nonneg (0:ℝ) (1:ℝ≥0) _)]
      exact (ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
        (Filter.Eventually.of_forall hn)).symm
    _ = ∏ i,ENNReal.ofReal (∫ x,f x ∂ν i) := by
      rw [integral_fintype_prod_eq_prod (f := fun _ : I => f)]
      exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [ofReal_integral_eq_lintegral_ofReal (hf i)
        (Filter.Eventually.of_forall (gaussianPDFReal_nonneg _ _)),
        gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0),withDensity_apply _ (hs i)]
      rfl

/-- The standard Gaussian's density with respect to volume depends
only on the Euclidean radius. -/
def standardRadialProfile (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / Real.sqrt (2*Real.pi))^n * Real.exp (-r^2/2))

lemma standardRadialProfile_measurable (n : ℕ) : Measurable (standardRadialProfile n) := by
  unfold standardRadialProfile
  fun_prop

lemma standardRadialProfile_coords {I : Type*} [Fintype I] (x : I → ℝ) :
    (∏ i,gaussianPDF 0 1 (x i)) =
      standardRadialProfile (Fintype.card I) ‖(toLp 2 x : EuclideanSpace ℝ I)‖ := by
  rw [standardRadialProfile,EuclideanSpace.real_norm_sq_eq]
  simp only [gaussianPDF_def,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
    ← Finset.sum_div,Finset.sum_neg_distrib,one_div]

theorem stdGaussian_euclidean_radial (I : Type*) [Fintype I] :
    stdGaussian (EuclideanSpace ℝ I) =
      (volume : Measure (EuclideanSpace ℝ I)).withDensity
        (fun x => standardRadialProfile (Fintype.card I) ‖x‖) := by
  rw [← map_pi_eq_stdGaussian,pi_standardGaussian_density]
  have he := measurePreserving_withDensity_comp (PiLp.volume_preserving_toLp I)
    ((standardRadialProfile_measurable (Fintype.card I)).comp (continuous_norm.measurable))
  have hm := he.map_eq
  change (volume.withDensity (fun x : I → ℝ =>
    standardRadialProfile (Fintype.card I) ‖(toLp 2 x : EuclideanSpace ℝ I)‖)).map (toLp 2) =
      volume.withDensity (fun x : EuclideanSpace ℝ I => standardRadialProfile (Fintype.card I) ‖x‖) at hm
  rw [← hm]
  congr 2
  funext x
  exact standardRadialProfile_coords x

section space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_radial :
    stdGaussian E = (volume : Measure E).withDensity
      (fun x => standardRadialProfile (Module.finrank ℝ E) ‖x‖) := by
  let I := Fin (Module.finrank ℝ E)
  let u : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] E :=
    (EuclideanSpace.basisFun I ℝ).equiv (stdOrthonormalBasis ℝ E) (Equiv.refl I)
  have he := measurePreserving_withDensity_comp u.measurePreserving
    ((standardRadialProfile_measurable (Module.finrank ℝ E)).comp (continuous_norm.measurable))
  have hm := he.map_eq
  change (volume.withDensity (fun x : EuclideanSpace ℝ I =>
      standardRadialProfile (Module.finrank ℝ E) ‖u x‖)).map u =
        volume.withDensity (fun x : E => standardRadialProfile (Module.finrank ℝ E) ‖x‖) at hm
  rw [← hm,← stdGaussian_map u,stdGaussian_euclidean_radial]
  congr 2
  funext x
  simp [I,u.norm_map]

end space

#print axioms pi_standardGaussian_density
#print axioms stdGaussian_radial

end
end FastScramblers
