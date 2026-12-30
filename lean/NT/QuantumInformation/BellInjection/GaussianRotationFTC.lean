import NT.QuantumInformation.BellInjection.GaussianRotationEnergy
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal Topology
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma gaussianRotatePair_fst_lipschitz (p : E×E) :
    LipschitzWith (‖p.1‖₊+‖p.2‖₊) (fun t => (gaussianRotatePair t p).1) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro t u
  rw [dist_eq_norm]
  have hc := (lipschitzWith_iff_dist_le_mul.mp Real.lipschitzWith_cos) t u
  have hs := (lipschitzWith_iff_dist_le_mul.mp Real.lipschitzWith_sin) t u
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc hs
  change ‖(Real.cos t • p.1+Real.sin t • p.2)-(Real.cos u • p.1+Real.sin u • p.2)‖ ≤
    (‖p.1‖+‖p.2‖)*dist t u
  rw [add_sub_add_comm,← sub_smul,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ dist t u*‖p.1‖+dist t u*‖p.2‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _ = _ := by ring

lemma stdGaussian_absolutelyContinuous_volume : stdGaussian E ≪ (volume : Measure E) := by
  rw [stdGaussian_radial]
  exact withDensity_absolutelyContinuous _ _

lemma gaussianRotatePair_fst_preserving (t : ℝ) :
    MeasurePreserving (fun p : E×E => (gaussianRotatePair t p).1)
      ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) :=
  (measurePreserving_fst (μ := stdGaussian E) (ν := stdGaussian E)).comp
    (gaussianRotatePair_preserving t)

lemma gaussian_arc_ae_differentiable {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∀ᵐ p : E×E ∂(stdGaussian E).prod (stdGaussian E), ∀ᵐ t : ℝ,
      DifferentiableAt ℝ f (gaussianRotatePair t p).1 := by
  have h₀ : ∀ᵐ x : E ∂stdGaussian E,DifferentiableAt ℝ f x :=
    (hf.ae_differentiableAt (μ := (volume : Measure E))).filter_mono
      stdGaussian_absolutelyContinuous_volume.ae_le
  have ht (t : ℝ) : ∀ᵐ p : E×E ∂(stdGaussian E).prod (stdGaussian E),
      DifferentiableAt ℝ f (gaussianRotatePair t p).1 := by
    have H := gaussianRotatePair_fst_preserving (E := E) t
    apply ae_of_ae_map H.measurable.aemeasurable
    rw [H.map_eq]
    exact h₀
  have hm : Measurable (fun z : (E×E)×ℝ => (gaussianRotatePair z.2 z.1).1) := by
    unfold gaussianRotatePair
    fun_prop
  have hs : MeasurableSet {z : (E×E)×ℝ | DifferentiableAt ℝ f (gaussianRotatePair z.2 z.1).1} :=
    (measurableSet_of_differentiableAt ℝ f).preimage hm
  apply (Measure.ae_ae_comm (p := fun p t => DifferentiableAt ℝ f (gaussianRotatePair t p).1) hs).mpr
  exact Filter.Eventually.of_forall ht

/-- Fundamental theorem of calculus along almost every Gaussian
rotation path for an arbitrary Lipschitz scalar observable. The
almost-everywhere derivative in the integrand is the Gaussian
tangent used in the energy calculation. -/
theorem gaussian_arc_gradient_integral {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∀ᵐ p : E×E ∂(stdGaussian E).prod (stdGaussian E),
      (∫ t in (0:ℝ)..(Real.pi/2),
        fderiv ℝ f (gaussianRotatePair t p).1 (gaussianRotatePair t p).2) =
          f p.2-f p.1 := by
  filter_upwards [gaussian_arc_ae_differentiable hf] with p hp
  let g := fun t : ℝ => f (gaussianRotatePair t p).1
  have hl := hf.comp (gaussianRotatePair_fst_lipschitz p)
  have hg : AbsolutelyContinuousOnInterval g 0 (Real.pi/2) :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  calc
    _ = ∫ t in (0:ℝ)..(Real.pi/2),deriv g t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hp] with t ht _
      exact (HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt (gaussianRotatePair_hasDerivAt p t)).deriv.symm
    _ = g (Real.pi/2)-g 0 := hg.integral_deriv_eq_sub
    _ = _ := by simp [g,gaussianRotatePair]

#print axioms gaussian_arc_ae_differentiable
#print axioms gaussian_arc_gradient_integral

end
end FastScramblers
