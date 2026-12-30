import NT.QuantumInformation.BellInjection.GaussianRadial
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianDamping (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x‖^2/2))

lemma gaussianDamping_measurable : Measurable (gaussianDamping : E → ℝ≥0∞) := by
  unfold gaussianDamping
  fun_prop

lemma radialDensity_lintegral :
    (∫⁻ x : E,standardRadialProfile (Module.finrank ℝ E) ‖x‖)=1 := by
  have h := congrArg (fun μ : Measure E => μ Set.univ) (stdGaussian_radial (E := E))
  change (stdGaussian E) Set.univ =
    (volume.withDensity (fun x : E => standardRadialProfile (Module.finrank ℝ E) ‖x‖)) Set.univ at h
  rw [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h.symm

/-- Exact radial Laplace moment for the standard Gaussian at 1/2.
The computation is just a dilation of its normalized radial density. -/
theorem stdGaussian_damping_lintegral :
    (∫⁻ x : E,gaussianDamping x ∂stdGaussian E) =
      ENNReal.ofReal (((Real.sqrt 2)^Module.finrank ℝ E)⁻¹) := by
  let n := Module.finrank ℝ E
  let w := fun x : E => standardRadialProfile n ‖x‖
  let c := Real.sqrt 2
  have hc : 0<c := Real.sqrt_pos.mpr (by norm_num)
  have hw : Measurable w := (standardRadialProfile_measurable n).comp continuous_norm.measurable
  have hd : ∀ x : E,w x*gaussianDamping x=w (c • x) := by
    intro x
    have hcs : c^2=2 := Real.sq_sqrt (by norm_num)
    simp only [w,gaussianDamping,standardRadialProfile,norm_smul,Real.norm_of_nonneg hc.le]
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add,mul_pow,hcs]
    congr 2
    ring
  rw [stdGaussian_radial,lintegral_withDensity_eq_lintegral_mul _ hw gaussianDamping_measurable]
  change (∫⁻ x,w x*gaussianDamping x) = _
  have he : (∫⁻ x,w x*gaussianDamping x)=(∫⁻ x,w (c • x)) := lintegral_congr hd
  rw [he]
  have hsmul : Measurable (fun x : E => c • x) := (continuous_const_smul c).measurable
  rw [← lintegral_map hw hsmul,Measure.map_addHaar_smul volume hc.ne',lintegral_smul_measure]
  change ENNReal.ofReal |(c^n)⁻¹| * (∫⁻ x,w x) = _
  rw [show (∫⁻ x,w x)=1 from radialDensity_lintegral, mul_one,abs_of_nonneg (by positivity)]

lemma exp_quarter_le_sqrt_two : Real.exp (1/4)≤Real.sqrt 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h
  apply (sq_le_sq₀ (Real.exp_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num),pow_two,← Real.exp_add,← Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact Real.exp_le_exp.mpr (by linarith)

lemma gaussian_smallRadius_ratio (n : ℕ) (hn : 0<n) :
    (((Real.sqrt 2)^n)⁻¹)/Real.exp (-(n:ℝ)/8) ≤ 8/(n:ℝ) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hE : Real.exp ((n:ℝ)/4) ≤ (Real.sqrt 2)^n := by
    have h := pow_le_pow_left₀ (Real.exp_nonneg _) exp_quarter_le_sqrt_two n
    rwa [← Real.exp_nat_mul,show (n:ℝ)*(1/4)=n/4 by ring] at h
  calc
    _ ≤ (Real.exp ((n:ℝ)/4))⁻¹/Real.exp (-(n:ℝ)/8) :=
      div_le_div_of_nonneg_right
        ((inv_le_inv₀ (by positivity : 0 < (Real.sqrt 2)^n) (Real.exp_pos _)).mpr hE)
        (Real.exp_nonneg _)
    _ = Real.exp (-(n:ℝ)/8) := by
      rw [← Real.exp_neg,← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := by
      rw [show -(n:ℝ)/8 = -((n:ℝ)/8) by ring,Real.exp_neg,
        show (8:ℝ)/n=((n:ℝ)/8)⁻¹ by field_simp]
      apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      linarith [Real.add_one_le_exp ((n:ℝ)/8)]

/-- Radius rejection costs at most 8/m if the cutoff is sqrt(m)/2.
This avoids needing a lower bound on a Gaussian radius on every sample. -/
theorem stdGaussian_smallRadius_le {n : ℕ} (hn : 0<n) (hnE : Module.finrank ℝ E=n) :
    (stdGaussian E) {x : E | ‖x‖^2 ≤ (n:ℝ)/4} ≤ ENNReal.ofReal (8/(n:ℝ)) := by
  let k := ENNReal.ofReal (Real.exp (-(n:ℝ)/8))
  have hk : k≠0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hk' : k≠∞ := ENNReal.ofReal_ne_top
  have hset : {x : E | ‖x‖^2 ≤ (n:ℝ)/4} ⊆ {x | k ≤ gaussianDamping x} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      change ‖x‖^2 ≤ (n:ℝ)/4 at hx
      linarith))
  calc
    _ ≤ (stdGaussian E) {x | k ≤ gaussianDamping x} := measure_mono hset
    _ ≤ (∫⁻ x,gaussianDamping x ∂stdGaussian E)/k :=
      meas_ge_le_lintegral_div gaussianDamping_measurable.aemeasurable hk hk'
    _ ≤ _ := by
      rw [stdGaussian_damping_lintegral,hnE]
      change ENNReal.ofReal (((Real.sqrt 2)^n)⁻¹)/ENNReal.ofReal (Real.exp (-(n:ℝ)/8)) ≤ _
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      exact ENNReal.ofReal_le_ofReal (gaussian_smallRadius_ratio n hn)

#print axioms stdGaussian_damping_lintegral
#print axioms stdGaussian_smallRadius_le

end
end FastScramblers
