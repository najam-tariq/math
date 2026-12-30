import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace LastLasso

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section

private theorem raw_tail_first_moment (a : ℝ) :
    (∫ x : ℝ in Ioi a, x*Real.exp (-(1/2:ℝ)*x^2))=Real.exp (-(1/2:ℝ)*a^2) := by
  let f (x : ℝ) := -Real.exp (-(1/2:ℝ)*x^2)
  have hd (x : ℝ) : HasDerivAt f (x*Real.exp (-(1/2:ℝ)*x^2)) x := by
    unfold f
    convert (((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp.neg) using 1 <;> ring
  have hint : IntegrableOn (fun x : ℝ => x*Real.exp (-(1/2:ℝ)*x^2)) (Ioi a) :=
    (integrable_mul_exp_neg_mul_sq (b:=1/2) (by norm_num)).integrableOn
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => -(1/2:ℝ)*x^2) atTop atBot :=
      (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop_of_neg (by norm_num)
    simpa [f] using (Real.tendsto_exp_atBot.comp hpow).neg
  simpa [f] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hint hlim

/-- The first normal moment above a cut is the Gaussian density at
that cut. This evaluates the switching contribution without invoking
a differentiability identity for the discontinuous fit. -/
theorem standardGaussian_tail_first_moment (a : ℝ) :
    (∫ x : ℝ in Ioi a, x ∂(gaussianReal 0 1))=gaussianPDFReal 0 1 a := by
  rw [← integral_indicator measurableSet_Ioi]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • (Ioi a).indicator (fun x => x) x) =
      (Ioi a).indicator (fun x => gaussianPDFReal 0 1 x*x) := by
    funext x
    by_cases hx : x∈Ioi a <;> simp [hx,smul_eq_mul]
  rw [he,integral_indicator measurableSet_Ioi]
  have hp (x : ℝ) :
      gaussianPDFReal 0 1 x= (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)*x^2) := by
    norm_num [gaussianPDFReal,div_eq_mul_inv]
    exact Or.inl (mul_comm _ _)

  simp_rw [hp]
  simp_rw [show ∀ x : ℝ, (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)*x^2)*x =
      (Real.sqrt (2*Real.pi))⁻¹ * (x*Real.exp (-(1/2:ℝ)*x^2)) by intro x; ring]
  rw [integral_const_mul,raw_tail_first_moment]

theorem switch_tail_positive :
    0 < ∫ x : ℝ in Ioi (-1:ℝ), x ∂(gaussianReal 0 1) := by
  rw [standardGaussian_tail_first_moment]
  exact gaussianPDFReal_pos _ _ _ (by norm_num)

#print axioms standardGaussian_tail_first_moment

end
end LastLasso
