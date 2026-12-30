import Witness.LanfordWienerTailColumns
import Witness.LanfordColumnPolynomials

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology NNReal BigOperators Polynomial
noncomputable section

theorem wienerComp_sub_outer {H₁ H₂ Z : WienerCoeffs} (hZ : ‖Z‖≤1) :
    wienerComp (H₁-H₂) Z=wienerComp H₁ Z-wienerComp H₂ Z := by
  unfold wienerComp
  simp only [lp.coeFn_sub,Pi.sub_apply,sub_smul]
  exact (wienerComp_terms_norm_summable H₁ Z hZ).of_norm.tsum_sub
    (wienerComp_terms_norm_summable H₂ Z hZ).of_norm

theorem wienerComp_zero_outer (Z : WienerCoeffs) : wienerComp 0 Z=0 := by
  simp only [wienerComp,lp.coeFn_zero,Pi.zero_apply,zero_smul,tsum_zero]

/-- Lipschitz variation in the inner substitution; the
outer coefficient sequence has only an l1 premise. -/
theorem wienerComp_inner_sub_norm_le {H Z W : WienerCoeffs} {R : ℝ}
    (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1) :
    ‖wienerComp H Z-wienerComp H W‖ ≤
      ((1/(1-R))*(∑' n, |H (n+1)|))*‖Z-W‖ := by
  let γ := fun t : ℝ => W+t • (Z-W)
  let G := fun t : ℝ => wienerComp H (γ t)
  have hDom (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖γ t‖≤R := by
    have hW' : W∈Metric.closedBall (0:WienerCoeffs) R := by simpa [Metric.mem_closedBall]
    have hZ' : Z∈Metric.closedBall (0:WienerCoeffs) R := by simpa [Metric.mem_closedBall]
    have hh := (convex_closedBall (0:WienerCoeffs) R).add_smul_sub_mem hW' hZ' ht
    simpa [γ,Metric.mem_closedBall] using hh
  let G' := fun t : ℝ => wienerMul (wienerCompInnerDerivative H (γ t)) (Z-W)
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivWithinAt G (G' t) (Icc (0:ℝ) 1) t := by
    have hγ : HasDerivAt γ (Z-W) t := by
      simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (Z-W)).const_add W
    have hh := wienerComp_hasDerivAt (hasDerivAt_const t H) hγ ((hDom t ht).trans_lt hR)
    simpa only [G,G',wienerComp_zero_outer,zero_add] using hh.hasDerivWithinAt
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖G' t‖ ≤ ((1/(1-R))*(∑' n, |H (n+1)|))*‖Z-W‖ :=
    (wienerMul_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right (wienerCompInnerDerivative_norm_le (hDom t (Ico_subset_Icc_self ht)) hR)
        (norm_nonneg _))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [G,γ,add_comm W] using hh

/-- Vary both inputs around a fixed reference series. -/
theorem wienerComp_reference_variation {H K Z W : WienerCoeffs} {R : ℝ}
    (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1) :
    ‖wienerComp H Z-wienerComp K W‖ ≤
      ‖H-K‖+((1/(1-R))*(∑' n, |K (n+1)|))*‖Z-W‖ := by
  have he : wienerComp H Z-wienerComp K W =
      wienerComp (H-K) Z+(wienerComp K Z-wienerComp K W) := by
    rw [wienerComp_sub_outer (hZ.trans hR.le)]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (wienerComp_norm_le _ _ (hZ.trans hR.le))
    (wienerComp_inner_sub_norm_le hZ hW hR))

theorem wienerCompInnerDerivative_sub_outer {H₁ H₂ Z : WienerCoeffs} (hZ : ‖Z‖<1) :
    wienerCompInnerDerivative (H₁-H₂) Z =
      wienerCompInnerDerivative H₁ Z-wienerCompInnerDerivative H₂ Z := by
  unfold wienerCompInnerDerivative
  simp only [lp.coeFn_sub,Pi.sub_apply,mul_sub,sub_smul]
  exact (wienerCompInnerDerivative_terms_norm_summable H₁ Z hZ).of_norm.tsum_sub
    (wienerCompInnerDerivative_terms_norm_summable H₂ Z hZ).of_norm

/-- For a fixed polynomial reference, variation of the
inner derivative separates the full coefficient error
from the variation of one finite derivative polynomial. -/
theorem wienerCompInnerDerivative_reference_variation
    {H Z W : WienerCoeffs} {P : ℚ[X]} {R : ℝ}
    (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1) :
    ‖wienerCompInnerDerivative H Z-wienerCompInnerDerivative (lanfordRatWiener P) W‖ ≤
      (1/(1-R))*‖H-lanfordRatWiener P‖ +
        ((1/(1-R))*(∑' n, |lanfordRatWiener P.derivative (n+1)|))*‖Z-W‖ := by
  let K := lanfordRatWiener P
  let K' := lanfordRatWiener P.derivative
  have he : wienerCompInnerDerivative H Z-wienerCompInnerDerivative K W =
      wienerCompInnerDerivative (H-K) Z + (wienerComp K' Z-wienerComp K' W) := by
    rw [wienerCompInnerDerivative_sub_outer (hZ.trans_lt hR)]
    have h₁ : wienerComp K' Z=wienerCompInnerDerivative K Z := lanfordRatWiener_derivative_eval _ _
    have h₂ : wienerComp K' W=wienerCompInnerDerivative K W := lanfordRatWiener_derivative_eval _ _
    rw [h₁,h₂]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (wienerComp_inner_sub_norm_le hZ hW hR))
  refine (wienerCompInnerDerivative_norm_le hZ hR).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity [sub_pos.mpr hR])
  rw [wiener_norm_tail_eq (H-K)]
  exact le_add_of_nonneg_left (abs_nonneg _)

#print axioms wienerComp_inner_sub_norm_le
#print axioms wienerComp_reference_variation
#print axioms wienerCompInnerDerivative_reference_variation

end
end FeigenbaumTangency
