import NT.DynamicalSystems.BasinCrisis.NewtonLiteralConjugacyTransport

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem coupled_slow_vector (t : NewtonFrameVec) (ht : t.1 ≠ 0) (P u : ℂ) :
    newtonCoupledFrame t ht P u newtonSlowUnit = (0,P*Complex.exp u,Complex.exp u) := by
  change (0*t.1,0*t.2.1+(0+P*(Complex.exp u*1)),0*t.2.2+Complex.exp u*1) = _
  simp

/-- The shifted slow column is read from the respective translated
slope and log scale. The tangent itself cancels from this column. -/
theorem NewtonOldState.conjugacyDataAt_shiftedSlowVector {R S T U α μ ν : ℝ}
    {I : NewtonAdmissiblePath R} {h : S < R} (X : NewtonOldState I h α)
    (hT : T ≤ S) (hU : U ≤ T) (p : NewtonDirections (NewtonAnalytic T)) (z : fourierStrip U) :
    (X.conjugacyDataAt hT hU μ ν p).shiftedSlowVector z =
      let B := X.input.restrict (hU.trans hT)
      (0,B.tiltShift.val z*Complex.exp (B.logShift.val z),Complex.exp (B.logShift.val z)) :=
  coupled_slow_vector _ _ _ _

private theorem exp_difference_from_inverse {u v : ℂ} (hu : ‖Complex.exp u‖ ≤ 2) (hv : ‖Complex.exp v‖ ≤ 2) :
    ‖Complex.exp u-Complex.exp v‖ ≤ 4*‖Complex.exp (-u)-Complex.exp (-v)‖ := by
  let x := Complex.exp u
  let y := Complex.exp v
  have hx : x ≠ 0 := Complex.exp_ne_zero u
  have hy : y ≠ 0 := Complex.exp_ne_zero v
  have he : x-y = (x*y)*(y⁻¹-x⁻¹) := by field_simp <;> ring
  rw [Complex.exp_neg,Complex.exp_neg]
  change ‖x-y‖ ≤ 4*‖x⁻¹-y⁻¹‖
  rw [he,norm_sub_rev (x⁻¹) (y⁻¹)]
  have hb : ‖x*y‖ ≤ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul hu hv (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Compare the forward shifted slow frame from the inverse
exponentials already present in the retained read comparison. -/
theorem newton_shifted_slow_pair {K d : ℝ} {P Q u v : ℂ} (hK : 2 ≤ K) (hd : 0 ≤ d)
    (hP : ‖P‖ ≤ 1/4) (hu : ‖Complex.exp u‖ ≤ 2) (hv : ‖Complex.exp v‖ ≤ 2)
    (hPQ : ‖P-Q‖ ≤ K^12*d) (hUV : ‖Complex.exp (-u)-Complex.exp (-v)‖ ≤ K^12*d) :
    let F : NewtonFrameVec := (0,P*Complex.exp u,Complex.exp u)
    let G : NewtonFrameVec := (0,Q*Complex.exp v,Complex.exp v)
    ‖F‖ ≤ K^2 ∧ ‖F-G‖ ≤ K^15*d := by
  let A := K^12*d
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hK₀ 12) hd
  have hK₂ : (4:ℝ) ≤ K^2 := by nlinarith
  have hExp : ‖Complex.exp u-Complex.exp v‖ ≤ 4*A :=
    (exp_difference_from_inverse hu hv).trans (mul_le_mul_of_nonneg_left hUV (by norm_num))
  have hF : ‖P*Complex.exp u‖ ≤ 1/2 := (norm_mul_le _ _).trans
    ((mul_le_mul hP hu (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hPdiff : ‖P*Complex.exp u-Q*Complex.exp v‖ ≤ 4*A := by
    rw [show P*Complex.exp u-Q*Complex.exp v =
        P*(Complex.exp u-Complex.exp v)+(P-Q)*Complex.exp v by ring]
    have ha := (norm_mul_le P (Complex.exp u-Complex.exp v)).trans
      (mul_le_mul hP hExp (norm_nonneg _) (by norm_num))
    have hb := (norm_mul_le (P-Q) (Complex.exp v)).trans
      (mul_le_mul hPQ hv (norm_nonneg _) hA)
    exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans (by change (1/4)*(4*A)+A*2 ≤ 4*A; linarith)
  have hUp : 4*A ≤ K^15*d := by
    calc
      _ ≤ K^2*A := mul_le_mul_of_nonneg_right hK₂ hA
      _ = K^14*d := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hd
  constructor
  · change max ‖(0:ℂ)‖ (max ‖P*Complex.exp u‖ ‖Complex.exp u‖) ≤ _
    rw [norm_zero]
    exact max_le (sq_nonneg K) (max_le (hF.trans (by linarith)) (hu.trans (by linarith)))
  · change max ‖(0:ℂ)-0‖ (max ‖P*Complex.exp u-Q*Complex.exp v‖ ‖Complex.exp u-Complex.exp v‖) ≤ _
    rw [sub_self,norm_zero]
    exact max_le ((mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hA).trans hUp) (max_le (hPdiff.trans hUp) (hExp.trans hUp))

#print axioms NewtonOldState.conjugacyDataAt_shiftedSlowVector
#print axioms newton_shifted_slow_pair

end
end CoupledNewtonData
end BasinCrisis
