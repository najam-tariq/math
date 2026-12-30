import NT.DynamicalSystems.BasinCrisis.NewtonExactDifferenceSolve

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 850000 in
set_option maxRecDepth 2200 in
/-- A common power of the refined loss bounds the fourth-row forcing,
including the translation of the older scale solution. The
log-column comparison itself is supplied for the exact older
direction. -/
theorem newton_height_difference_forcing_powers
    {T H U h α β K d E e : ℝ}
    (J L : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic T))
    (ζ : NewtonAnalytic U) (hUH : U ≤ H) (hNarrow : h < U)
    (m : ℕ) (hK : 2 ≤ K) (he : 0 ≤ e) (hE : 0 ≤ E) (hd : 0 ≤ d) (hsep : |α-β| ≤ d)
    (hg : 1/((U-h)/2) ≤ K)
    (hA : ‖(g-f).val‖ ≤ E) (hB : ‖(J q-L q).val‖ ≤ K^m*e*d)
    (hP : ‖ζ.val‖ ≤ K^48*e) :
    ‖(newtonRestrict hNarrow.le (newtonHeightDifferenceAt α β J L g f q ζ hUH)).val‖ ≤
      K^(max 49 m+2)*(E+e*d) := by
  let n := max 49 m
  let y := E+e*d
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hy : 0 ≤ y := by unfold y; positivity
  have hy₁ : E ≤ y := le_add_of_nonneg_right (mul_nonneg he hd)
  have hy₂ : e*d ≤ y := le_add_of_nonneg_left hE
  have hP₁ := newton_actual_height_difference_bound (α:=α) (β:=β) J L g f q ζ hUH hNarrow hA hB hP
  have h49 : K^49 ≤ K^n := pow_le_pow_right₀ hK₁ (le_max_left _ _)
  have hm : K^m ≤ K^n := pow_le_pow_right₀ hK₁ (le_max_right _ _)
  have hA' : E ≤ K^n*y := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ hK₁) hy₁ hE (by positivity : 0 ≤ K^n)
  have hB' : K^m*e*d ≤ K^n*y := by
    rw [mul_assoc]
    exact mul_le_mul hm hy₂ (mul_nonneg he hd) (by positivity)
  have hShift : (K^48*e/((U-h)/2))*|α-β| ≤ K^n*y := by
    rw [show (K^48*e/((U-h)/2))*|α-β|=((K^48*e)*(1/((U-h)/2)))*|α-β| by ring]
    calc
      _ ≤ ((K^48*e)*K)*d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hsep (abs_nonneg _) (by positivity)
      _ = K^49*(e*d) := by ring
      _ ≤ _ := mul_le_mul h49 hy₂ (mul_nonneg he hd) (by positivity)
  have hK₂ : (3:ℝ) ≤ K^2 := by nlinarith [sq_nonneg (K-2)]
  apply hP₁.trans
  calc
    _ ≤ 3*(K^n*y) := by linarith
    _ ≤ K^2*(K^n*y) := mul_le_mul_of_nonneg_right hK₂ (by positivity)
    _ = _ := by
      change K^2*(K^n*y)=K^(n+2)*y
      rw [pow_add]
      ring

#print axioms newton_height_difference_forcing_powers

end
end CoupledNewtonData
end BasinCrisis
