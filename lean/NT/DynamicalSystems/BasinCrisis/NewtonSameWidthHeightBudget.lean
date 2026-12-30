import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightForcingBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 500000 in
/-- Combine the three exact fourth-row terms on one working strip,
when both recorded scale data are originally on the old residual strip. -/
theorem newton_same_width_height_forcing_powers
    {T H u α β K d E e : ℝ}
    (J L : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic T))
    (ζ : NewtonAnalytic H) (hu : u < H) (m : ℕ)
    (hK : 2 ≤ K) (he : 0 ≤ e) (hE : 0 ≤ E) (hd : 0 ≤ d) (hsep : |α-β| ≤ d)
    (hg : 1/((H-u)/2) ≤ K)
    (hA : ‖(g-f).val‖ ≤ E)
    (hB : ‖(newtonRestrict hu.le (J q-L q)).val‖ ≤ K^m*(e*d))
    (hP : ‖ζ.val‖ ≤ K^48*e) :
    ‖(newtonRestrict hu.le (newtonHeightDifferenceAt α β J L g f q ζ (le_refl H))).val‖ ≤
      K^(max 49 m+2)*(E+e*d) := by
  let n := max 49 m
  let y := E+e*d
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hed : 0 ≤ e*d := mul_nonneg he hd
  have hy : 0 ≤ y := add_nonneg hE hed
  have hy₁ : E ≤ y := le_add_of_nonneg_right hed
  have hy₂ : e*d ≤ y := le_add_of_nonneg_left hE
  have h := newton_local_height_difference_bound (α:=α) (β:=β) J L g f q ζ (le_refl H) hu hA hB hP
  have hB' : K^m*(e*d) ≤ K^n*y :=
    mul_le_mul (pow_le_pow_right₀ hK₁ (le_max_right _ _)) hy₂ hed (pow_nonneg hK₀ _)
  have hA' : E ≤ K^n*y := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ hK₁) hy₁ hE (pow_nonneg hK₀ n)
  have hShift : (K^48*e/((H-u)/2))*|α-β| ≤ K^n*y := by
    rw [show K^48*e/((H-u)/2)=(K^48*e)*(1/((H-u)/2)) by ring]
    have hPe := mul_nonneg (pow_nonneg hK₀ 48) he
    calc
      _ ≤ (K^48*e*K)*d := mul_le_mul (mul_le_mul_of_nonneg_left hg hPe) hsep
        (abs_nonneg _) (mul_nonneg hPe hK₀)
      _ = K^49*(e*d) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK₁ (le_max_left _ _)) hy₂ hed (pow_nonneg hK₀ _)
  have hThree : (3:ℝ) ≤ K^2 := by nlinarith
  apply h.trans
  calc
    _ ≤ 3*(K^n*y) := by linarith only [hA',hB',hShift]
    _ ≤ K^2*(K^n*y) := mul_le_mul_of_nonneg_right hThree (mul_nonneg (pow_nonneg hK₀ _) hy)
    _ = _ := by change K^2*(K^n*y)=K^(n+2)*y; rw [pow_add]; ring

#print axioms newton_same_width_height_forcing_powers

end
end CoupledNewtonData
end BasinCrisis
