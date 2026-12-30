import NT.DynamicalSystems.BasinCrisis.CoupledNewtonCorrectionBound

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Common budget when each cohomology gap is at least `σ`.
The fixed pivot reciprocals and the additional Cauchy loss may be
absorbed into the same polynomial budget. -/
def newtonPolynomialBudget (K₀ σ : ℝ) (p : ℕ) : ℝ := K₀ / σ^(p+1)

theorem newtonPolynomialBudget_const {K₀ σ : ℝ} {p : ℕ}
    (hK₀ : 0 ≤ K₀) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    K₀ ≤ newtonPolynomialBudget K₀ σ p := by
  apply (le_div_iff₀ (pow_pos hσ _)).2
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hσ.le hσ₁) hK₀).trans_eq (mul_one _)

theorem newtonPolynomialBudget_gap {R s σ K₀ γ : ℝ} {p : ℕ}
    (hσ : 0 < σ) (hg : σ ≤ R-s)
    (hC : newtonCohomologyLossConstant p γ ≤ K₀) (hγ : 0 < γ) :
    newtonGapCost R s p γ ≤ newtonPolynomialBudget K₀ σ p := by
  unfold newtonGapCost newtonPolynomialBudget
  have hnum : 0 ≤ newtonCohomologyLossConstant p γ := by
    unfold newtonCohomologyLossConstant
    positivity
  exact (div_le_div_of_nonneg_left hnum (pow_pos hσ _)
    (pow_le_pow_left₀ hσ.le hg _)).trans (div_le_div_of_nonneg_right hC (pow_nonneg hσ.le _))

theorem newtonPolynomialBudget_derivative {σ K₀ : ℝ} {p : ℕ}
    (hK₀ : 0 ≤ K₀) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    K₀/σ ≤ newtonPolynomialBudget K₀ σ p := by
  have hden : σ^(p+1) ≤ σ := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hσ.le hσ₁) hσ.le).trans_eq (one_mul _)
  exact div_le_div_of_nonneg_left hK₀ (pow_pos hσ _) hden

/-- Convert the solved-step bounds to literal powers of the minimum
strip gap. For the scale correction take `n=48`; for the direction
take `n=46`. -/
theorem newtonPolynomialBudget_power (K₀ σ E : ℝ) (p n : ℕ) :
    (newtonPolynomialBudget K₀ σ p)^n*E = K₀^n*E/σ^((p+1)*n) := by
  unfold newtonPolynomialBudget
  rw [div_pow, pow_mul, div_mul_eq_mul_div]

#print axioms newtonPolynomialBudget_gap
#print axioms newtonPolynomialBudget_derivative
#print axioms newtonPolynomialBudget_power

end
end CoupledNewtonData
end BasinCrisis
