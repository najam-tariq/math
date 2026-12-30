import NT.MathematicalPhysics.ExternalPotentials.GaussianWeights
import NT.MathematicalPhysics.ExternalPotentials.ExternalBridge

namespace KontsevichExternal

open KontsevichPotential MvPolynomial PowerSeries MeasureTheory
open scoped BigOperators PowerSeries NNReal Matrix

noncomputable section

variable {n : ℕ}

/-- The exact normalized Gaussian quintic-potential coefficient series at
any positive diagonal parameter. The formal variable is u=s₂. -/
def quinticPotentialAt (lam : Fin n → ℝ≥0) : PowerSeries ℂ :=
  PowerSeries.mk fun k =>
    (Complex.I/20)^k*wick (coordinateVariance lam) (tracePower n 5^k)/(k.factorial:ℂ)

theorem quinticPotentialAt_identity (n : ℕ) :
    quinticPotentialAt (fun _ : Fin n => 1)=quinticPotential n := by
  ext k
  simp [quinticPotentialAt,quinticPotential,traceMoment,unitVariance,traceProduct,List.prod_replicate]

theorem quinticPotentialAt_coefficient_integral (lam : Fin n → ℝ≥0) (k : ℕ) :
    PowerSeries.coeff k (quinticPotentialAt lam) =
      (Complex.I/20)^k*(∫ x : Coord n → ℝ, ((evaluatedHermitian n x)^5).trace^k
        ∂gaussianProduct (coordinateVariance lam))/(k.factorial:ℂ) := by
  have he (x : Coord n → ℝ) :
      eval (fun i => (x i:ℂ)) (tracePower n 5)=((evaluatedHermitian n x)^5).trace := by
    rw [tracePower,AddMonoidHom.map_trace]
    change ((eval _).mapMatrix ((hermitianPoly n)^5)).trace=_
    rw [map_pow]
    rfl
  simp only [quinticPotentialAt,PowerSeries.coeff_mk,wick_eq_integral,map_pow,he]

theorem coordinateVariance_inverse_scale (lam : Fin n → ℝ≥0) (q : ℝ≥0) :
    coordinateVariance (fun i => lam i/q^2)=fun i => q^2*coordinateVariance lam i := by
  funext c
  rcases c with i | ⟨e,b⟩
  · change (lam i/q^2)⁻¹=q^2*(lam i)⁻¹
    rw [div_eq_mul_inv,mul_inv,inv_inv,mul_comm]
  · change (lam e.val.1/q^2+lam e.val.2/q^2)⁻¹=q^2*(lam e.val.1+lam e.val.2)⁻¹
    rw [← add_div,div_eq_mul_inv,mul_inv,inv_inv,mul_comm]

theorem quinticPotentialAt_odd (lam : Fin n → ℝ≥0) {k : ℕ} (hk : Odd k) :
    PowerSeries.coeff k (quinticPotentialAt lam)=0 := by
  simp only [quinticPotentialAt,PowerSeries.coeff_mk,
    quintic_odd_gaussian_moment _ _ hk,mul_zero,zero_div]

/-- At potential power u^(2k), homogeneous scaling assigns external weight
5k: dividing Λ by q² multiplies that coefficient by q^(10k). -/
theorem quinticPotentialAt_scale_even (lam : Fin n → ℝ≥0) (q : ℝ≥0) (k : ℕ) :
    PowerSeries.coeff (2*k) (quinticPotentialAt (fun i => lam i/q^2)) =
      (((q:ℝ):ℂ)^(10*k))*PowerSeries.coeff (2*k) (quinticPotentialAt lam) := by
  simp only [quinticPotentialAt,PowerSeries.coeff_mk,coordinateVariance_inverse_scale,
    quintic_even_gaussian_scale]
  ring

end

#print axioms quinticPotentialAt_coefficient_integral
#print axioms quinticPotentialAt_scale_even

end KontsevichExternal
