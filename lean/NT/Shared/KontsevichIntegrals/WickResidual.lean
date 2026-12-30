import NT.Shared.KontsevichIntegrals.Wick
import NT.Shared.KontsevichIntegrals.Scalar

namespace KontsevichPotential

open MvPolynomial
open scoped BigOperators NNReal PowerSeries

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem direction_pow (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) (n : ℕ) :
    direction w t (p^n)=(n:Poly ι)*p^(n-1)*direction w t p := by
  simp only [direction_apply,pderiv_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem wick_linear_one (w : ι → ℝ≥0) (t : ι → ℂ) :
    wick w (linearObservable t)=0 := by
  have h := wick_linear_mul w t (1 : Poly ι)
  rw [mul_one,← MvPolynomial.C_1,direction_C,map_zero] at h
  exact h

theorem wick_linear_succ_succ (w : ι → ℝ≥0) (t : ι → ℂ) (n : ℕ) :
    wick w (linearObservable t^(n+2)) =
      (n+1:ℕ)*variance w t*wick w (linearObservable t^n) := by
  rw [pow_succ',wick_linear_mul,direction_pow,direction_linear,Nat.add_sub_cancel]
  rw [show ((n+1:ℕ):Poly ι)=C ((n+1:ℕ):ℂ) from (map_natCast MvPolynomial.C (n+1)).symm]
  rw [show C ((n+1:ℕ):ℂ)*linearObservable t^n*C (variance w t)=
    C (((n+1:ℕ):ℂ)*variance w t)*linearObservable t^n by simp only [map_mul]; ring]
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem wick_linear_two (w : ι → ℝ≥0) (t : ι → ℂ) :
    wick w (linearObservable t^2)=variance w t := by
  norm_num [wick_linear_succ_succ w t 0]

theorem wick_linear_three (w : ι → ℝ≥0) (t : ι → ℂ) : wick w (linearObservable t^3)=0 := by
  norm_num [wick_linear_succ_succ w t 1,wick_linear_one]

theorem wick_linear_four (w : ι → ℝ≥0) (t : ι → ℂ) :
    wick w (linearObservable t^4)=3*(variance w t)^2 := by
  norm_num [wick_linear_succ_succ w t 2,wick_linear_two]
  ring

theorem wick_linear_five (w : ι → ℝ≥0) (t : ι → ℂ) : wick w (linearObservable t^5)=0 := by
  norm_num [wick_linear_succ_succ w t 3,wick_linear_three]

theorem wick_linear_six (w : ι → ℝ≥0) (t : ι → ℂ) :
    wick w (linearObservable t^6)=15*(variance w t)^3 := by
  norm_num [wick_linear_succ_succ w t 4,wick_linear_four]
  ring

def wickTauCoeff (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) (a b : ℕ) : ℂ :=
  Complex.I^a*(-Complex.I/2)^b*wick w (linearObservable t^a*p^b) /
    ((a.factorial:ℂ)*(b.factorial:ℂ))

/-- The Gaussian expectation of the formal two-time exponential. -/
def wickTau (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) : Series :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => wickTauCoeff w t p a b

@[simp] theorem coefficient_wickTau (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) (a b : ℕ) :
    coefficient a b (wickTau w t p)=wickTauCoeff w t p a b := by
  simp [coefficient,wickTau]

theorem wick_residual_constant (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    coefficient 0 0 (kdvResidual (wickTau w t p)) =
      6*(variance w t)^2-2*wick w (linearObservable t*p) := by
  simp only [kdvResidual,coefficient_add_zero,coefficient_sub_zero,coefficient_scalar_mul_zero,
    coefficient_mul_zero,coefficient_dx_zero,coefficient_dy_zero,coefficient_wickTau]
  norm_num [wickTauCoeff,wick_linear_one,wick_linear_two,wick_linear_three,wick_linear_four,
    pow_succ,Complex.I_mul_I]
  ring_nf
  simp only [Complex.I_sq,wick_linear_four,wick_linear_two]
  ring

theorem wick_residual_second (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    coefficient 2 0 (kdvResidual (wickTau w t p)) =
      wick w (linearObservable t^3*p)-variance w t*wick w (linearObservable t*p)-
        6*(variance w t)^3 := by
  simp only [kdvResidual,coefficient_add_zero,coefficient_sub_zero,coefficient_scalar_mul_zero,
    coefficient_mul_two,coefficient_dx_zero,coefficient_dy_zero,coefficient_wickTau]
  unfold wickTauCoeff
  simp only [pow_zero,pow_one,mul_one,wick_one,wick_linear_one,wick_linear_two]
  norm_num [pow_succ,Complex.I_mul_I]
  ring_nf
  simp only [Complex.I_sq,wick_linear_one,wick_linear_two,wick_linear_three,
    wick_linear_four,wick_linear_five,wick_linear_six]
  ring

/-- Second coefficient after dividing the Hirota residual by the squared
zero-y trace-exponential. Equivalently r₂ + variance*r₀. This form does not
assume the constant residual vanishes. -/
def normalizedObstruction (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) : ℂ :=
  let r := kdvResidual (wickTau w t p)
  coefficient 2 0 r + variance w t*coefficient 0 0 r

theorem normalizedObstruction_eq (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    normalizedObstruction w t p =
      wick w (direction w t (direction w t (direction w t p))) := by
  dsimp only [normalizedObstruction]
  rw [wick_residual_second,wick_residual_constant,← third_mixed_moment]
  ring

end

#print axioms normalizedObstruction_eq

end KontsevichPotential
