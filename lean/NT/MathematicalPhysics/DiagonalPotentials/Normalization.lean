import NT.Shared.KontsevichIntegrals.Hermitian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace KontsevichPotential

open PowerSeries
open scoped PowerSeries BigOperators NNReal

noncomputable section

/-- Set the second potential time to zero after differentiating. -/
def zeroYSlice : Series →+* PowerSeries ℂ := PowerSeries.map (PowerSeries.constantCoeff (R := ℂ))

@[simp] theorem coeff_zeroYSlice (p : Series) (a : ℕ) :
    PowerSeries.coeff a (zeroYSlice p)=coefficient a 0 p := by
  simp [zeroYSlice,coefficient,coeff_zero_eq_constantCoeff_apply]

/-- Divide the half-Hirota expression by the square of the zero-y slice
of τ. Its coefficient is the corresponding one in the logarithmic form. -/
def normalizedResidual (p : Series) : PowerSeries ℂ :=
  zeroYSlice (kdvResidual p)*(zeroYSlice p*zeroYSlice p)⁻¹

private theorem coeff_product_low (p q : PowerSeries ℂ) (a : ℕ) :
    PowerSeries.coeff a (p*q) =
      ∑ j ∈ Finset.range (a+1), PowerSeries.coeff j p*PowerSeries.coeff (a-j) q := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i p*PowerSeries.coeff j q) a

theorem normalizedResidual_coeff_two (p : Series) (V : ℂ)
    (h₀ : coefficient 0 0 p=1) (h₁ : coefficient 1 0 p=0)
    (h₂ : coefficient 2 0 p= -V/2) :
    PowerSeries.coeff 2 (normalizedResidual p) =
      coefficient 2 0 (kdvResidual p)+V*coefficient 0 0 (kdvResidual p) := by
  let A := zeroYSlice p
  let B := A*A
  let R := zeroYSlice (kdvResidual p)
  let Q := normalizedResidual p
  have hB₀ : PowerSeries.coeff 0 B=1 := by
    simp [B,A,coeff_product_low,h₀]
  have hB₁ : PowerSeries.coeff 1 B=0 := by
    simp [B,A,coeff_product_low,Finset.sum_range_succ,h₀,h₁]
  have hB₂ : PowerSeries.coeff 2 B= -V := by
    simp [B,A,coeff_product_low,Finset.sum_range_succ,h₀,h₁,h₂]
  have hBN : PowerSeries.constantCoeff B ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hB₀]
    exact one_ne_zero
  have h : Q*B=R := by
    change (R*B⁻¹)*B=R
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ hBN,mul_one]
  have hB₀' : PowerSeries.constantCoeff B=1 :=
    (PowerSeries.coeff_zero_eq_constantCoeff_apply B).symm.trans hB₀
  have he₀ : PowerSeries.constantCoeff Q=PowerSeries.constantCoeff R := by
    simpa only [map_mul,hB₀',mul_one] using congrArg (PowerSeries.constantCoeff (R := ℂ)) h
  have he₂ : PowerSeries.coeff 2 (Q*B)=PowerSeries.coeff 2 R := congrArg (PowerSeries.coeff 2) h
  rw [coeff_product_low] at he₂
  simp [Finset.sum_range_succ,hB₀,hB₁,hB₂,he₀] at he₂
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply R] at he₂
  rw [← coeff_zeroYSlice,← coeff_zeroYSlice]
  change PowerSeries.coeff 2 Q=PowerSeries.coeff 2 R+V*PowerSeries.coeff 0 R
  linear_combination he₂

theorem wick_normalizedResidual_coeff_two {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (t : ι → ℂ)
    (p : Poly ι) :
    PowerSeries.coeff 2 (normalizedResidual (wickTau w t p))=normalizedObstruction w t p := by
  apply normalizedResidual_coeff_two
  · simp [wickTauCoeff]
  · simp [wickTauCoeff,wick_linear_one]
  · simp [wickTauCoeff,wick_linear_two,Complex.I_sq]

theorem matrix_normalizedResidual_coeff_two {n : ℕ} (lam : Fin n → ℝ≥0) :
    PowerSeries.coeff 2 (normalizedResidual (matrixTau lam)) =
      6*∑ i : Fin n, ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3 :=
  (wick_normalizedResidual_coeff_two _ _ _).trans (matrix_normalized_obstruction lam)

/-- Along Λ = λ I, the normalized obstruction is the nonzero polynomial
6 N q³ in the formal inverse parameter q = λ⁻¹. -/
def rayResidual (n : ℕ) : Polynomial ℂ :=
  Polynomial.C ((6:ℂ)*n)*Polynomial.X^3

theorem rayResidual_ne_zero {n : ℕ} (hn : 0 < n) : rayResidual n ≠ 0 := by
  unfold rayResidual
  exact mul_ne_zero
    (Polynomial.C_ne_zero.mpr (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')))
    (pow_ne_zero _ Polynomial.X_ne_zero)

theorem rayResidual_eval (n : ℕ) (lam : ℝ≥0) :
    (rayResidual n).eval (((lam⁻¹:ℝ≥0):ℝ):ℂ) =
      PowerSeries.coeff 2 (normalizedResidual (matrixTau (fun _ : Fin n => lam))) := by
  rw [matrixTau,wick_normalizedResidual_coeff_two,matrix_equal_parameter]
  simp [rayResidual]

/-- The external parameter from printed p. 3, on a positive diagonal
matrix. Natural subtraction gives 0!!=1 at j=0, the printed (-1)!! convention. -/
def diagonalExternalTime {n : ℕ} (lam : Fin n → ℝ≥0) (j : ℕ) : ℂ :=
  -(Nat.doubleFactorial (2*j-1):ℂ) * ∑ i, ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^(2*j+1)

def rayExternalTime (n j : ℕ) : Polynomial ℂ :=
  Polynomial.C (-(Nat.doubleFactorial (2*j-1):ℂ)*n)*Polynomial.X^(2*j+1)

theorem rayExternalTime_eval (n j : ℕ) (lam : ℝ≥0) :
    (rayExternalTime n j).eval (((lam⁻¹:ℝ≥0):ℝ):ℂ)=
      diagonalExternalTime (fun _ : Fin n => lam) j := by
  simp [rayExternalTime,diagonalExternalTime,mul_assoc,nsmul_eq_mul]

end

#print axioms matrix_normalizedResidual_coeff_two
#print axioms rayResidual_ne_zero
#print axioms rayResidual_eval
#print axioms rayExternalTime_eval

end KontsevichPotential
