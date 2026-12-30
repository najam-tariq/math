import NT.Shared.KontsevichIntegrals.Moments
import Mathlib.RingTheory.PowerSeries.Derivative

namespace KontsevichPotential

open scoped PowerSeries NNReal BigOperators
open PowerSeries

noncomputable section

/-- Outer time x = s₀, inner time y = s₁/3. -/
abbrev Series := PowerSeries (PowerSeries ℂ)

def tauCoeff (v : ℝ≥0) (a b : ℕ) : ℂ :=
  Complex.I^a*(-Complex.I/2)^b*(moment v (a+3*b):ℂ) /
    ((a.factorial:ℂ)*(b.factorial:ℂ))

/-- The exact formal scalar specialization of the printed Gaussian
expectation of exp(i x X − i y X³/2). -/
def scalarTau (v : ℝ≥0) : Series :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => tauCoeff v a b

def dx (p : Series) : Series := PowerSeries.derivative (PowerSeries ℂ) p

def dy (p : Series) : Series :=
  PowerSeries.mk fun a => PowerSeries.derivative ℂ (PowerSeries.coeff a p)

def scalar (z : ℂ) : Series := PowerSeries.C (PowerSeries.C z)

def coefficient (a b : ℕ) (p : Series) : ℂ :=
  PowerSeries.coeff b (PowerSeries.coeff a p)

/-- One half of the first bilinear Hirota residual of KdV. -/
def kdvResidual (p : Series) : Series :=
  p*dx (dx (dx (dx p))) - scalar 4*(dx p*dx (dx (dx p))) +
    scalar 3*(dx (dx p)*dx (dx p)) - scalar 4*(p*dx (dy p)) +
    scalar 4*(dx p*dy p)

theorem coefficient_add_zero (a : ℕ) (p q : Series) :
    coefficient a 0 (p+q)=coefficient a 0 p+coefficient a 0 q := by
  simp [coefficient]

theorem coefficient_sub_zero (a : ℕ) (p q : Series) :
    coefficient a 0 (p-q)=coefficient a 0 p-coefficient a 0 q := by
  simp [coefficient]

theorem coefficient_scalar_mul_zero (a : ℕ) (c : ℂ) (p : Series) :
    coefficient a 0 (scalar c*p)=c*coefficient a 0 p := by
  simp [coefficient,scalar,coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_C_mul]

theorem coefficient_mul_zero (p q : Series) :
    coefficient 0 0 (p*q)=coefficient 0 0 p*coefficient 0 0 q := by
  simp [coefficient,coeff_zero_eq_constantCoeff_apply]

theorem coefficient_mul_two (p q : Series) :
    coefficient 2 0 (p*q)=
      coefficient 0 0 p*coefficient 2 0 q+
      coefficient 1 0 p*coefficient 1 0 q+
      coefficient 2 0 p*coefficient 0 0 q := by
  simp only [coefficient,coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.coeff_mul]
  simp only [map_sum,map_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => constantCoeff (coeff ij.1 p)*constantCoeff (coeff ij.2 q)) 2]
  simp [Finset.sum_range_succ]

theorem coefficient_dx_zero (a : ℕ) (p : Series) :
    coefficient a 0 (dx p)=coefficient (a+1) 0 p*((a:ℂ)+1) := by
  simp [coefficient,dx,coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]

theorem coefficient_dy_zero (a : ℕ) (p : Series) :
    coefficient a 0 (dy p)=coefficient a 1 p := by
  simp [coefficient,dy,PowerSeries.coeff_derivative]

@[simp] theorem coefficient_scalarTau (v : ℝ≥0) (a b : ℕ) :
    coefficient a b (scalarTau v)=tauCoeff v a b := by
  simp [coefficient,scalarTau]

/-- The finite coefficient that obstructs Conjecture 3.2 in the scalar
Gaussian specialization; no analytic convergence of the cubic series is used. -/
theorem scalar_residual_coefficient (v : ℝ≥0) :
    coefficient 2 0 (kdvResidual (scalarTau v))=6*(v:ℝ)^3 := by
  simp only [kdvResidual,coefficient_add_zero,coefficient_sub_zero,coefficient_scalar_mul_zero,
    coefficient_mul_two,coefficient_dx_zero,coefficient_dy_zero,coefficient_scalarTau]
  norm_num [tauCoeff,moment_zero,moment_one,moment_two,moment_three,moment_four,moment_five,
    moment_six,pow_succ,Complex.I_mul_I,Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem scalar_not_kdv {v : ℝ≥0} (hv : v ≠ 0) :
    kdvResidual (scalarTau v) ≠ 0 := by
  intro h
  have he := scalar_residual_coefficient v
  rw [h,show coefficient 2 0 (0 : Series)=0 by simp [coefficient]] at he
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hn' : ((v:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn')) he.symm

/-- A necessary scalar restriction of the source conjecture, with the
positive scalar matrix parameter whose inverse is the variance. -/
def ScalarPotentialConjecture : Prop :=
  ∀ lam : ℝ≥0, 0 < lam → kdvResidual (scalarTau lam⁻¹)=0

theorem scalarPotentialConjecture_false : ¬ ScalarPotentialConjecture := by
  intro h
  exact scalar_not_kdv (v := (1:ℝ≥0)⁻¹) (by simp) (h 1 (by simp))

#print axioms scalar_residual_coefficient
#print axioms scalar_not_kdv
#print axioms scalarPotentialConjecture_false

end

end KontsevichPotential
