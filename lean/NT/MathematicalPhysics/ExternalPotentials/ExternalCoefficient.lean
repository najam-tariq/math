import NT.Shared.KontsevichIntegrals.Scalar

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped PowerSeries BigOperators

noncomputable section

/-- The first KdV identity written for F = log Z in independent external
times x = T₁ and y = T₃, with the other external times set to zero. -/
def logKdvResidual (F : Series) : Series :=
  dx (dx (dx (dx F))) + scalar 6*(dx (dx F)*dx (dx F)) - scalar 4*dx (dy F)

private theorem add_coeff_one (p q : Series) :
    coefficient 1 0 (p+q)=coefficient 1 0 p+coefficient 1 0 q := by
  simp [coefficient]

private theorem sub_coeff_one (p q : Series) :
    coefficient 1 0 (p-q)=coefficient 1 0 p-coefficient 1 0 q := by
  simp [coefficient]

private theorem scalar_coeff_one (a : ℂ) (p : Series) :
    coefficient 1 0 (scalar a*p)=a*coefficient 1 0 p := by
  simp [coefficient,scalar,coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_C_mul]

private theorem mul_coeff_one (p q : Series) :
    coefficient 1 0 (p*q)=
      coefficient 0 0 p*coefficient 1 0 q+coefficient 1 0 p*coefficient 0 0 q := by
  simp only [coefficient,coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.coeff_mul]
  simp only [map_sum,map_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => constantCoeff (coeff ij.1 p)*constantCoeff (coeff ij.2 q)) 1]
  simp [Finset.sum_range_succ]

/-- The coefficient depends only on these four finite jets of the actual
formal series, so unknown terms of higher external weights do not enter. -/
theorem external_linear_residual (F : Series) :
    coefficient 1 0 (logKdvResidual F) =
      120*coefficient 5 0 F+144*coefficient 2 0 F*coefficient 3 0 F-
        8*coefficient 2 1 F := by
  rw [logKdvResidual,sub_coeff_one,add_coeff_one,scalar_coeff_one,scalar_coeff_one]
  simp only [mul_coeff_one,coefficient_dx_zero,coefficient_dy_zero]
  norm_num
  ring

/-- Extract the three possible coefficients of a homogeneous odd-trace
polynomial of weight five after three scalar-parameter evaluations.
Uniqueness here does not infer independent external times at fixed size. -/
theorem weight_five_recovery {a b c : ℂ}
    (h₁ : a+b+c=945)
    (h₂ : 32*a+8*b+2*c=10890)
    (h₃ : 243*a+27*b+3*c=60435) :
    a=180 ∧ b=600 ∧ c=165 := by
  constructor
  · linear_combination (1/24:ℂ)*h₁-(1/30:ℂ)*h₂+(1/120:ℂ)*h₃
  constructor
  · linear_combination -(13/24:ℂ)*h₁+(1/3:ℂ)*h₂-(1/24:ℂ)*h₃
  · linear_combination (3/2:ℂ)*h₁-(3/10:ℂ)*h₂+(1/30:ℂ)*h₃

/-- Exact obstruction after the manuscript's weight-five Gaussian
moment is converted by p₁ = −T₁, p₃ = −3T₃. -/
theorem necessary_external_identity_fails (F : Series) (u : ℂ) (hu : u ≠ 0)
    (h₂ : coefficient 2 0 F=0) (h₃ : coefficient 3 0 F=0)
    (h₅ : coefficient 5 0 F=180*u^2/800)
    (h₂₁ : coefficient 2 1 F=1800*u^2/800) :
    logKdvResidual F ≠ 0 := by
  have he : coefficient 1 0 (logKdvResidual F)=9*u^2 := by
    rw [external_linear_residual,h₂,h₃,h₅,h₂₁]
    ring
  intro h
  rw [h,show coefficient 1 0 (0 : Series)=0 by simp [coefficient]] at he
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) he.symm

end

#print axioms external_linear_residual
#print axioms necessary_external_identity_fails

end KontsevichExternal
