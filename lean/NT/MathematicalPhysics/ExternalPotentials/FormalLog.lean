import NT.Shared.KontsevichIntegrals.Scalar

namespace KontsevichExternal

open PowerSeries
open scoped PowerSeries BigOperators

noncomputable section

/-- Formal logarithm of a power series of constant coefficient one.
At degree n, only its first n powers after subtracting one can contribute. -/
def formalLog (Z : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n,
    (-1:ℂ)^j * coeff n ((Z-1)^(j+1)) / ((j+1:ℕ):ℂ)

private theorem coeff_mul_range (n : ℕ) (p q : PowerSeries ℂ) :
    coeff n (p*q) = ∑ j ∈ Finset.range (n+1), coeff j p*coeff (n-j) q := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => coeff ij.1 p * coeff ij.2 q)]

theorem formalLog_coeff_two (Z : PowerSeries ℂ) (hZ : coeff 0 Z=1) :
    coeff 2 (formalLog Z)=coeff 2 Z-(coeff 1 Z)^2/2 := by
  have h0 : constantCoeff Z=1 := by simpa using hZ
  norm_num [formalLog,Finset.sum_range_succ,pow_succ,coeff_mul_range,h0,
    Finset.sum_range_zero,PowerSeries.coeff_one]
  ring

theorem formalLog_coeff_four (Z : PowerSeries ℂ) (hZ : coeff 0 Z=1) :
    coeff 4 (formalLog Z)=coeff 4 Z-coeff 1 Z*coeff 3 Z-(coeff 2 Z)^2/2
      +(coeff 1 Z)^2*coeff 2 Z-(coeff 1 Z)^4/4 := by
  have h0 : constantCoeff Z=1 := by simpa using hZ
  norm_num [formalLog,Finset.sum_range_succ,pow_succ,coeff_mul_range,h0,
    Finset.sum_range_zero,PowerSeries.coeff_one]
  ring

#print axioms formalLog_coeff_four

end
end KontsevichExternal
