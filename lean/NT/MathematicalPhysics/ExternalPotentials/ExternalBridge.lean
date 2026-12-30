import NT.MathematicalPhysics.ExternalPotentials.TraceMoments
import NT.MathematicalPhysics.ExternalPotentials.ExternalCoefficient

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped PowerSeries BigOperators

noncomputable section

/-- At Λ = I, the exact formal series in the quintic potential u. -/
def quinticPotential (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k =>
    (Complex.I/20)^k*traceMoment n (List.replicate k 5)/(k.factorial:ℂ)

/-- The coefficient of u² in the formal logarithm when Z(0)=1; all
terms of log(1+g) beyond g−g²/2 have zero coefficient here. -/
def formalLogCoeff₂ (Z : PowerSeries ℂ) : ℂ :=
  PowerSeries.coeff 2 (Z-1) - PowerSeries.coeff 2 ((Z-1)*(Z-1))/2

private theorem quintic_zero_coeff (n : ℕ) : PowerSeries.coeff 0 (quinticPotential n)=1 := by
  simp [quinticPotential]

private theorem quintic_one_coeff (n : ℕ) : PowerSeries.coeff 1 (quinticPotential n)=0 := by
  simp [quinticPotential,traceMoment_fifth]

private theorem quintic_two_coeff (n : ℕ) :
    PowerSeries.coeff 2 (quinticPotential n) =
      -(180*(n:ℂ)^5+600*(n:ℂ)^3+165*n)/800 := by
  simp only [quinticPotential,PowerSeries.coeff_mk]
  change (Complex.I/20)^2*traceMoment n [5,5]/((2:ℕ).factorial:ℂ)=_
  rw [traceMoment_fifth_square,div_pow,Complex.I_sq]
  norm_num
  ring

theorem quintic_formalLogCoeff₂ (n : ℕ) :
    formalLogCoeff₂ (quinticPotential n)=-(180*(n:ℂ)^5+600*(n:ℂ)^3+165*n)/800 := by
  let q := quinticPotential n-1
  have h₀ : PowerSeries.coeff 0 q=0 := by
    change PowerSeries.coeff 0 (quinticPotential n-1)=0
    simp only [map_sub,quintic_zero_coeff,PowerSeries.coeff_one,if_true,sub_self]
  have h₁ : PowerSeries.coeff 1 q=0 := by simp [q,quintic_one_coeff]
  have h₂ : PowerSeries.coeff 2 q=PowerSeries.coeff 2 (quinticPotential n) := by simp [q]
  have hp : PowerSeries.coeff 2 (q*q)=0 := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => PowerSeries.coeff ij.1 q * PowerSeries.coeff ij.2 q) 2]
    simp [Finset.sum_range_succ,h₀,h₁]
  change PowerSeries.coeff 2 q-PowerSeries.coeff 2 (q*q)/2=_
  rw [hp,h₂,quintic_two_coeff]
  ring

/-- Identify the three admissible odd-trace coefficients from the actual
Gaussian specializations, given the source's homogeneous polynomial
representation. -/
theorem recover_weight_five_from_gaussian {a b c : ℂ}
    (h : ∀ n : ℕ, 0 < n →
      formalLogCoeff₂ (quinticPotential n)=-(a*(n:ℂ)^5+b*(n:ℂ)^3+c*n)/800) :
    a=180 ∧ b=600 ∧ c=165 := by
  apply weight_five_recovery
  · have he := h 1 (by decide)
    rw [quintic_formalLogCoeff₂] at he
    norm_num at he
    linear_combination 800*he
  · have he := h 2 (by decide)
    rw [quintic_formalLogCoeff₂] at he
    norm_num at he
    linear_combination 800*he
  · have he := h 3 (by decide)
    rw [quintic_formalLogCoeff₂] at he
    norm_num at he
    linear_combination 800*he

/-- Interface to the source's weight-five polynomiality and its
independent external-time identification. These source-theoretic
properties are premises, not hidden axioms or inferred by fixing N. -/
structure WeightFiveInterface (u : ℂ) (F : Series) where
  a : ℂ
  b : ℂ
  c : ℂ
  identityPrecision : ∀ n : ℕ, 0 < n →
    formalLogCoeff₂ (quinticPotential n)=-(a*(n:ℂ)^5+b*(n:ℂ)^3+c*n)/800
  lowerWeights : ∀ i j, i+3*j<5 → coefficient i j F=0
  externalXFive : coefficient 5 0 F=a*u^2/800
  externalXTwoY : coefficient 2 1 F=(3*b)*u^2/800

theorem external_time_obstruction_of_source_interface {u : ℂ} {F : Series}
    (D : WeightFiveInterface u F) :
    coefficient 1 0 (logKdvResidual F)=9*u^2 := by
  obtain ⟨ha,hb,_⟩ := recover_weight_five_from_gaussian D.identityPrecision
  rw [external_linear_residual,D.lowerWeights 2 0 (by decide),D.lowerWeights 3 0 (by decide),
    D.externalXFive,D.externalXTwoY,ha,hb]
  ring

theorem external_time_not_kdv_of_source_interface {u : ℂ} {F : Series}
    (hu : u ≠ 0) (D : WeightFiveInterface u F) : logKdvResidual F ≠ 0 := by
  intro hz
  have h := external_time_obstruction_of_source_interface D
  rw [hz,show coefficient 1 0 (0:Series)=0 by simp [coefficient]] at h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) h.symm

end

#print axioms quintic_formalLogCoeff₂
#print axioms recover_weight_five_from_gaussian
#print axioms external_time_obstruction_of_source_interface

end KontsevichExternal
