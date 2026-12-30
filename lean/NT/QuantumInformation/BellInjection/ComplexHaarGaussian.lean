import NT.QuantumInformation.BellInjection.ComplexHaarInput
import NT.QuantumInformation.BellInjection.GaussianSphere
import NT.QuantumInformation.BellInjection.GaussianSmallRadius
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace FastScramblers
noncomputable section

variable (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]

local instance realGaussianHilbert : InnerProductSpace ℝ (EuclideanSpace ℂ X) :=
  InnerProductSpace.complexToReal

local instance realGaussianFiniteDimensional : FiniteDimensional ℝ (EuclideanSpace ℂ X) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ X)

theorem complexReservoir_real_dimension :
    Module.finrank ℝ (EuclideanSpace ℂ X) = 2*Fintype.card X := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ X),
    Complex.finrank_real_complex,finrank_euclideanSpace]

/-- Gaussian direction on the underlying real space of the complex
reservoir is the exact Haar input of the purity and entropy results. -/
theorem complexHaar_gaussianDirection :
    (gaussianNonzeroMeasure (EuclideanSpace ℂ X)).map (gaussianDirection (EuclideanSpace ℂ X)) =
      complexHaarInput X :=
  gaussianDirection_pushforward

/-- Cutoff at squared radius D/2 for complex dimension D. The
Gaussian probability rejected by the cutoff is at most 4/D. -/
theorem complexGaussian_smallRadius_le :
    (stdGaussian (EuclideanSpace ℂ X)) {x | ‖x‖^2 ≤ (Fintype.card X:ℝ)/2} ≤
      ENNReal.ofReal (4/(Fintype.card X:ℝ)) := by
  have hD : 0<Fintype.card X := Fintype.card_pos
  have h := stdGaussian_smallRadius_le (E := EuclideanSpace ℂ X) (mul_pos (by decide : 0<(2:ℕ)) hD)
    (complexReservoir_real_dimension X)
  have h₁ : ((2*Fintype.card X:ℕ):ℝ)/4=(Fintype.card X:ℝ)/2 := by push_cast; ring
  have h₂ : 8/((2*Fintype.card X:ℕ):ℝ)=4/(Fintype.card X:ℝ) := by push_cast; ring
  rwa [h₁,h₂] at h

#print axioms complexReservoir_real_dimension
#print axioms complexHaar_gaussianDirection
#print axioms complexGaussian_smallRadius_le

end
end FastScramblers
