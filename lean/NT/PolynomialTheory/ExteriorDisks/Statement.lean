import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace FiskExteriorDisk

/-- Fisk's sum is indexed from 1; Fin indices therefore have exponent i+1. -/
def comparisonPolynomial {n : ℕ} (a : Fin n → ℝ) (x y : ℂ) : ℂ :=
  ∑ i, ∑ j, ((a i + a j : ℝ) : ℂ) * x^(i.val+1) * y^(j.val+1)

def Fisk1975 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), 0 < n → (∀ i, 0 < a i) → StrictMono a →
    ∀ x y : ℂ, ¬ (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) → comparisonPolynomial a x y ≠ 0

end FiskExteriorDisk
