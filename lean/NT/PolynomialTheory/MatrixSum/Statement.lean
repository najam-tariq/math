import Mathlib

open Polynomial
open scoped BigOperators

namespace FiskMatrixSum

/-- Fisk's P^pos(r): real-rooted, degree r, and positive in every coefficient. -/
def PositiveInputs (p : ℝ[X]) (r : ℕ) : Prop :=
  p.natDegree = r ∧ p.Splits ∧ ∀ i ≤ r, 0 < p.coeff i

/-- The determinant of the entire matrix of polynomials, with no entrywise
replacement of the determinant. -/
noncomputable def determinantPolynomial {n d : ℕ}
    (f : Fin n → ℝ[X]) (M : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ[X] :=
  Matrix.det (∑ i, f i • (M i).map Polynomial.C)

def Hurwitz (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, 0 < z.re → p.eval₂ Complex.ofRealHom z ≠ 0

/-- Question 213 (v1), Question 193 (v2) of Fisk's preprint. -/
def Question213 : Prop :=
  ∀ (n d r : ℕ) (_ : 0 < n) (_ : 0 < d)
    (f : Fin n → ℝ[X]) (M : Fin n → Matrix (Fin d) (Fin d) ℝ),
    (∀ i, PositiveInputs (f i) r) → (∀ i, (M i).PosDef) →
    Hurwitz (determinantPolynomial f M)

end FiskMatrixSum
