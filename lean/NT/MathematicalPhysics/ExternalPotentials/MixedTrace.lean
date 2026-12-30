import NT.MathematicalPhysics.ExternalPotentials.MixedCovariance
import NT.MathematicalPhysics.ExternalPotentials.TraceDerivative

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators NNReal

noncomputable section

variable {n : ℕ}

def inverseDiagonal (lam : Fin n → ℝ≥0) : PolynomialMatrix n :=
  Matrix.diagonal fun i => C (inversePrecision lam i)

theorem inverseDiagonal_two (lam : Fin n → ℝ≥0) :
    inverseDiagonal lam * inverseDiagonal lam = Matrix.diagonal fun i => C (inversePrecision lam i ^ 2) := by
  simp only [inverseDiagonal, Matrix.diagonal_mul_diagonal, pow_two, map_mul]

theorem inverseDiagonal_three (lam : Fin n → ℝ≥0) :
    inverseDiagonal lam * inverseDiagonal lam * inverseDiagonal lam =
      Matrix.diagonal fun i => C (inversePrecision lam i ^ 3) := by
  rw [inverseDiagonal_two]
  simp only [inverseDiagonal, Matrix.diagonal_mul_diagonal, pow_succ _ 2, map_mul]

private theorem wick_const_entry_pair (lam : Fin n → ℝ≥0) (i j : Fin n) (c : ℂ) :
    wick (coordinateVariance lam) (C c*hermitianEntry i j*hermitianEntry j i) =
      c*entryCovariance lam i j := by
  rw [mul_assoc, ← smul_eq_C_mul,map_smul,wick_entry_pair,smul_eq_mul]

theorem wick_trace_consecutive (lam : Fin n → ℝ≥0) :
    let H := hermitianPoly n
    let D := inverseDiagonal lam
    wick (coordinateVariance lam) (D*D*D*H*H).trace =
      ∑ i, ∑ j, inversePrecision lam i ^ 3 * entryCovariance lam i j := by
  dsimp only
  rw [inverseDiagonal_three]
  rw [Matrix.trace,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,map_sum]
  simp only [Matrix.diagonal_mul,hermitianPoly,Matrix.of_apply,wick_const_entry_pair]

theorem wick_trace_separated (lam : Fin n → ℝ≥0) :
    let H := hermitianPoly n
    let D := inverseDiagonal lam
    wick (coordinateVariance lam) (D*D*H*D*H).trace =
      ∑ i, ∑ j, (inversePrecision lam i ^ 2 * inversePrecision lam j)*entryCovariance lam i j := by
  dsimp only
  rw [inverseDiagonal_two]
  rw [Matrix.trace,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,map_sum]
  simp only [inverseDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,hermitianPoly,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show C (inversePrecision lam i ^ 2) * hermitianEntry i j * C (inversePrecision lam j) *
      hermitianEntry j i = C (inversePrecision lam i ^ 2 * inversePrecision lam j) *
        hermitianEntry i j * hermitianEntry j i by rw [map_mul]; ring]
  exact wick_const_entry_pair lam i j _

theorem wick_trace_two_classes (lam : Fin n → ℝ≥0) (hl : ∀ i, 0 < lam i) :
    let H := hermitianPoly n
    let D := inverseDiagonal lam
    wick (coordinateVariance lam) ((D*D*D*H*H).trace+(D*D*H*D*H).trace) =
      2*(∑ i, inversePrecision lam i ^ 3)*(∑ i, inversePrecision lam i) := by
  dsimp only
  rw [map_add,wick_trace_consecutive,wick_trace_separated]
  simp_rw [← Finset.sum_add_distrib,← add_mul]
  exact weighted_entry_covariance_sum lam hl

#print axioms wick_trace_two_classes

end
end KontsevichExternal
