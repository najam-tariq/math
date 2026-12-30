import NT.MathematicalPhysics.ExternalPotentials.TraceDerivative

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators NNReal

noncomputable section

variable {n : ℕ}

def diagonalDirection (lam : Fin n → ℝ≥0) (M : PolynomialMatrix n) :
    PolynomialMatrix n :=
  M.map (direction (coordinateVariance lam) traceWeight)

@[simp] theorem diagonalDirection_apply (lam : Fin n → ℝ≥0) (M : PolynomialMatrix n)
    (i j : Fin n) :
    diagonalDirection lam M i j = direction (coordinateVariance lam) traceWeight (M i j) :=
  rfl

theorem diagonalDirection_add (lam : Fin n → ℝ≥0) (A B : PolynomialMatrix n) :
    diagonalDirection lam (A+B)=diagonalDirection lam A+diagonalDirection lam B := by
  ext i j
  simp [Matrix.add_apply]

theorem diagonalDirection_mul (lam : Fin n → ℝ≥0) (A B : PolynomialMatrix n) :
    diagonalDirection lam (A*B)=diagonalDirection lam A*B+A*diagonalDirection lam B := by
  ext i j
  simp only [diagonalDirection_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,direction_mul,
    Finset.sum_add_distrib]

theorem diagonalDirection_hermitian (lam : Fin n → ℝ≥0) :
    diagonalDirection lam (hermitianPoly n)=Matrix.diagonal fun i => C (((((lam i)⁻¹:ℝ≥0):ℝ)):ℂ) := by
  ext i j
  simp [hermitianPoly,direction_hermitianEntry,Matrix.diagonal_apply]

theorem diagonalDirection_twice (lam : Fin n → ℝ≥0) :
    diagonalDirection lam (diagonalDirection lam (hermitianPoly n))=0 := by
  apply Matrix.ext
  intro i j
  simpa only [diagonalDirection_apply,hermitianPoly,Matrix.of_apply,Matrix.zero_apply]
    using direction_direction_hermitianEntry lam i j

theorem diagonalDirection_trace (lam : Fin n → ℝ≥0) (A : PolynomialMatrix n) :
    (diagonalDirection lam A).trace = direction (coordinateVariance lam) traceWeight A.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,diagonalDirection_apply]

/-- The ten choices of two Gaussian positions split into two cyclic classes. -/
theorem diagonalDirection_third_fifth (lam : Fin n → ℝ≥0) :
    let H := hermitianPoly n
    let δ := diagonalDirection lam
    let D := δ H
    (δ (δ (δ (H^5)))).trace =
      30*((D*D*D*H*H).trace+(D*D*H*D*H).trace) := by
  dsimp only
  set H := hermitianPoly n
  set δ := diagonalDirection lam
  set D := δ H
  have hz : δ D=0 := diagonalDirection_twice lam
  have hm (A B : PolynomialMatrix n) : δ (A*B)=δ A*B+A*δ B := diagonalDirection_mul lam A B
  have ha (A B : PolynomialMatrix n) : δ (A+B)=δ A+δ B := diagonalDirection_add lam A B
  have he : δ H = D := rfl
  have hx : δ (δ (δ (H^5))) = 6 • (H*H*D*D*D + H*D*H*D*D + H*D*D*H*D + H*D*D*D*H + D*H*H*D*D + D*H*D*H*D + D*H*D*D*H + D*D*H*H*D + D*D*H*D*H + D*D*D*H*H) := by
    rw [show H^5=H*H*H*H*H by noncomm_ring]
    simp only [hm,ha,he,hz,zero_mul,mul_zero,zero_add,add_zero]
    noncomm_ring
  have cyc0 : (H*H*D*D*D).trace = (D*D*D*H*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (H*H) (D*D*D)
  have cyc1 : (H*D*H*D*D).trace = (D*D*H*D*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (H*D*H) (D*D)
  have cyc2 : (H*D*D*H*D).trace = (D*D*H*D*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (H) (D*D*H*D)
  have cyc3 : (H*D*D*D*H).trace = (D*D*D*H*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (H) (D*D*D*H)
  have cyc4 : (D*H*H*D*D).trace = (D*D*D*H*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (D*H*H) (D*D)
  have cyc5 : (D*H*D*H*D).trace = (D*D*H*D*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (D*H*D*H) (D)
  have cyc6 : (D*H*D*D*H).trace = (D*D*H*D*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (D*H) (D*D*H)
  have cyc7 : (D*D*H*H*D).trace = (D*D*D*H*H).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (D*D*H*H) (D)
  rw [hx,Matrix.trace_smul]
  simp only [Matrix.trace_add, nsmul_eq_mul,cyc0,cyc1,cyc2,cyc3,cyc4,cyc5,cyc6,cyc7]
  ring

#print axioms diagonalDirection_third_fifth

#print axioms diagonalDirection_hermitian
#print axioms diagonalDirection_trace

end
end KontsevichExternal
