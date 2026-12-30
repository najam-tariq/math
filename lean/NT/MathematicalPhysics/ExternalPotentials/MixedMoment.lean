import NT.MathematicalPhysics.ExternalPotentials.MixedWords
import NT.MathematicalPhysics.ExternalPotentials.MixedTrace

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators NNReal

noncomputable section

variable {n : ℕ}

def inverseTrace (lam : Fin n → ℝ≥0) (k : ℕ) : ℂ :=
  ∑ i, inversePrecision lam i ^ k

theorem variance_trace (lam : Fin n → ℝ≥0) :
    variance (coordinateVariance lam) traceWeight=inverseTrace lam 1 := by
  unfold variance inverseTrace
  simp [Fintype.sum_sum_type,traceWeight,coordinateVariance,coordinatePrecision,inversePrecision]

theorem diagonalDirection_inverseDiagonal (lam : Fin n → ℝ≥0) :
    diagonalDirection lam (hermitianPoly n)=inverseDiagonal lam := by
  rw [diagonalDirection_hermitian]
  simp [inverseDiagonal,inversePrecision]

theorem mixed_trace_cumulant (lam : Fin n → ℝ≥0) (hl : ∀ i, 0<lam i) :
    let w := coordinateVariance lam
    let L := linearObservable (traceWeight (n := n))
    let P := tracePower n 5
    wick w (L^3*P)-3*inverseTrace lam 1*wick w (L*P) =
      60*inverseTrace lam 1*inverseTrace lam 3 := by
  dsimp only
  rw [← variance_trace,third_mixed_moment,variance_trace]
  have h := diagonalDirection_third_fifth lam
  dsimp only at h
  simp only [diagonalDirection_trace,diagonalDirection_inverseDiagonal] at h
  rw [tracePower,h]
  rw [show (30:Poly (Coord n))=C (30:ℂ) from (map_ofNat MvPolynomial.C 30).symm,
    ← smul_eq_C_mul,map_smul,smul_eq_mul,wick_trace_two_classes lam hl]
  simp only [inverseTrace,pow_one]
  ring

#print axioms mixed_trace_cumulant

end
end KontsevichExternal
