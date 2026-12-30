import Mathlib

namespace FGTrace

abbrev Mat₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

theorem mul_at (A B : Mat₂ R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_inverse_product (A B : Mat₂ R) :
    (A * B.adjugate).trace = A.trace * B.trace - (A * B).trace := by
  simp [Matrix.trace_fin_two, mul_at, Matrix.adjugate_fin_two]
  ring

theorem trace_adjugate (A : Mat₂ R) : A.adjugate.trace = A.trace := by
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]

theorem trace_square_left (A B : Mat₂ R) :
    ((A * A) * B).trace = A.trace * (A * B).trace - A.det * B.trace := by
  simp [Matrix.trace_fin_two, mul_at, Matrix.det_fin_two]
  ring

theorem trace_square (A : Mat₂ R) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace_fin_two, mul_at, Matrix.det_fin_two]
  ring

theorem det_adjugate (A : Mat₂ R) : A.adjugate.det = A.det := by
  simp [Matrix.adjugate_fin_two, Matrix.det_fin_two]
  ring

/-- For the based loop a²b⁻¹ this is the determinant-one trace of its
square; the adjugate is the inverse when the determinant is one. -/
def traceLoop (A B : Mat₂ R) : R :=
  let D := (A * A) * B.adjugate
  (D * D).trace

def first (x z : R) : R := x ^ 2 * z ^ 2

def second (x y z : R) : R :=
  x ^ 2 * (x ^ 2 - 2) * y ^ 2 + (y ^ 2 - 2) + 2 * ((x ^ 2 - 2) + 1) * (x * y * z)

theorem trace_split (A B : Mat₂ R) (ha : A.det = 1) (hb : B.det = 1)
    {x y z : R} (hx : A.trace = x) (hy : B.trace = y) (hz : (A * B).trace = -z) :
    traceLoop A B = first x z + second x y z := by
  have hd : ((A * A) * B.adjugate).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, det_adjugate, ha, hb, one_mul, one_mul]
  unfold traceLoop
  rw [trace_square, hd, trace_square_left, ha, one_mul, trace_inverse_product,
    trace_adjugate, hx, hy, hz]
  unfold first second
  ring

theorem traceLoop_sign_left (A B : Mat₂ R) : traceLoop (-A) B = traceLoop A B := by
  simp [traceLoop]

#print axioms trace_split

end FGTrace
