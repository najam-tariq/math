module

public import Witness.ProjectiveThreeThreeSimple
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.ThreeThreePairTrace

abbrev K := ZMod 3
abbrev Mat := Matrix (Fin 3) (Fin 3) K
abbrev FreeEntries := Fin 7 → K

/-- The two trace equations eliminate two matrix entries. -/
def base (x : FreeEntries) : Mat :=
  !![x 0,x 1,x 2;0,x 3,x 4;x 5,x 6,-x 0-x 3]

def baseTrace (A : Mat) (x : FreeEntries) : K :=
  A 0 0*x 0 + A 0 2*x 5 + A 1 0*x 1 + A 1 1*x 3 + A 1 2*x 6 +
    A 2 0*x 2 + A 2 1*x 4 + A 2 2*(-x 0-x 3)

theorem baseTrace_eq (A : Mat) (x : FreeEntries) : baseTrace A x = (A*base x).trace := by
  simp [baseTrace,base,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]
  ring

def complete (A : Mat) (x : FreeEntries) : Mat :=
  let B := base x
  B + Matrix.single 1 0 (-baseTrace A x / A 0 1)

def traceSquare (A : Mat) : K :=
  A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 + 2 *
    (A 0 1*A 1 0 + A 0 2*A 2 0 + A 1 2*A 2 1)

theorem traceSquare_eq (A : Mat) : traceSquare A = (A^2).trace := by
  simp [traceSquare,pow_two,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem trace_zero_of_cube_one (A : Mat) (h : A^3 = 1) : A.trace = 0 := by
  have ht := ZMod.trace_pow_card A
  have cube : ∀ z : K, z^3 = z := by decide +kernel
  rw [h,cube] at ht
  rw [ht.symm, Matrix.trace_one, Fintype.card_fin]
  decide +kernel

/-- Every actual matrix satisfying the two trace equations occurs among
the seven freely chosen entries, when the pivot coefficient is nonzero. -/
theorem exists_freeEntries_of_trace (A B : Mat) (hp : A 0 1 ≠ 0)
    (hB : B.trace = 0) (hAB : (A*B).trace = 0) : ∃ x : FreeEntries, B = complete A x := by
  let x : FreeEntries := ![B 0 0,B 0 1,B 0 2,B 1 1,B 1 2,B 2 0,B 2 1]
  have h22 : B 2 2 = -B 0 0-B 1 1 := by
    rw [Matrix.trace,Fin.sum_univ_three] at hB
    change B 0 0 + B 1 1 + B 2 2 = 0 at hB
    linear_combination hB
  have hform : B = base x + Matrix.single 1 0 (B 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [base,x,h22,Matrix.single]
  have ht : (A*base x).trace + A 0 1 * B 1 0 = 0 := by
    have he := hAB
    rw [hform,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,op_smul_eq_mul] at he
    simpa only [mul_comm (B 1 0) (A 0 1)] using he
  have hf : B 1 0 = -(A*base x).trace / A 0 1 := by
    apply (eq_div_iff hp).mpr
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_right ht
  refine ⟨x,?_⟩
  rw [complete,baseTrace_eq,← hf,← hform]

#print axioms trace_zero_of_cube_one
#print axioms exists_freeEntries_of_trace

end HS.AlmostSimple.ThreeThreePairTrace
