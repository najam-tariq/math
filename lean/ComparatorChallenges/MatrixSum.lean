/- Frozen reference for family 012. Keep separate from the candidate import graph. -/
import NT.PolynomialTheory.MatrixSum.Statement
import NT.PolynomialTheory.MatrixSum.Arithmetic

open Polynomial Matrix
open scoped BigOperators

namespace FiskMatrixSum

noncomputable def gp : ℝ[X] := (X+C 1)*(X+C 2)*(X+C 3)
noncomputable def hp : ℝ[X] := (X+C 29)*(X+C 41)*(X+C 65)

theorem gp_expanded : gp = X^3+C 6*X^2+C 11*X+C 6 := by
  unfold gp
  norm_num [C_ofNat]
  ring

theorem hp_expanded : hp = X^3+C 135*X^2+C 5739*X+C 77285 := by
  unfold hp
  norm_num [C_ofNat]
  ring

theorem gp_qualifies : PositiveInputs gp 3 := by
  refine ⟨?_, ((Splits.X_add_C _).mul (Splits.X_add_C _)).mul (Splits.X_add_C _),?_⟩
  · rw [gp_expanded]
    compute_degree!
  · intro i hi
    interval_cases i <;> norm_num [gp_expanded,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]

theorem hp_qualifies : PositiveInputs hp 3 := by
  refine ⟨?_, ((Splits.X_add_C _).mul (Splits.X_add_C _)).mul (Splits.X_add_C _),?_⟩
  · rw [hp_expanded]
    compute_degree!
  · intro i hi
    interval_cases i <;> norm_num [hp_expanded,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]

noncomputable def inputPolynomials : Fin 2 → ℝ[X] := ![gp,hp]
def A : Matrix (Fin 2) (Fin 2) ℝ := !![72,72;72,73]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,2]
def inputMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A,B]

theorem actual_matrices_posDef : A.PosDef ∧ B.PosDef := by
  have hn (v : Fin 2 → ℝ) (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,Matrix.conjTranspose_apply]
  constructor
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos hA
    intro v hv
    have h := (matrix_forms_positive (v 0) (v 1) (hn v hv)).1
    simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    norm_num
    linarith
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos hB
    intro v hv
    have h := (matrix_forms_positive (v 0) (v 1) (hn v hv)).2
    simp only [B, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    norm_num
    linarith

theorem matrices_do_not_commute : A*B ≠ B*A := by
  intro h
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two] at h'

theorem actual_determinant_formula :
    determinantPolynomial inputPolynomials inputMatrices = (C 72*gp+hp)*(gp+hp) := by
  simp [determinantPolynomial, inputPolynomials, inputMatrices, Fin.sum_univ_two,
    Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, A,B,
    smul_eq_mul]
  norm_num [C_ofNat]
  ring

theorem actual_determinant_evaluation (x : ℂ) :
    (determinantPolynomial inputPolynomials inputMatrices).eval₂ Complex.ofRealHom x =
      detPencil x := by
  rw [actual_determinant_formula]
  simp [gp,hp,g,h,detPencil, eval₂_mul, eval₂_add, eval₂_X, eval₂_C]
  push_cast
  ring

theorem question213_false : ¬ Question213 := by
  intro h
  have hg : ∀ i, PositiveInputs (inputPolynomials i) 3 := by
    intro i
    fin_cases i
    · exact gp_qualifies
    · exact hp_qualifies
  have hM : ∀ i, (inputMatrices i).PosDef := by
    intro i
    fin_cases i
    · exact actual_matrices_posDef.1
    · exact actual_matrices_posDef.2
  have hn := h 2 2 3 (by decide) (by decide) inputPolynomials inputMatrices hg hM
  exact hn z determinant_not_hurwitz.1 ((actual_determinant_evaluation z).trans determinant_not_hurwitz.2)

#print axioms matrices_do_not_commute
#print axioms question213_false

end FiskMatrixSum
