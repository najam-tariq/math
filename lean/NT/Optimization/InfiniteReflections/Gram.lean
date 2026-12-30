import Mathlib

open Matrix

namespace GaoHan

def G : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1/2, 1/2; 1/2, 1, 1/2; 1/2, 1/2, 1]

def R₁ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, 0, 0; 2/3, 1, 0; 2/3, 0, 1]

def R₂ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 2/3, 0; 0, -1, 0; 0, 2/3, 1]

theorem reflection_preserves_gram :
    R₁.transpose * G * R₁ = G ∧ R₂.transpose * G * R₂ = G := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R₁, R₂, G, Matrix.mul_apply, Fin.sum_univ_succ]

theorem two_reflections_trace : Matrix.trace (R₁ * R₂) = (-5 : ℚ) / 9 := by
  norm_num [R₁, R₂, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]

#print axioms reflection_preserves_gram
#print axioms two_reflections_trace

end GaoHan
