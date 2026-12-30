import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace FiskMatrixSum

def g (x : ℂ) : ℂ := (x+1)*(x+2)*(x+3)

def h (x : ℂ) : ℂ := (x+29)*(x+41)*(x+65)

noncomputable def z : ℂ := ⟨1,6*Real.sqrt 3⟩

theorem inputs_expand (x : ℂ) :
    g x = x^3+6*x^2+11*x+6 ∧ h x = x^3+135*x^2+5739*x+77285 := by
  unfold g h
  constructor <;> ring

theorem all_input_coefficients_positive :
    ∀ c ∈ ([1,6,11,6,1,135,5739,77285] : List ℝ), 0 < c := by
  intro c hc
  simp at hc
  rcases hc with e|e|e|e|e|e|e|e <;> norm_num [e]

private theorem three_negative_roots (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (w : ℂ)
    (hw : (w+(a : ℂ))*(w+(b : ℂ))*(w+(c : ℂ))=0) :
    w.im = 0 ∧ w.re < 0 := by
  have aux (r : ℝ) (hr : 0 < r) (e : w + (r : ℂ) = 0) :
      w.im = 0 ∧ w.re < 0 := by
    have s : w = -(r : ℂ) := by linear_combination e
    rw [s]
    simpa using hr
  rcases mul_eq_zero.mp hw with e|e
  · rcases mul_eq_zero.mp e with e|e
    · exact aux a ha e
    · exact aux b hb e
  · exact aux c hc e

theorem input_roots_real_negative (x : ℂ) :
    (g x = 0 → x.im = 0 ∧ x.re < 0) ∧
    (h x = 0 → x.im = 0 ∧ x.re < 0) := by
  unfold g h
  constructor
  · intro ha
    exact three_negative_roots 1 2 3 (by norm_num) (by norm_num)
      (by norm_num) x (by simpa using ha)
  · intro hb
    exact three_negative_roots 29 41 65 (by norm_num) (by norm_num)
      (by norm_num) x (by simpa using hb)

theorem matrix_forms_positive (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    0 < 72*u^2+144*u*v+73*v^2 ∧ 0 < u^2+2*u*v+2*v^2 := by
  have hv : 0 < (u+v)^2+v^2 := by
    by_contra hx
    rw [not_lt] at hx
    have e1 : v = 0 := by nlinarith [sq_nonneg (u+v), sq_nonneg v]
    have e2 : u = 0 := by rw [e1] at hx; nlinarith [sq_nonneg u]
    exact hn.elim (fun h => h e2) (fun h => h e1)
  constructor <;> nlinarith [sq_nonneg (u+v)]

def detPencil (x : ℂ) : ℂ :=
    (72*g x+h x)*(73*g x+2*h x)-(72*g x+h x)^2

theorem determinant_factorization (x : ℂ) :
    detPencil x = (g x+h x)*(73*x+713)*(x^2-2*x+109) := by
  unfold detPencil g h
  ring

theorem determinant_not_hurwitz : 0 < z.re ∧ detPencil z = 0 := by
  constructor
  · norm_num [z]
  · have e : z^2-2*z+109 = 0 := by
      apply Complex.ext
      · norm_num [z,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re]
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      · norm_num [z,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im]
        ring
    rw [determinant_factorization,e,mul_zero]

#print axioms inputs_expand
#print axioms all_input_coefficients_positive
#print axioms input_roots_real_negative
#print axioms matrix_forms_positive
#print axioms determinant_factorization
#print axioms determinant_not_hurwitz
end FiskMatrixSum
