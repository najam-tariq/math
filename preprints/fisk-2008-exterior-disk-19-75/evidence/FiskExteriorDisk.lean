import Mathlib

namespace FiskExteriorDisk

noncomputable def t : ℝ := Real.sqrt (5/6)
noncomputable def z : ℂ := ⟨-6/17, 18*t/17⟩
noncomputable def zbar : ℂ := ⟨-6/17, -18*t/17⟩

def s {R : Type*} [CommRing R] (u : R) : R := 1+u+u^2
def a {R : Type*} [CommRing R] (u : R) : R := 18+36*u+145*u^2

def sourcePolynomial (u v : ℂ) : ℂ :=
  (18+18)*u*v + (18+36)*(u*v^2+u^2*v) + (18+145)*(u*v^3+u^3*v) +
  (36+36)*u^2*v^2 + (36+145)*(u^2*v^3+u^3*v^2) + (145+145)*u^3*v^3

theorem increasing_coefficients : (0 : ℝ) < 18 ∧ (18 : ℝ) < 36 ∧ (36 : ℝ) < 145 := by
  norm_num

theorem factor_source (u v : ℂ) :
    sourcePolynomial u v = u*v*(a u*s v+s u*a v) := by
  unfold sourcePolynomial a s
  ring

private theorem t_sq : t^2 = (5/6 : ℝ) := Real.sq_sqrt (by norm_num)

theorem exterior : 1 < Complex.normSq z ∧ 1 < Complex.normSq zbar := by
  constructor <;> simp only [z,zbar,Complex.normSq_apply] <;> nlinarith [t_sq]

theorem zero : sourcePolynomial z zbar = 0 := by
  rw [factor_source]
  suffices e : a z*s zbar + s z*a zbar = 0 by rw [e, mul_zero]
  have t_four : t^4 = (5/6 : ℝ)^2 := by
    calc t^4 = (t^2)^2 := by ring
      _ = _ := by rw [t_sq]
  apply Complex.ext
  · norm_num [s,a,z,zbar,pow_two, Complex.add_re,Complex.mul_re,Complex.add_im,
      Complex.mul_im]
    nlinarith [t_sq,t_four]
  · norm_num [s,a,z,zbar,pow_two, Complex.add_re,Complex.mul_re,Complex.add_im,
      Complex.mul_im]
    ring

#print axioms exterior
#print axioms zero

end FiskExteriorDisk
