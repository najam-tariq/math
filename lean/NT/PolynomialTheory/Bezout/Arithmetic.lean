import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace FiskBezout

def f (x y : ℂ) : ℂ := x ^ 2 + (6 + 10*y)*x + 5 + 30*y + 9*y^2

def g (x y : ℂ) : ℂ := x ^ 2 + (11 + 10*y)*x + 14 + 39*y + 9*y^2

noncomputable def w : ℂ := ⟨(1 : ℝ)/15, (12 : ℝ)/15⟩

private theorem pencil_ne_zero (r s t : ℝ) (x y : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) :
    (x + (r : ℂ) + 5*y) * (x + (t : ℂ) + 5*y) - ((s : ℂ) - 4*y)^2 ≠ 0 := by
  let a : ℂ := x + (r : ℂ) + 5*y
  let b : ℂ := (s : ℂ) - 4*y
  let d : ℂ := x + (t : ℂ) + 5*y
  change a*d - b^2 ≠ 0
  intro hdet
  let p : ℂ := -b
  let q : ℂ := a
  have h1 : a*p + b*q = 0 := by dsimp [p, q]; ring
  have h2 : b*p + d*q = 0 := by
    dsimp [p, q]
    calc
      b * -b + d*a = a*d - b^2 := by ring
      _ = 0 := hdet
  have hqi : 0 < q.im := by
    dsimp [q, a]
    simp
    linarith
  have hsum :
      p.re * (a*p + b*q).im - p.im * (a*p + b*q).re
       + q.re * (b*p + d*q).im - q.im * (b*p + d*q).re =
      x.im * (p.re^2+p.im^2+q.re^2+q.im^2)
       + y.im * (p.re^2+p.im^2+q.re^2+q.im^2
         + 4*(p.re-q.re)^2+4*(p.im-q.im)^2) := by
    simp only [a, b, d, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    norm_num
    ring
  rw [h1, h2] at hsum
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, zero_add, sub_zero] at hsum
  have hq2 : 0 < q.im^2 := pow_pos hqi _
  have hnorm : 0 < p.re^2+p.im^2+q.re^2+q.im^2 := by positivity
  have hnorm' : 0 < p.re^2+p.im^2+q.re^2+q.im^2
      + 4*(p.re-q.re)^2+4*(p.im-q.im)^2 := by positivity
  exact (ne_of_lt (add_pos (mul_pos hx hnorm) (mul_pos hy hnorm'))) hsum

theorem inputs_stable (x y : ℂ) (hx : 0 < x.im) (hy : 0 < y.im) :
    f x y ≠ 0 ∧ g x y ≠ 0 := by
  constructor
  · have heq : f x y = (x+1+5*y)*(x+5+5*y)-(0-4*y)^2 := by unfold f; ring
    rw [heq]
    simpa using pencil_ne_zero 1 0 5 x y hx hy
  · have heq : g x y = (x+2+5*y)*(x+9+5*y)*1-(-2-4*y)^2 := by unfold g; ring
    rw [heq, mul_one]
    simpa using pencil_ne_zero 2 (-2) 9 x y hx hy

def bez (u v y : ℂ) : ℂ :=
    (-29 + 6*y - 45*y^2) - (9+9*y)*(u+v) - 5*u*v

theorem bez_identity (u v y : ℂ) :
    f v y * g u y - f u y * g v y = (u-v) * bez u v y := by
  unfold f g bez
  ring

theorem bez_constant_has_right_half_plane_zero :
    0 < w.re ∧ bez 0 0 w = 0 := by
  constructor
  · norm_num [w]
  · apply Complex.ext <;>
      norm_num [w, bez, pow_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

def positiveInputs : List ℝ := [1,6,10,5,30,9,1,11,10,14,39,9]

theorem input_coefficients_positive :
    ∀ c ∈ positiveInputs, 0 < c := by
  intro c hc
  simp [positiveInputs] at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h <;> norm_num [h]

theorem fisk_question_210_counterexample :
    (∀ x y : ℂ, 0 < x.im → 0 < y.im → f x y ≠ 0 ∧ g x y ≠ 0) ∧
    (∀ c ∈ positiveInputs, 0 < c) ∧
    (∀ u v y : ℂ, f v y * g u y - f u y * g v y = (u-v) * bez u v y) ∧
    (∃ y : ℂ, 0 < y.re ∧ bez 0 0 y = 0) :=
  ⟨inputs_stable, input_coefficients_positive, bez_identity,
    ⟨w, bez_constant_has_right_half_plane_zero⟩⟩

#print axioms inputs_stable
#print axioms bez_identity
#print axioms bez_constant_has_right_half_plane_zero
#print axioms input_coefficients_positive
#print axioms fisk_question_210_counterexample
end FiskBezout
