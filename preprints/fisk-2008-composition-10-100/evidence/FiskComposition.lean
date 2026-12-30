import Mathlib

open Polynomial

namespace FiskComposition

def f {R : Type*} [CommRing R] (x u v w : R) : R :=
  (10 * x + 200 + 10 * u + v + w) *
    (10 * x + u + 10 * v + w) * (10 * x + u + v + 10 * w)

def g {R : Type*} [CommRing R] (y : R) : R := 1 + y
def q {R : Type*} [CommRing R] (y : R) : R := (1 + y) ^ 2

theorem f_stable (x u v w : ℂ) (hx : 0 ≤ x.im) (hu : 0 ≤ u.im)
    (hv : 0 ≤ v.im) (hw : 0 ≤ w.im)
    (hp : 0 < x.im + u.im + v.im + w.im) : f x u v w ≠ 0 := by
  have h₁ : (10 * x + 200 + 10 * u + v + w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have h₂ : (10 * x + u + 10 * v + w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have h₃ : (10 * x + u + v + 10 * w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  unfold f
  apply mul_ne_zero (mul_ne_zero _ _) _ <;>
    intro h <;> simp_all

theorem g_q_roots (z : ℂ) : (g z = 0 ↔ z = -1) ∧ (q z = 0 ↔ z = -1) := by
  simp only [g, q, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  exact ⟨⟨by intro h; linear_combination h, by rintro rfl; ring⟩,
    ⟨by intro h; linear_combination h, by rintro rfl; ring⟩⟩

theorem coefficient_two (x : ℝ) :
    (f (C x) (q (X : ℝ[X])) (g X) (g X)).coeff 2 =
      12 * (10 * x + 12)^2 + 1141 * (10 * x + 12) + 33800 := by
  let t := 10 * x + 12
  have h : f (C x) (q (X : ℝ[X])) (g X) (g X) =
    C ((t + 200) * t^2) + C (26*t*(t+200) + 22*t^2) * X +
      C (12*t^2 + 1141*t + 33800) * X^2 +
      C (26*(t+200) + 22*(169 + 2*t) + 260*t) * X^3 +
      C ((t+200) + 22*26 + 10*(169 + 2*t)) * X^4 +
      C 282 * X^5 + C 10 * X^6 := by
    simp only [f, q, g, t, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [h]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num [t]

theorem no_real_root (x : ℝ) :
    (f (C x) (q (X : ℝ[X])) (g X) (g X)).coeff 2 > 0 := by
  rw [coefficient_two]
  have h : 48 * (12 * (10 * x + 12)^2 + 1141 * (10 * x + 12) + 33800) =
      (24 * (10 * x + 12) + 1141)^2 + 320519 := by ring
  nlinarith [sq_nonneg (24 * (10*x+12) + 1141)]

#print axioms f_stable
#print axioms g_q_roots
#print axioms coefficient_two
#print axioms no_real_root

end FiskComposition
