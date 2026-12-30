import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace BBLLoewner

noncomputable def PA (x y : ℂ) := (1+2*x+2*y+3*x*y)/8
noncomputable def PB (x y : ℂ) := (1+3*x+3*y+5*x*y)/12

private theorem ne_zero_of_im_pos (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by
  intro he
  rw [he, Complex.zero_im] at hz
  exact (lt_irrefl 0) hz

private theorem inv_im_neg (z : ℂ) (hz : 0 < z.im) : z⁻¹.im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz)
    (Complex.normSq_pos.mpr (ne_zero_of_im_pos z hz))

private theorem pencil_nonzero (u v t : ℂ) (hu : u.im < 0) (hv : v.im < 0)
    (ht : t.im ≤ 0) : (2+u+t)*(2+v+t)-(1+t)^2 ≠ 0 := by
  let a : ℂ := 2+u+t
  let b : ℂ := 1+t
  let d : ℂ := 2+v+t
  change a*d-b^2 ≠ 0
  intro h
  let p : ℂ := -b
  let q : ℂ := a
  have h1 : a*p+b*q=0 := by dsimp [p,q]; ring
  have h2 : b*p+d*q=0 := by
    dsimp [p,q]
    calc
      b * -b + d*a = a*d-b^2 := by ring
      _ = 0 := h
  have hqi : q.im < 0 := by
    dsimp [q,a]
    simp
    linarith
  have hsum :
      p.re * (a*p+b*q).im - p.im * (a*p+b*q).re
        + q.re * (b*p+d*q).im - q.im * (b*p+d*q).re =
      u.im*(p.re^2+p.im^2) + v.im*(q.re^2+q.im^2)
        + t.im*((p.re+q.re)^2+(p.im+q.im)^2) := by
    simp only [a,b,d,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    norm_num
    ring
  rw [h1,h2] at hsum
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, zero_add, sub_zero] at hsum
  have qp : 0 < q.im^2 := sq_pos_of_ne_zero (ne_of_lt hqi)
  have n1 : 0 ≤ p.re^2+p.im^2 := by positivity
  have n2 : 0 < q.re^2+q.im^2 := by positivity
  have n3 : 0 ≤ (p.re+q.re)^2+(p.im+q.im)^2 := by positivity
  have c1 := mul_nonpos_of_nonpos_of_nonneg hu.le n1
  have c2 := mul_neg_of_neg_of_pos hv n2
  have c3 := mul_nonpos_of_nonpos_of_nonneg ht n3
  linarith

theorem inputs_nonvanishing (x y : ℂ) (hx : 0 < x.im) (hy : 0 < y.im) :
    PA x y ≠ 0 ∧ PB x y ≠ 0 := by
  have hx0 := ne_zero_of_im_pos x hx
  have hy0 := ne_zero_of_im_pos y hy
  have h0 := pencil_nonzero x⁻¹ y⁻¹ 0 (inv_im_neg x hx) (inv_im_neg y hy)
    (by simp)
  have h1 := pencil_nonzero x⁻¹ y⁻¹ 1 (inv_im_neg x hx) (inv_im_neg y hy)
    (by simp)
  constructor
  · have he : PA x y = (x*y/8)*((2+x⁻¹+0)*(2+y⁻¹+0)-(1+0)^2) := by
      unfold PA
      field_simp
      ring
    rw [he]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hx0 hy0) (by norm_num)) h0
  · have he : PB x y = (x*y/12)*((2+x⁻¹+1)*(2+y⁻¹+1)-(1+1)^2) := by
      unfold PB
      field_simp
      ring
    rw [he]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hx0 hy0) (by norm_num)) h1

theorem one_step_proper_position (x y w : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) (hw : 0 < w.im) :
    PB x y + w*PA x y ≠ 0 := by
  let a : ℂ := 1+(3/2)*w
  have ha : 0 < a.im := by
    dsimp [a]
    norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im]
    linarith
  have hx0 := ne_zero_of_im_pos x hx
  have hy0 := ne_zero_of_im_pos y hy
  have ha0 := ne_zero_of_im_pos a ha
  have hd := pencil_nonzero x⁻¹ y⁻¹ a⁻¹
    (inv_im_neg x hx) (inv_im_neg y hy) (inv_im_neg a ha).le
  have he : PB x y + w*PA x y =
      (x*y*a/12)*((2+x⁻¹+a⁻¹)*(2+y⁻¹+a⁻¹)-(1+a⁻¹)^2) := by
    unfold PA PB
    field_simp
    simp only [a]
    ring
  rw [he]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hx0 hy0) ha0)
    (by norm_num)) hd

theorem normalized : PA 1 1 = 1 ∧ PB 1 1 = 1 := by norm_num [PA, PB]

theorem real_quadratic_forms :
    (∀ r s : ℝ, 0 ≤ 2*r^2 + 2*r*s + 2*s^2) ∧
    (∀ r s : ℝ, 0 ≤ 3*r^2 - 4*r*s + 3*s^2) ∧
    (∃ r s : ℝ, r^2 - 6*r*s + s^2 < 0) := by
  refine ⟨?_, ?_, ⟨1,1,by norm_num⟩⟩
  · intro r s
    nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg (r+s)]
  · intro r s
    nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg (r-s)]

#print axioms inputs_nonvanishing
#print axioms one_step_proper_position
#print axioms normalized
#print axioms real_quadratic_forms
end BBLLoewner
