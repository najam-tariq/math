import NT.PolynomialTheory.Bezout.Inputs

namespace FiskBezout

/-- Add lambda times the archived rank-one update C=(1,-2)(1,-2)^T
to the pencil for the first input. -/
def updatedPencil (x y t : ℂ) : ℂ :=
  (x+1+5*y+t)*(x+5+5*y+4*t)-(-4*y-2*t)^2

theorem updatedPencil_affine (x y t : ℂ) :
    updatedPencil x y t = f x y + t*(g x y-f x y) := by
  unfold updatedPencil f g
  ring

theorem updatedPencil_stable (x y t : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) (ht : 0 ≤ t.im) :
    updatedPencil x y t ≠ 0 := by
  let a : ℂ := x+1+5*y+t
  let b : ℂ := -4*y-2*t
  let d : ℂ := x+5+5*y+4*t
  change a*d-b^2 ≠ 0
  intro hdet
  let p := -b
  let q := a
  have h1 : a*p+b*q=0 := by dsimp [p,q]; ring
  have h2 : b*p+d*q=0 := by
    dsimp [p,q]
    linear_combination hdet
  have hq : 0 < q.im := by
    dsimp [q,a]
    norm_num [Complex.add_im,Complex.mul_im]
    linarith
  have hsum :
      p.re*(a*p+b*q).im-p.im*(a*p+b*q).re +
        q.re*(b*p+d*q).im-q.im*(b*p+d*q).re =
      x.im*(p.re^2+p.im^2+q.re^2+q.im^2) +
      y.im*(p.re^2+p.im^2+q.re^2+q.im^2+4*(p.re-q.re)^2+4*(p.im-q.im)^2) +
      t.im*((p.re-2*q.re)^2+(p.im-2*q.im)^2) := by
    simp only [a,b,d,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im]
    norm_num
    ring
  rw [h1,h2] at hsum
  simp only [Complex.zero_re,Complex.zero_im,mul_zero,sub_zero,zero_add] at hsum
  have hq2 := sq_pos_of_pos hq
  have hn : 0 < p.re^2+p.im^2+q.re^2+q.im^2 := by positivity
  have h1 : 0 < x.im*(p.re^2+p.im^2+q.re^2+q.im^2) := mul_pos hx hn
  have h2 : 0 ≤ y.im*(p.re^2+p.im^2+q.re^2+q.im^2+4*(p.re-q.re)^2+4*(p.im-q.im)^2) := by
    positivity
  have h3 : 0 ≤ t.im*((p.re-2*q.re)^2+(p.im-2*q.im)^2) := by positivity
  linarith

theorem joint_stability (x y z : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) (hz : 0 < z.im) :
    evalXY fp x y + z*evalXY gp x y ≠ 0 := by
  have hzi : 0 < (1+z).im := by simpa using hz
  have hden : 1+z ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hzi
    exact (lt_irrefl _ hzi)
  have ht : 0 < (z/(1+z)).im := by
    rw [Complex.div_im]
    have hn : z.im*(1+z).re-z.re*(1+z).im = z.im := by simp; ring
    rw [← sub_div,hn]
    exact div_pos hz (Complex.normSq_pos.mpr hden)
  rw [fp_eval,gp_eval]
  have he : f x y + z*g x y = (1+z)*updatedPencil x y (z/(1+z)) := by
    rw [updatedPencil_affine]
    field_simp [hden]
    ring
  rw [he]
  exact mul_ne_zero hden (updatedPencil_stable x y _ hx hy ht.le)

#print axioms joint_stability

end FiskBezout
