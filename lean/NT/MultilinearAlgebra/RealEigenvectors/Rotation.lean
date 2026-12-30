import NT.MultilinearAlgebra.RealEigenvectors.Localization

open Finset Polynomial
open scoped BigOperators

namespace Qi.RealConstruction

abbrev R3 := Fin 3 → ℝ

def dot (x y : R3) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2

def cross (x y : R3) : R3 :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

theorem dot_comm (a b : R3) : dot a b = dot b a := by unfold dot; ring
theorem dot_add_r (a b c : R3) : dot a (b+c) = dot a b+dot a c := by
  simp [dot,Pi.add_apply]
  ring
theorem dot_sub_r (a b c : R3) : dot a (b-c) = dot a b-dot a c := by
  simp [dot,Pi.sub_apply]
  ring
theorem dot_scale_r (a b : R3) (r : ℝ) : dot a (r • b) = r*dot a b := by
  simp [dot,Pi.smul_apply]
  ring
theorem dot_add_l (a b c : R3) : dot (a+b) c = dot a c+dot b c := by
  simp [dot,Pi.add_apply]
  ring
theorem dot_sub_l (a b c : R3) : dot (a-b) c = dot a c-dot b c := by
  simp [dot,Pi.sub_apply]
  ring
theorem dot_scale_l (a b : R3) (r : ℝ) : dot (r • a) b = r*dot a b := by
  simp [dot,Pi.smul_apply]
  ring

@[simp] theorem dot_cross_a (a x : R3) : dot a (cross a x)=0 := by
  simp [dot,cross]
  ring
@[simp] theorem dot_cross_x (a x : R3) : dot x (cross a x)=0 := by
  simp [dot,cross]
  ring
@[simp] theorem dot_cross_a' (a x : R3) : dot (cross a x) a=0 := by rw [dot_comm,dot_cross_a]
@[simp] theorem dot_cross_x' (a x : R3) : dot (cross a x) x=0 := by rw [dot_comm,dot_cross_x]

theorem cross_add_r (a b c : R3) : cross a (b+c)=cross a b+cross a c := by
  funext i
  fin_cases i <;> simp [cross,Pi.add_apply] <;> ring
theorem cross_sub_r (a b c : R3) : cross a (b-c)=cross a b-cross a c := by
  funext i
  fin_cases i <;> simp [cross,Pi.sub_apply] <;> ring
theorem cross_scale_r (a b : R3) (r : ℝ) : cross a (r • b)=r • cross a b := by
  funext i
  fin_cases i <;> simp [cross,Pi.smul_apply] <;> ring
@[simp] theorem cross_self (a : R3) : cross a a=0 := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem double_cross (a x : R3) :
    cross a (cross a x) = dot a x • a - dot a a • x := by
  funext i
  fin_cases i <;> simp [cross,dot,Pi.sub_apply,Pi.smul_apply] <;> ring

theorem cross_sq (a x : R3) : dot (cross a x) (cross a x) = dot a a*dot x x-(dot a x)^2 := by
  simp [dot,cross]
  ring

def rotate (a : R3) (c s : ℝ) (x : R3) : R3 :=
  dot a x • a + c • (x-dot a x • a) + s • cross a x

theorem rotate_axis {a : R3} (ha : dot a a=1) (c s : ℝ) (x : R3) :
    dot a (rotate a c s x)=dot a x := by
  simp [rotate, dot_add_r,dot_sub_r,dot_scale_r,ha]

theorem rotate_cross {a : R3} (ha : dot a a=1) (c s : ℝ) (x : R3) :
    cross a (rotate a c s x)=c • cross a x+s • (dot a x • a-x) := by
  simp [rotate,cross_add_r,cross_sub_r,cross_scale_r,double_cross,ha]

theorem rotate_norm {a : R3} (ha : dot a a=1) {c s : ℝ} (hcs : c^2+s^2=1)
    (x : R3) : dot (rotate a c s x) (rotate a c s x) = dot x x := by
  simp only [rotate,dot_add_r,dot_sub_r,dot_scale_r,dot_add_l,dot_sub_l,dot_scale_l,
    dot_cross_a,dot_cross_x,dot_cross_a',dot_cross_x',cross_sq,ha,dot_comm x a]
  linear_combination (dot x x-(dot a x)^2)*hcs

theorem rotate_inverse {a : R3} (ha : dot a a=1) {c s : ℝ} (hcs : c^2+s^2=1)
    (x : R3) : rotate a c (-s) (rotate a c s x)=x := by
  change dot a (rotate a c s x) • a +
    c • (rotate a c s x-dot a (rotate a c s x) • a) +
    (-s) • cross a (rotate a c s x) = x
  rw [rotate_axis ha,rotate_cross ha]
  unfold rotate
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (x i-(dot a x)*a i)*hcs

noncomputable def axis : R3 := ![1/Real.sqrt 14,2/Real.sqrt 14,3/Real.sqrt 14]
noncomputable def planeAxis : R3 := ![2/Real.sqrt 5,-1/Real.sqrt 5,0]

theorem axis_unit : dot axis axis=1 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤14)
  have hn := Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<14)
  change (1/Real.sqrt 14)*(1/Real.sqrt 14)+(2/Real.sqrt 14)*(2/Real.sqrt 14)+
    (3/Real.sqrt 14)*(3/Real.sqrt 14)=1
  field_simp [hn]
  nlinarith only [hh]

theorem planeAxis_unit : dot planeAxis planeAxis=1 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hn := Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<5)
  change (2/Real.sqrt 5)*(2/Real.sqrt 5)+(-1/Real.sqrt 5)*(-1/Real.sqrt 5)+0*0=1
  field_simp [hn]
  nlinarith only [hh]

theorem axes_perp : dot axis planeAxis=0 := by
  change (1/Real.sqrt 14)*(2/Real.sqrt 5)+(2/Real.sqrt 14)*(-1/Real.sqrt 5)+
    (3/Real.sqrt 14)*0=0
  ring

/-- The cosine/sine of the archived half-angle parametrization. -/
noncomputable def halfCos (q : ℝ) : ℝ := (1-q^2)/(1+q^2)
noncomputable def halfSin (q : ℝ) : ℝ := 2*q/(1+q^2)

theorem half_unit (q : ℝ) : halfCos q^2+halfSin q^2=1 := by
  unfold halfCos halfSin
  have h : 0 < 1+q^2 := by positivity
  field_simp [h.ne']
  ring

/-- On the sphere this is the exact form of the archived nonlinear twist.
The argument of the half angle is the square of the axial coordinate. -/
noncomputable def twist (q : ℝ → ℝ) (x : R3) : R3 :=
  rotate axis (halfCos (q ((dot axis x)^2))) (halfSin (q ((dot axis x)^2))) x

noncomputable def untwist (q : ℝ → ℝ) (x : R3) : R3 :=
  rotate axis (halfCos (q ((dot axis x)^2))) (-halfSin (q ((dot axis x)^2))) x

theorem twist_inverse (q : ℝ → ℝ) (x : R3) : untwist q (twist q x)=x := by
  unfold untwist
  have he : dot axis (twist q x)=dot axis x := rotate_axis axis_unit _ _ _
  rw [he]
  exact rotate_inverse axis_unit (half_unit _) x

theorem untwist_inverse (q : ℝ → ℝ) (x : R3) : twist q (untwist q x)=x := by
  unfold twist
  have he : dot axis (untwist q x)=dot axis x := rotate_axis axis_unit _ _ _
  rw [he]
  have hp : halfCos (q ((dot axis x)^2))^2 + (-halfSin (q ((dot axis x)^2)))^2=1 := by
    simpa using half_unit (q ((dot axis x)^2))
  simpa only [untwist,neg_neg] using rotate_inverse axis_unit hp x

theorem twist_preserves_norm (q : ℝ → ℝ) (x : R3) : dot (twist q x) (twist q x)=dot x x :=
  rotate_norm axis_unit (half_unit _) x

#print axioms twist_inverse
#print axioms twist_preserves_norm

end Qi.RealConstruction
