import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact

namespace FeigenbaumTangency
open Set Function
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Complex scalar multiplication on a pair of real
vectors. The pair norm is the maximum of the real norms. -/
def complexPairScale (z : ℂ) : X×X →L[ℝ] X×X :=
  (z.re • ContinuousLinearMap.fst ℝ X X-z.im • ContinuousLinearMap.snd ℝ X X).prod
    (z.im • ContinuousLinearMap.fst ℝ X X+z.re • ContinuousLinearMap.snd ℝ X X)

@[simp] theorem complexPairScale_apply (z : ℂ) (x : X×X) :
    complexPairScale z x=(z.re • x.1-z.im • x.2,z.im • x.1+z.re • x.2) := rfl

theorem complexPairScale_one (x : X×X) : complexPairScale (1:ℂ) x=x := by
  simp

theorem complexPairScale_one_eq_id : complexPairScale (X:=X) 1=ContinuousLinearMap.id ℝ (X×X) :=
  ContinuousLinearMap.ext complexPairScale_one

theorem complexPairScale_mul (z w : ℂ) (x : X×X) :
    complexPairScale (z*w) x=complexPairScale z (complexPairScale w x) := by
  apply Prod.ext
  · simp only [complexPairScale_apply,Complex.mul_re,Complex.mul_im]
    module
  · simp only [complexPairScale_apply,Complex.mul_re,Complex.mul_im]
    module

theorem complexPairScale_real (s : ℝ) (x : X×X) : complexPairScale (s:ℂ) x=s • x := by
  apply Prod.ext <;> simp

theorem complexPairScale_sub_real (z : ℂ) (s : ℝ) (x : X×X) :
    complexPairScale (z-(s:ℂ)) x=complexPairScale z x-s • x := by
  apply Prod.ext
  · simp only [complexPairScale_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero,Prod.fst_sub,Prod.smul_fst]
    module
  · simp only [complexPairScale_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero,Prod.snd_sub,Prod.smul_snd]
    module

/-- A real operator acting on both coordinates. -/
def realPairMap (A : X→L[ℝ] Y) : X×X→L[ℝ] Y×Y := A.prodMap A

@[simp] theorem realPairMap_apply (A : X→L[ℝ] Y) (x : X×X) :
    realPairMap A x=(A x.1,A x.2) := rfl

theorem realPairMap_commutes_scale (A : X→L[ℝ] Y) (z : ℂ) (x : X×X) :
    realPairMap A (complexPairScale z x)=complexPairScale z (realPairMap A x) := by
  simp only [realPairMap_apply,complexPairScale_apply,map_add,map_sub,map_smul]

theorem realPairMap_norm_le {A : X→L[ℝ] Y} {r : ℝ} (hr : 0≤r)
    (hA : ∀ x, ‖A x‖≤r*‖x‖) (x : X×X) :
    ‖realPairMap A x‖≤r*‖x‖ := by
  rw [realPairMap_apply,Prod.norm_def]
  exact max_le ((hA x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hr))
    ((hA x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hr))

theorem complex_abs_re_add_abs_im_le (z : ℂ) :
    |z.re|+|z.im|≤((3:ℝ)/2)*‖z‖ := by
  have hsq : ‖z‖^2=|z.re|^2+|z.im|^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,sq_abs,pow_two,pow_two]
  have h : (|z.re|+|z.im|)^2≤(((3:ℝ)/2)*‖z‖)^2 := by
    nlinarith only [hsq,sq_nonneg (|z.re|-|z.im|),sq_nonneg ‖z‖]
  exact le_of_sq_le_sq h (mul_nonneg (by norm_num) (norm_nonneg z))

theorem complexPairScale_norm_le (z : ℂ) (x : X×X) :
    ‖complexPairScale z x‖≤((3:ℝ)/2)*‖z‖*‖x‖ := by
  have hr : ‖z.re • x.1‖≤ |z.re| * ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _)
  have hr' : ‖z.re • x.2‖≤ |z.re| * ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _)
  have hi : ‖z.im • x.2‖≤ |z.im| * ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _)
  have hi' : ‖z.im • x.1‖≤ |z.im| * ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_right (complex_abs_re_add_abs_im_le z) (norm_nonneg x)
  rw [complexPairScale_apply,Prod.norm_def]
  apply max_le
  · have hT := norm_sub_le (z.re • x.1) (z.im • x.2)
    linarith only [h,hr,hi,hT]
  · have hT := norm_add_le (z.im • x.1) (z.re • x.2)
    linarith only [h,hr',hi',hT]

theorem complexPairScale_inv_left {z : ℂ} (hz : z≠0) (x : X×X) :
    complexPairScale z⁻¹ (complexPairScale z x)=x := by
  rw [←complexPairScale_mul,inv_mul_cancel₀ hz,complexPairScale_one]

theorem complexPairScale_inv_right {z : ℂ} (hz : z≠0) (x : X×X) :
    complexPairScale z (complexPairScale z⁻¹ x)=x := by
  rw [←complexPairScale_mul,mul_inv_cancel₀ hz,complexPairScale_one]

#print axioms complexPairScale_mul
#print axioms complexPairScale_norm_le
end
end FeigenbaumTangency
