import Mathlib

namespace AKLT

open Complex
open scoped BigOperators ComplexConjugate

abbrev Vec3 := Fin 3 → ℝ

def dot (x y : Vec3) : ℝ := ∑ i, x i*y i

structure Spinor where
  u : ℂ
  v : ℂ

noncomputable def Spinor.mass (x : Spinor) : ℝ := normSq x.u+normSq x.v

noncomputable def Spinor.bloch (x : Spinor) : Vec3 :=
  ![2*(conj x.u*x.v).re,2*(conj x.u*x.v).im,normSq x.u-normSq x.v]

noncomputable def Spinor.singlet (x y : Spinor) : ℂ := x.u*y.v-x.v*y.u

theorem bloch_norm (x : Spinor) : dot x.bloch x.bloch=x.mass^2 := by
  simp [dot,Fin.sum_univ_three,Spinor.bloch,Spinor.mass,normSq_apply,mul_re,mul_im]
  ring

/-- The pointwise coherent-state factor on a single original AKLT edge. -/
theorem singlet_bloch (x y : Spinor) :
    normSq (x.singlet y)=(x.mass*y.mass-dot x.bloch y.bloch)/2 := by
  simp [Spinor.singlet,Spinor.mass,Spinor.bloch,dot,Fin.sum_univ_three,
    normSq_apply,mul_re,mul_im]
  ring

theorem staggered_bond (x y : Spinor) (hx : x.mass=1) (hy : y.mass=1)
    (e f : ℝ) (hef : e*f = -1) :
    2*normSq (x.singlet y)=1+dot (fun i => e*x.bloch i) (fun i => f*y.bloch i) := by
  rw [singlet_bloch,hx,hy]
  have hd : dot (fun i => e*x.bloch i) (fun i => f*y.bloch i) = -dot x.bloch y.bloch := by
    unfold dot
    calc
      _ = ∑ i, (e*f)*(x.bloch i*y.bloch i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.mul_sum,hef,neg_one_mul]
  rw [hd]
  ring

theorem dot_bound_unit {u v : Vec3} (hu : dot u u=1) (hv : dot v v=1) :
    |dot u v|≤1 := by
  rw [abs_le]
  simp only [dot,Fin.sum_univ_three] at hu hv ⊢
  constructor
  · nlinarith only [hu,hv,sq_nonneg (u 0+v 0),sq_nonneg (u 1+v 1),sq_nonneg (u 2+v 2)]
  · nlinarith only [hu,hv,sq_nonneg (u 0-v 0),sq_nonneg (u 1-v 1),sq_nonneg (u 2-v 2)]

theorem component_bound_unit {u : Vec3} (hu : dot u u=1) (i : Fin 3) : |u i|≤1 := by
  simp only [dot,Fin.sum_univ_three] at hu
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  fin_cases i
  · change u 0 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu,sq_nonneg (u 1),sq_nonneg (u 2)]
  · change u 1 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu,sq_nonneg (u 0),sq_nonneg (u 2)]
  · change u 2 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu,sq_nonneg (u 0),sq_nonneg (u 1)]

#print axioms staggered_bond

end AKLT
