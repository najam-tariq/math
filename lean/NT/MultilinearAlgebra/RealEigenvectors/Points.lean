import NT.MultilinearAlgebra.RealEigenvectors.Rotation

open Finset Polynomial MvPolynomial
open scoped BigOperators

namespace Qi.RealConstruction

def coordinate (i : Fin 3) : R3 := fun j => if j=i then 1 else 0

noncomputable def axial (i : Fin 3) : ℝ := dot axis (coordinate i)

theorem dot_coordinate (x : R3) (i : Fin 3) : dot x (coordinate i)=x i := by
  fin_cases i
  · change x 0*1+x 1*0+x 2*0=x 0
    ring
  · change x 0*0+x 1*1+x 2*0=x 1
    ring
  · change x 0*0+x 1*0+x 2*1=x 2
    ring

theorem axial_value (i : Fin 3) : axial i = ((i.val : ℝ)+1)/Real.sqrt 14 := by
  rw [axial,dot_coordinate]
  fin_cases i
  · change (1:ℝ)/Real.sqrt 14=((↑(0:ℕ) : ℝ)+1)/Real.sqrt 14
    norm_num
  · change (2:ℝ)/Real.sqrt 14=((↑(1:ℕ) : ℝ)+1)/Real.sqrt 14
    norm_num
  · change (3:ℝ)/Real.sqrt 14=((↑(2:ℕ) : ℝ)+1)/Real.sqrt 14
    norm_num

theorem axial_sq (i : Fin 3) : (axial i)^2 = ((i.val : ℝ)+1)^2/14 := by
  rw [axial_value,div_pow,Real.sq_sqrt (by norm_num)]

theorem axial_positive (i : Fin 3) : 0 < axial i := by
  rw [axial_value]
  positivity

theorem axial_sq_lt (i : Fin 3) : (axial i)^2 < 1 := by
  rw [axial_sq]
  fin_cases i <;> norm_num

theorem axial_sq_injective : Function.Injective (fun i : Fin 3 => (axial i)^2) := by
  intro i j h
  change (axial i)^2=(axial j)^2 at h
  rw [axial_sq,axial_sq] at h
  fin_cases i <;> fin_cases j <;> norm_num at *

noncomputable def radical (i : Fin 3) : ℝ := Real.sqrt (1-(axial i)^2)

theorem radical_positive (i : Fin 3) : 0 < radical i :=
  Real.sqrt_pos.mpr (sub_pos.mpr (axial_sq_lt i))

theorem radical_sq (i : Fin 3) : (radical i)^2=1-(axial i)^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (axial_sq_lt i).le)

noncomputable def perpendicular (i : Fin 3) : R3 :=
  (radical i)⁻¹ • (coordinate i-axial i • axis)

noncomputable def planePoint (i : Fin 3) : R3 :=
  axial i • axis + radical i • planeAxis

theorem coord_sq (i : Fin 3) : dot (coordinate i) (coordinate i)=1 := by
  rw [dot_coordinate]
  simp [coordinate]

theorem perp_axis (i : Fin 3) : dot axis (perpendicular i)=0 := by
  simp [perpendicular,dot_scale_r,dot_sub_r,axis_unit,axial]

theorem perp_unit (i : Fin 3) : dot (perpendicular i) (perpendicular i)=1 := by
  have h : dot (coordinate i-axial i • axis) (coordinate i-axial i • axis)= (radical i)^2 := by
    simp only [dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,coord_sq,axis_unit,radical_sq,
      dot_comm (coordinate i) axis]
    rw [show dot axis (coordinate i)=axial i from rfl]
    ring
  rw [perpendicular,dot_scale_l,dot_scale_r,h]
  have hp := (radical_positive i).ne'
  field_simp [hp]

theorem planePoint_axial (i : Fin 3) : dot axis (planePoint i)=axial i := by
  simp only [planePoint,dot_add_r,dot_scale_r,axis_unit,axes_perp,mul_one,mul_zero,add_zero]

theorem planePoint_unit (i : Fin 3) : dot (planePoint i) (planePoint i)=1 := by
  simp only [planePoint,dot_add_l,dot_add_r,dot_scale_l,dot_scale_r,
    axis_unit,planeAxis_unit,axes_perp,dot_comm planeAxis axis,
    mul_one,mul_zero,zero_add,add_zero]
  nlinarith only [radical_sq i]

noncomputable def plane : Submodule ℝ R3 := Submodule.span ℝ ({axis,planeAxis} : Set R3)

theorem planePoint_mem (i : Fin 3) : planePoint i ∈ plane := by
  have h₁ : axis ∈ plane := Submodule.subset_span (by simp)
  have h₂ : planeAxis ∈ plane := Submodule.subset_span (by simp)
  exact add_mem (plane.smul_mem _ h₁) (plane.smul_mem _ h₂)

theorem planePoint_nonscalar {i j : Fin 3} (hij : i≠j) (c : ℝ) :
    planePoint i ≠ c • planePoint j := by
  intro h
  have hu := congrArg (fun v => dot v v) h
  simp only [dot_scale_l,dot_scale_r,planePoint_unit,mul_one] at hu
  have ha := congrArg (dot axis) h
  simp only [dot_scale_r,planePoint_axial] at ha
  have hc : 0 < c := by
    have h := (axial_positive i)
    rw [ha] at h
    exact pos_of_mul_pos_left h (axial_positive j).le
  have hmul : (c-1)*(c+1)=0 := by nlinarith only [hu]
  have hc1 : c=1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by linarith))
  rw [hc1,one_mul] at ha
  exact hij (axial_sq_injective (congrArg (fun t : ℝ => t^2) ha))

/-- The three scalar interpolation nodes are the squared axial coordinates.
This is the Lagrange polynomial of degree at most two used in the witness. -/
noncomputable def interpolant (t v : Fin 3 → ℝ) : ℝ[X] :=
  ∑ i, Polynomial.C (v i) * ∏ j ∈ univ.erase i,
    ((Polynomial.X-Polynomial.C (t j))*Polynomial.C ((t i-t j)⁻¹))

theorem interpolant_values {t : Fin 3 → ℝ} (ht : Function.Injective t)
    (v : Fin 3 → ℝ) (i : Fin 3) : (interpolant t v).eval (t i)=v i := by
  classical
  unfold interpolant
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_prod,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · have hp : (∏ j ∈ univ.erase i, (t i-t j)*(t i-t j)⁻¹)=1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji := (mem_erase.mp hj).1
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (fun h => hji (ht h.symm)))
    rw [hp,mul_one]
  · intro j _ hji
    have hi : i∈univ.erase j := mem_erase.mpr ⟨hji.symm,mem_univ _⟩
    rw [Finset.prod_eq_zero hi (by simp),mul_zero]
  · simp

theorem interpolant_degree (t v : Fin 3 → ℝ) : (interpolant t v).natDegree ≤ 2 := by
  unfold interpolant
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_mul_le).trans
  rw [Polynomial.natDegree_C,zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc
    _ ≤ ∑ _j ∈ univ.erase i, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C,add_zero]
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    _ = 2 := by simp

noncomputable def halfAngleValue (i : Fin 3) : ℝ :=
  dot axis (cross (perpendicular i) planeAxis)/(1+dot (perpendicular i) planeAxis)

noncomputable def archivedAngle : ℝ[X] := interpolant (fun i => (axial i)^2) halfAngleValue

theorem archivedAngle_values (i : Fin 3) :
    archivedAngle.eval ((axial i)^2)=halfAngleValue i :=
  interpolant_values axial_sq_injective _ _

#print axioms planePoint_nonscalar
#print axioms archivedAngle_values

end Qi.RealConstruction
