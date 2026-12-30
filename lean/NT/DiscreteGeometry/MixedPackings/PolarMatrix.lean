import NT.DiscreteGeometry.MixedPackings.PeriodicNonlinear
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

open Set Filter Matrix Real
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator
namespace TSStack
noncomputable section

/-- The right polar factor, obtained from the actual real matrix
of the nearby affine deformation. -/
def polarStretch (F : Mat4) : Mat4 := CFC.sqrt (Fᵀ*F)

def polarOrthogonal (F : Mat4) : Mat4 := F*(polarStretch F)⁻¹

theorem transpose_mul_self_posSemidef (F : Mat4) : (Fᵀ*F).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self F

theorem polarStretch_sq (F : Mat4) : polarStretch F*polarStretch F=Fᵀ*F := by
  simpa only [polarStretch,pow_two] using
    CFC.sq_sqrt (Fᵀ*F) (transpose_mul_self_posSemidef F).nonneg

theorem polarStretch_symmetric (F : Mat4) : (polarStretch F)ᵀ=polarStretch F := by
  have h : (polarStretch F).PosSemidef := (CFC.sqrt_nonneg (Fᵀ*F)).posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

theorem polarStretch_one : polarStretch 1=1 := by
  simp [polarStretch,CFC.sqrt_one]

theorem polarOrthogonal_one : polarOrthogonal 1=1 := by
  simp [polarOrthogonal,polarStretch_one]

/-- Each squared column entry of the change in the stretch is at
most the squared length of the corresponding Gram-matrix column.
This follows from positivity of S and the identity
(S+I)(S-I)=FᵀF-I, without continuity assumptions on a square-root API. -/
theorem polarStretch_entry_sq_le (F : Mat4) (i j : Fin 4) :
    ((polarStretch F-1) i j)^2≤∑ k : Fin 4, ((Fᵀ*F-1) k j)^2 := by
  let S := polarStretch F
  let v : Fin 4 → ℝ := fun k => (S-1) k j
  let z := S *ᵥ v
  have hS : S.PosSemidef := (CFC.sqrt_nonneg (Fᵀ*F)).posSemidef
  have hv : 0≤v ⬝ᵥ z := by
    simpa only [z,star_trivial] using hS.dotProduct_mulVec_nonneg v
  have hz : 0≤z ⬝ᵥ z := by
    unfold dotProduct
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (z k)
  have hcol : (S+1)*ᵥv=(fun k => (Fᵀ*F-1) k j) := by
    have he : (S+1)*(S-1)=Fᵀ*F-1 := by
      rw [add_mul,mul_sub,one_mul,mul_one,polarStretch_sq]
      abel
    funext k
    exact congrFun (congrFun he k) j
  have hvz : (S+1)*ᵥv=z+v := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec]
  have hz' : (z+v) ⬝ᵥ (z+v)≥v ⬝ᵥ v := by
    rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm z v]
    linarith only [hv,hz]
  have heq : (z+v) ⬝ᵥ (z+v)=∑ k : Fin 4, ((Fᵀ*F-1) k j)^2 := by
    rw [← hvz,hcol]
    simp only [dotProduct,pow_two]
  have he' : (v i)^2≤v ⬝ᵥ v := by
    unfold dotProduct
    rw [pow_two]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
  exact he'.trans (hz'.trans_eq heq)

theorem polarStretch_continuousAt_one : ContinuousAt polarStretch (1:Mat4) := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d (F : Mat4) := ∑ k : Fin 4, ((Fᵀ*F-1) k j)^2
  have hd : Continuous d := by unfold d; fun_prop
  have hlim := hd.continuousAt.tendsto (x:=(1:Mat4))
  have hd0 : d 1=0 := by simp [d]
  rw [hd0] at hlim
  have hnear := hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hnear] with F hF
  rw [polarStretch_one,Real.dist_eq]
  have hh := (polarStretch_entry_sq_le F i j).trans_lt hF
  change ((polarStretch F) i j-(1:Mat4) i j)^2 < ε^2 at hh
  have hl : |(polarStretch F) i j-(1:Mat4) i j|^2 < ε^2 := by simpa only [sq_abs] using hh
  exact lt_of_not_ge fun hn => (not_lt_of_ge (pow_le_pow_left₀ hε.le hn 2)) hl


theorem polarOrthogonal_continuousAt_one : ContinuousAt polarOrthogonal (1:Mat4) := by
  have hi : ContinuousAt (Inv.inv : Mat4→Mat4) (polarStretch 1) := by
    rw [polarStretch_one]
    refine continuousAt_matrix_inv _ ?_
    rw [Matrix.det_one]
    exact NormedRing.inverse_continuousAt (1:ℝˣ)
  exact continuousAt_id.mul (hi.comp polarStretch_continuousAt_one)

theorem polarStretch_isUnit (F : Mat4) (hF : IsUnit F) : IsUnit (polarStretch F) := by
  have hFt : IsUnit Fᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hG : (Fᵀ*F).PosDef :=
    (transpose_mul_self_posSemidef F).posDef_iff_isUnit.mpr (hFt.mul hF)
  exact hG.isStrictlyPositive.sqrt.isUnit

theorem polar_factor (F : Mat4) (hF : IsUnit F) :
    polarOrthogonal F*polarStretch F=F := by
  unfold polarOrthogonal
  rw [mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (polarStretch F)).mp (polarStretch_isUnit F hF)),mul_one]

theorem polarOrthogonal_orthogonal (F : Mat4) (hF : IsUnit F) :
    (polarOrthogonal F)ᵀ*polarOrthogonal F=1 := by
  let S := polarStretch F
  have hS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det (polarStretch F)).mp (polarStretch_isUnit F hF)
  have ht : Sᵀ=S := polarStretch_symmetric F
  have hg : S*S=Fᵀ*F := polarStretch_sq F
  change (F*S⁻¹)ᵀ*(F*S⁻¹)=1
  rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,ht]
  calc
    (S⁻¹*Fᵀ)*(F*S⁻¹) = S⁻¹*(Fᵀ*F)*S⁻¹ := by simp only [mul_assoc]
    _ = 1 := by
      rw [← hg,← mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hS,one_mul,
        Matrix.mul_nonsing_inv _ hS]

theorem polarStretch_det (F : Mat4) : (polarStretch F).det=|F.det| := by
  have hp : (polarStretch F).PosSemidef := (CFC.sqrt_nonneg (Fᵀ*F)).posSemidef
  have hh := congrArg Matrix.det (polarStretch_sq F)
  simp only [Matrix.det_mul,Matrix.det_transpose] at hh
  have h : (polarStretch F).det^2=F.det^2 := by simpa only [pow_two] using hh
  exact (abs_of_nonneg hp.det_nonneg).symm.trans
    ((sq_eq_sq_iff_abs_eq_abs _ _).mp h)

#print axioms polar_factor
#print axioms polarOrthogonal_orthogonal
#print axioms polarOrthogonal_continuousAt_one

end
end TSStack
