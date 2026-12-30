module

public import Witness.FieldOrientation

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

abbrev Change (K : Type) [Field K] (n : ℕ) := GL (Fin n) K

def convert (g : Change K n) (x : SL(n,K)) : SL(n,K) :=
  ⟨g.val*x.val*(g⁻¹).val,by
    rw [Matrix.det_mul,Matrix.det_mul,x.prop,mul_one,←Matrix.det_mul,show g.val*(g⁻¹).val=1 from g.val_inv,Matrix.det_one]⟩

theorem convert_gl (g : Change K n) (x : SL(n,K)) :
    SpecialLinearGroup.toGL (convert g x) = MulAut.conj g (SpecialLinearGroup.toGL x) :=
  Units.ext rfl

def changeSL (g : Change K n) : MulAut (SL(n,K)) where
  toFun := convert g
  invFun := convert g⁻¹
  left_inv x := by
    apply SpecialLinearGroup.toGL_injective
    rw [convert_gl,convert_gl,←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv x := by
    apply SpecialLinearGroup.toGL_injective
    rw [convert_gl,convert_gl,←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one]
    rfl
  map_mul' x y := by
    apply SpecialLinearGroup.toGL_injective
    rw [convert_gl,map_mul,map_mul,map_mul,convert_gl,convert_gl]

def basisAut (K : Type) [Field K] (n : ℕ) : Change K n →* MulAut (PSL(n,K)) where
  toFun g := descend (changeSL g)
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
    change project n (convert 1 x)=project n x
    apply congrArg (project n)
    apply SpecialLinearGroup.toGL_injective
    rw [convert_gl,map_one]; rfl
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
    change project n (convert (g*h) x)=project n (convert g (convert h x))
    apply congrArg (project n)
    apply SpecialLinearGroup.toGL_injective
    rw [convert_gl,convert_gl,convert_gl,map_mul,MulAut.mul_apply]

theorem basis_apply (g : Change K n) (x : SL(n,K)) :
    basisAut K n g (project n x)=project n (convert g x) := rfl

theorem basis_inner (g : SL(n,K)) :
    basisAut K n (SpecialLinearGroup.toGL g)=MulAut.conj (project n g) := by
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  change project n (convert _ x)=project n g * project n x * (project n g)⁻¹
  rw [←map_inv,←map_mul,←map_mul]
  apply congrArg (project n)
  apply SpecialLinearGroup.toGL_injective
  rw [convert_gl,MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem basis_scalar (u : Kˣ) : basisAut K n (GeneralLinearGroup.scalar (Fin n) u)=1 := by
  let g := GeneralLinearGroup.scalar (Fin n) u
  have hc : g∈Subgroup.center (Change K n) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u,rfl⟩
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  change project n (convert g x)=project n x
  apply congrArg (project n)
  apply SpecialLinearGroup.toGL_injective
  rw [convert_gl,MulAut.conj_apply,←Subgroup.mem_center_iff.mp hc _,mul_inv_cancel_right]

theorem basis_entry (g : Change K n) (i j : Fin n) (h : i≠j) (c : K) :
    (convert g (elementary i j h c)).val =
      1+vecMulVec (g.val.col i) (c • (g⁻¹).val.row j) := by
  change g.val * (elementary i j h c).val * (g⁻¹).val=_
  rw [elementary_raw,Matrix.transvection,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,show g.val*(g⁻¹).val=1 from g.val_inv]
  congr 1
  ext r s
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (hbj:=hk),zero_mul]),Matrix.mul_single_apply_same]
  simp [Matrix.vecMulVec_apply,Matrix.col,Matrix.row,mul_assoc]

#print axioms basis_inner
#print axioms basis_scalar
#print axioms basis_entry

end HS.AlmostSimple.FieldGeometry
