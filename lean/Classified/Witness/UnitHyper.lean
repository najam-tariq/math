module

public import Witness.UnitLarge
public import Witness.ProjectiveFieldIndex
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
open scoped MatrixGroups
variable {d n : ℕ}
abbrev Rect (K : Type) (n d : ℕ) := Matrix (Fin n) (Fin d) K

structure Plane (K : Type) [Field K] [StarRing K] (n d : ℕ) where
  P : Rect K n d
  Q : Rect K n d
  left : Pᴴ*P=0
  right : Qᴴ*Q=0
  cross : Qᴴ*P=1

variable (H : Plane K n d)

def liftMat (A : Rect K d d) : Rect K n n := 1 + H.P*(A-1)*H.Qᴴ

theorem lift_det (A : Rect K d d) : (liftMat H A).det=A.det := by
  rw [liftMat,det_one_add_mul_comm,←Matrix.mul_assoc,H.cross,Matrix.one_mul,add_sub_cancel]

theorem lift_mul (A B : Rect K d d) : liftMat H (A*B)=liftMat H A*liftMat H B := by
  rw [liftMat,liftMat,liftMat,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  have he : H.P*(A-1)*H.Qᴴ*(H.P*(B-1)*H.Qᴴ)=H.P*((A-1)*(B-1))*H.Qᴴ := by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc H.Qᴴ H.P,H.cross,Matrix.one_mul]
  rw [he]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  abel

theorem lift_cross (A B : Rect K d d) :
    Commute (liftMat H A) ((liftMat H B)ᴴ) := by
  let X := H.P*(A-1)*H.Qᴴ
  let Y := H.Q*(B-1)ᴴ*H.Pᴴ
  have hx : X*Y=0 := by
    simp only [X,Y,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc H.Qᴴ H.Q,H.right,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]
  have hy : Y*X=0 := by
    simp only [X,Y,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc H.Pᴴ H.P,H.left,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]
  have he : (liftMat H B)ᴴ=1+Y := by
    simp only [liftMat,Y,conjTranspose_add,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he,commute_iff_eq]
  change (1+X)*(1+Y)=(1+Y)*(1+X)
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hx,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hy]
  abel

theorem lift_one : liftMat H 1=1 := by simp [liftMat]

theorem lift_inv (g : SL(d,K)) : liftMat H g.val*liftMat H (g⁻¹).val=1 := by
  rw [←lift_mul,←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]
  exact lift_one H

def hyper (H : Plane K n d) : SL(d,K) →* SU K n where
  toFun g := ⟨liftMat H g.val*(liftMat H (g⁻¹).val)ᴴ,mem_specialUnitaryGroup_iff.mpr ⟨by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,←Matrix.mul_assoc _ (liftMat H (g⁻¹).val),
      ←(lift_cross H (g⁻¹).val (g⁻¹).val).eq,Matrix.mul_assoc,←conjTranspose_mul,
      lift_inv,conjTranspose_one,Matrix.mul_one,lift_inv],by
    rw [det_mul,det_conjTranspose,lift_det,lift_det,g.property,(g⁻¹).property,star_one,mul_one]⟩⟩
  map_one' := by
    apply Subtype.ext
    change liftMat H (1:SL(d,K)).val*(liftMat H ((1:SL(d,K))⁻¹).val)ᴴ=1
    rw [inv_one,Matrix.SpecialLinearGroup.coe_one,lift_one,conjTranspose_one,Matrix.one_mul]
  map_mul' g k := by
    apply Subtype.ext
    change liftMat H (g*k).val*(liftMat H ((g*k)⁻¹).val)ᴴ=
      liftMat H g.val*(liftMat H (g⁻¹).val)ᴴ*(liftMat H k.val*(liftMat H (k⁻¹).val)ᴴ)
    rw [_root_.mul_inv_rev,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
      lift_mul,lift_mul,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (liftMat H k.val),
      (lift_cross H k.val (g⁻¹).val).eq,Matrix.mul_assoc,Matrix.mul_assoc]

theorem on_left (g : SL(d,K)) : (hyper H g).val*H.P=H.P*g.val := by
  have he : (liftMat H (g⁻¹).val)ᴴ*H.P=H.P := by
    simp only [liftMat,conjTranspose_add,conjTranspose_one,conjTranspose_mul,Matrix.add_mul,
      Matrix.one_mul,Matrix.mul_assoc,H.left,Matrix.mul_zero,add_zero]
  change liftMat H g.val*(liftMat H (g⁻¹).val)ᴴ*H.P=_
  rw [Matrix.mul_assoc,he,liftMat,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ H.Qᴴ,
    H.cross,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

theorem scalar_left (g : SL(d,K)) (a : K) (h : (hyper H g).val=diagonal (fun _ => a)) :
    g.val=Matrix.scalar _ a := by
  have he := on_left H g
  rw [h,←Matrix.smul_eq_diagonal_mul] at he
  have hh := congrArg (fun M => H.Qᴴ*M) he
  try dsimp only at hh
  rw [Matrix.mul_smul,←Matrix.mul_assoc,H.cross,Matrix.one_mul] at hh
  rw [←hh,Matrix.scalar_apply,Matrix.smul_eq_diagonal_mul,Matrix.mul_one]

#print axioms hyper
#print axioms scalar_left

end
end HS.AlmostSimple.Hermitian
