module

public import Witness.BinaryCorner

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

def reindexAut (e : Equiv.Perm (Fin n)) : MulAut (BinarySL n) where
  toFun g := ⟨g.val.submatrix e.symm e.symm,(det_submatrix_equiv_self _ _).trans g.prop⟩
  invFun g := ⟨g.val.submatrix e e,(det_submatrix_equiv_self _ _).trans g.prop⟩
  left_inv g := by apply Subtype.ext; ext i j; simp
  right_inv g := by apply Subtype.ext; ext i j; simp
  map_mul' g h := Subtype.ext (Matrix.submatrix_mul_equiv g.val h.val e.symm e.symm e.symm).symm

theorem gen_rank (hn : 3≤n) (f : MulAut (BinarySL n)) (i j : Fin n) (h : i≠j) :
    IsRoot (f (gen i j h)) := by
  let a := Equiv.swap (lo hn) i
  have ha : a (lo hn)=i := Equiv.swap_apply_left _ _
  have he : i≠a (hi hn) := by rw [←ha]; exact a.injective.ne (ends hn).ne
  let b := Equiv.swap (a (hi hn)) j
  let e := a.trans b
  have hei : e (lo hn)=i := by
    change b (a (lo hn))=i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne he h
  have hj : e (hi hn)=j := Equiv.swap_apply_left _ _
  have hc : reindexAut e (corner hn)=gen i j h := by
    apply Subtype.ext
    change (1+single (lo hn) (BinaryGeometry.hi hn) 1 : Mat n).submatrix e.symm e.symm =
      1+single i j 1
    simp only [Matrix.submatrix_add,Pi.add_apply,Matrix.submatrix_one_equiv,
      Matrix.submatrix_single_equiv,Equiv.symm_symm,hei,hj]
  rw [←hc]
  exact corner_rank hn (f*reindexAut e)

theorem gen_inv (i j : Fin n) (h : i≠j) : (gen i j h)⁻¹=gen i j h := by
  apply inv_eq_of_mul_eq_one_right
  rw [gen,←element_basis]
  exact Subtype.ext (T_sq _ _ (by simp [h]))

def graph (n : ℕ) : MulAut (BinarySL n) where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by
    change g⁻¹.transpose.transpose⁻¹=g
    rw [show g⁻¹.transpose.transpose=g⁻¹ from Subtype.ext (Matrix.transpose_transpose _),inv_inv]
  right_inv g := by
    change (g.transpose⁻¹)⁻¹.transpose=g
    rw [inv_inv]
    exact Subtype.ext (Matrix.transpose_transpose _)
  map_mul' g h := by
    change (g*h)⁻¹.transpose=g⁻¹.transpose*h⁻¹.transpose
    rw [_root_.mul_inv_rev]
    exact Subtype.ext (Matrix.transpose_mul _ _)

theorem graph_gen (i j : Fin n) (h : i≠j) : graph n (gen i j h)=gen j i h.symm := by
  change (gen i j h)⁻¹.transpose=_
  rw [gen_inv]
  apply Subtype.ext
  change (1+single i j 1 : Mat n)ᵀ=1+single j i 1
  rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_single]

theorem adjacent (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    gen i j hij * gen j k hjk=gen i k hik*(gen j k hjk*gen i j hij) := by
  let X : Mat n := single i j 1
  let Y : Mat n := single j k 1
  let Z : Mat n := single i k 1
  have hXY : X*Y=Z := by simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h:=hik.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h:=hjk.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h:=hik.symm)]
  apply Subtype.ext
  change (1+X)*(1+Y)=(1+Z)*((1+Y)*(1+X))
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
  abel

theorem adjacent_not_commute (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ¬Commute (gen i j hij) (gen j k hjk) := by
  intro h
  have he := (adjacent i j k hij hik hjk).symm.trans h.eq
  exact gen_ne_one i k hik (mul_right_cancel (he.trans (one_mul _).symm))

theorem row_conj (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    gen i j hij * gen i k hik=MulAut.conj (gen j k hjk) (gen i j hij) := by
  have he := congrArg (fun x => x*(gen j k hjk)⁻¹) (adjacent i j k hij hik hjk)
  try dsimp only at he
  rw [mul_inv_cancel_right,mul_assoc (gen i k hik)] at he
  have hcomm : Commute (gen i j hij) (gen i k hik) := by
    unfold gen
    rw [←element_basis,←element_basis]
    apply rootGroup_commute (Pi.single i 1)
    · exact ⟨Pi.single j 1,by simp [hij],rfl⟩
    · exact ⟨Pi.single k 1,by simp [hik],rfl⟩
  rw [hcomm.eq]
  conv_lhs => rw [he,←mul_assoc]
  rw [show gen i k hik*gen i k hik=1 by simpa only [gen_inv] using inv_mul_cancel (gen i k hik),one_mul]
  rfl

#print axioms gen_rank
#print axioms graph_gen
#print axioms adjacent_not_commute
#print axioms row_conj

end HS.AlmostSimple.BinaryGeometry
