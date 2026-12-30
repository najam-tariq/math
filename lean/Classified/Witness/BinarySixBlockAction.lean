module

public import Witness.BinaryRankOneGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinarySixBlock

abbrev K := ZMod 2
abbrev Small := Matrix (Fin 3) (Fin 3) K
abbrev Blocks := Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) K
abbrev Big := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K

private noncomputable def idx : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def R : Big ≃ₐ[K] BinaryRankOne.Mat 6 :=
  Matrix.reindexAlgEquiv K K idx

noncomputable def mapToSix : Blocks →* BinarySL 6 where
  toFun g := ⟨R g.val,by rw [show R g.val = Matrix.reindex idx idx g.val from rfl,
    Matrix.det_reindex_self,g.prop]⟩
  map_one' := Subtype.ext (map_one R)
  map_mul' _ _ := Subtype.ext (map_mul R _ _)

theorem mapToSix_injective : Function.Injective mapToSix := by
  intro g h hEq
  exact Subtype.ext (R.injective (congrArg (fun a : BinarySL 6 => a.val) hEq))

private def shear (X : Small) : Blocks :=
  ⟨Matrix.fromBlocks (1:Small) X (0:Small) (1:Small),by
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]⟩

private theorem shear_injective : Function.Injective shear := by
  intro X Y e
  ext i j
  exact congrArg (fun a : Blocks => a.val (Sum.inl i) (Sum.inr j)) e

private def shearHom : Multiplicative Small →* Blocks where
  toFun t := shear t.toAdd
  map_one' := Subtype.ext Matrix.fromBlocks_one
  map_mul' X Y := by
    apply Subtype.ext
    symm
    change Matrix.fromBlocks (1:Small) X.toAdd (0:Small) (1:Small) * Matrix.fromBlocks (1:Small) Y.toAdd (0:Small) (1:Small) =
      Matrix.fromBlocks (1:Small) (X.toAdd+Y.toAdd) (0:Small) (1:Small)
    simp [Matrix.fromBlocks_multiply,add_comm]

/-- The additive nine-dimensional block subgroup of the actual binary group. -/
noncomputable def unipotent : Multiplicative Small →* BinarySL 6 :=
  mapToSix.comp shearHom

theorem unipotent_injective : Function.Injective unipotent := by
  intro a b h
  exact shear_injective (mapToSix_injective h)

private def diag (P Q : BinarySL 3) : Blocks :=
  ⟨Matrix.fromBlocks P.val 0 0 Q.val,by rw [det_fromBlocks_zero₂₁,P.prop,Q.prop,mul_one]⟩

noncomputable def blockDiagonal (P Q : BinarySL 3) : BinarySL 6 :=
  mapToSix (diag P Q)

private theorem diag_mul_shear (P Q : BinarySL 3) (X : Small) :
    diag P Q * shear X = shear (P.val*X*(Q⁻¹).val) * diag P Q := by
  apply Subtype.ext
  change Matrix.fromBlocks P.val 0 0 Q.val * Matrix.fromBlocks (1:Small) X 0 1 =
    Matrix.fromBlocks (1:Small) (P.val*X*(Q⁻¹).val) 0 1 * Matrix.fromBlocks P.val 0 0 Q.val
  have h : (P.val*X*(Q⁻¹).val)*Q.val=P.val*X := by
    rw [Matrix.mul_assoc,BinaryRankOne.raw_inv_mul,Matrix.mul_one]
  simp only [Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero, Matrix.zero_mul,add_zero,zero_add,h]

/-- The left and right smaller linear groups normalize the additive block,
and act by literal left and inverse-right matrix multiplication. -/
theorem block_conj_unipotent (P Q : BinarySL 3) (X : Small) :
    MulAut.conj (blockDiagonal P Q) (unipotent (Multiplicative.ofAdd X)) =
      unipotent (Multiplicative.ofAdd (P.val*X*(Q⁻¹).val)) := by
  change MulAut.conj (mapToSix (diag P Q)) (mapToSix (shear X)) = _
  rw [MulAut.conj_apply,← map_mul,diag_mul_shear,map_mul,mul_inv_cancel_right]
  rfl

#print axioms unipotent_injective
#print axioms block_conj_unipotent
end HS.AlmostSimple.BinarySixBlock
