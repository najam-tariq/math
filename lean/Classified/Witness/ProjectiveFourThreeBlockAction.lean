module

public import Witness.BinaryRankOneGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.ProjectiveFourThreeBlock

abbrev K := ZMod 3
abbrev Small := Matrix (Fin 2) (Fin 2) K
abbrev Blocks := Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) K
abbrev Big := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K

private noncomputable def idx : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def R : Big ≃ₐ[K] Matrix (Fin 4) (Fin 4) K :=
  Matrix.reindexAlgEquiv K K idx

noncomputable def mapToFour : Blocks →* SL(4,K) where
  toFun g := ⟨R g.val,by rw [show R g.val = Matrix.reindex idx idx g.val from rfl,
    Matrix.det_reindex_self,g.prop]⟩
  map_one' := Subtype.ext (map_one R)
  map_mul' _ _ := Subtype.ext (map_mul R _ _)

theorem mapToFour_injective : Function.Injective mapToFour := by
  intro g h hEq
  exact Subtype.ext (R.injective (congrArg (fun a : SL(4,K) => a.val) hEq))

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

/-- The additive four-dimensional block subgroup of the determinant-one group. -/
noncomputable def unipotent : Multiplicative Small →* SL(4,K) :=
  mapToFour.comp shearHom

theorem unipotent_injective : Function.Injective unipotent := by
  intro a b h
  exact shear_injective (mapToFour_injective h)

private def diag (P Q : SL(2,K)) : Blocks :=
  ⟨Matrix.fromBlocks P.val 0 0 Q.val,by rw [det_fromBlocks_zero₂₁,P.prop,Q.prop,mul_one]⟩

noncomputable def blockDiagonal (P Q : SL(2,K)) : SL(4,K) :=
  mapToFour (diag P Q)

private theorem diag_mul_shear (P Q : SL(2,K)) (X : Small) :
    diag P Q * shear X = shear (P.val*X*(Q⁻¹).val) * diag P Q := by
  apply Subtype.ext
  change Matrix.fromBlocks P.val 0 0 Q.val * Matrix.fromBlocks (1:Small) X 0 1 =
    Matrix.fromBlocks (1:Small) (P.val*X*(Q⁻¹).val) 0 1 * Matrix.fromBlocks P.val 0 0 Q.val
  have h : (P.val*X*(Q⁻¹).val)*Q.val=P.val*X := by
    have hQ : (Q⁻¹).val*Q.val = (1:Small) := by
      change (Q⁻¹*Q).val=(1:SL(2,K)).val
      rw [inv_mul_cancel]
    rw [Matrix.mul_assoc,hQ,Matrix.mul_one]
  simp only [Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero, Matrix.zero_mul,add_zero,zero_add,h]

/-- The left and right smaller linear groups normalize the additive block,
and act by literal left and inverse-right matrix multiplication. -/
theorem block_conj_unipotent (P Q : SL(2,K)) (X : Small) :
    MulAut.conj (blockDiagonal P Q) (unipotent (Multiplicative.ofAdd X)) =
      unipotent (Multiplicative.ofAdd (P.val*X*(Q⁻¹).val)) := by
  change MulAut.conj (mapToFour (diag P Q)) (mapToFour (shear X)) = _
  rw [MulAut.conj_apply,← map_mul,diag_mul_shear,map_mul,mul_inv_cancel_right]
  rfl

private def project : SL(4,K) →* PSL(4,K) :=
  QuotientGroup.mk' (Subgroup.center (SL(4,K)))

noncomputable def projectiveUnipotent : Multiplicative Small →* PSL(4,K) :=
  project.comp unipotent

noncomputable def projectiveDiagonal (P Q : SL(2,K)) : PSL(4,K) :=
  project (blockDiagonal P Q)

theorem projectiveUnipotent_injective : Function.Injective projectiveUnipotent := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have h : unipotent x ∈ Subgroup.center (SL(4,K)) := (QuotientGroup.eq_one_iff _).mp hx
  obtain ⟨c,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hface := congrArg (fun A : Matrix (Fin 4) (Fin 4) K =>
    A (idx (Sum.inl 0)) (idx (Sum.inl 0))) he
  have hface' : c=1 := by
    have hraw : (unipotent x).val (idx (Sum.inl 0)) (idx (Sum.inl 0))=1 := by
      change (Matrix.reindex idx idx (shear x.toAdd).val) (idx (Sum.inl 0)) (idx (Sum.inl 0))=1
      simp [Matrix.reindex,Matrix.submatrix,shear,Matrix.fromBlocks]
    change (Matrix.scalar (Fin 4) c) (idx (Sum.inl 0)) (idx (Sum.inl 0)) =
      (unipotent x).val (idx (Sum.inl 0)) (idx (Sum.inl 0)) at hface
    rw [hraw] at hface
    simpa [Matrix.scalar_apply,Matrix.diagonal_apply_eq] using hface
  have h1 : unipotent x=1 := by
    apply Subtype.ext
    rw [← he,hface']
    exact map_one (Matrix.scalar (Fin 4))
  exact Subgroup.mem_bot.mpr (unipotent_injective (h1.trans (map_one unipotent).symm))

theorem projective_conj_unipotent (P Q : SL(2,K)) (X : Small) :
    MulAut.conj (projectiveDiagonal P Q) (projectiveUnipotent (Multiplicative.ofAdd X)) =
      projectiveUnipotent (Multiplicative.ofAdd (P.val*X*(Q⁻¹).val)) := by
  have h := congrArg project (block_conj_unipotent P Q X)
  simpa only [MulAut.conj_apply,map_mul,map_inv,projectiveDiagonal,projectiveUnipotent,
    MonoidHom.comp_apply] using h

#print axioms projectiveUnipotent_injective
#print axioms projective_conj_unipotent
end HS.AlmostSimple.ProjectiveFourThreeBlock
