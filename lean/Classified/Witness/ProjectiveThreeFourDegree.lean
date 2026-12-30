module

public import Witness.ProjectiveThreeFourCyclicRows
public import Witness.ProjectiveThreeFourBurnside
public import Mathlib.LinearAlgebra.Matrix.Reindex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.PSL34

abbrev RowBlock := Matrix Unit (Fin 2) K
abbrev Square := Matrix (Fin 2) (Fin 2) K
abbrev Blocks := Matrix.SpecialLinearGroup (Unit ⊕ Fin 2) K

private noncomputable def idx : Unit ⊕ Fin 2 ≃ Fin 3 :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def changeIndex :
    Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) K ≃ₐ[K] M :=
  Matrix.reindexAlgEquiv K K idx

noncomputable def mapToThree : Blocks →* SL3 where
  toFun g := ⟨changeIndex g.val,by
    rw [show changeIndex g.val=Matrix.reindex idx idx g.val from rfl,Matrix.det_reindex_self,g.prop]⟩
  map_one' := Subtype.ext (map_one changeIndex)
  map_mul' _ _ := Subtype.ext (map_mul changeIndex _ _)

private def shear (X : RowBlock) : Blocks :=
  ⟨Matrix.fromBlocks (1 : Matrix Unit Unit K) X 0 (1:Square),by
    rw [det_fromBlocks_zero₂₁,det_one,det_one,mul_one]⟩

private def shearHom : Multiplicative RowBlock →* Blocks where
  toFun X := shear X.toAdd
  map_one' := Subtype.ext Matrix.fromBlocks_one
  map_mul' X Y := by
    apply Subtype.ext
    symm
    change Matrix.fromBlocks (1:Matrix Unit Unit K) X.toAdd (0:Matrix (Fin 2) Unit K) (1:Square) *
      Matrix.fromBlocks 1 Y.toAdd 0 1 = Matrix.fromBlocks 1 (X.toAdd+Y.toAdd) 0 1
    simp [Matrix.fromBlocks_multiply,add_comm]

noncomputable def rowSubgroup : Multiplicative RowBlock →* Projective3 :=
  proj.comp (mapToThree.comp shearHom)

private theorem reindex_shear (X : RowBlock) (i j : Unit ⊕ Fin 2) :
    (mapToThree (shear X)).val (idx i) (idx j) = (shear X).val i j := by
  change (Matrix.reindex idx idx (shear X).val) (idx i) (idx j)=(shear X).val i j
  simp [Matrix.reindex,Matrix.submatrix]

theorem rowSubgroup_injective : Function.Injective rowSubgroup := by
  intro X Y h
  have he : proj (mapToThree (shear X.toAdd))=proj (mapToThree (shear Y.toAdd)) := h
  obtain ⟨c,hc⟩ := raw_scalar_of_proj_eq he
  have h00 := congrArg (fun A : M => A (idx (.inl ())) (idx (.inl ()))) hc
  change (mapToThree (shear X.toAdd)).val (idx (.inl ())) (idx (.inl ())) =
    c*(mapToThree (shear Y.toAdd)).val (idx (.inl ())) (idx (.inl ())) at h00
  rw [reindex_shear,reindex_shear] at h00
  have hc1 : c=1 := by simpa [shear] using h00.symm
  rw [hc1,one_smul] at hc
  change X.toAdd=Y.toAdd
  apply Matrix.ext
  intro i j
  have hh := congrArg (fun A : M => A (idx (.inl i)) (idx (.inr j))) hc
  change (mapToThree (shear X.toAdd)).val (idx (.inl i)) (idx (.inr j)) =
    (mapToThree (shear Y.toAdd)).val (idx (.inl i)) (idx (.inr j)) at hh
  rwa [reindex_shear,reindex_shear] at hh

private def diag (Q : SL(2,K)) : Blocks :=
  ⟨Matrix.fromBlocks (1:Matrix Unit Unit K) 0 0 Q.val,by
    rw [det_fromBlocks_zero₂₁,det_one,Q.prop,one_mul]⟩

private theorem diag_shear (Q : SL(2,K)) (X Y : RowBlock) (h : Y*Q.val=X) :
    diag Q*shear X=shear Y*diag Q := by
  apply Subtype.ext
  change Matrix.fromBlocks (1:Matrix Unit Unit K) (0:RowBlock) (0:Matrix (Fin 2) Unit K) Q.val *
    Matrix.fromBlocks 1 X 0 1 = Matrix.fromBlocks 1 Y 0 1 * Matrix.fromBlocks 1 0 0 Q.val
  simp [Matrix.fromBlocks_multiply,h]

private def pairMatrix (X : RowBlock) : Square :=
  if X () 0≠0 then !![X () 0,X () 1;0,(X () 0)⁻¹]
  else !![X () 0,X () 1;-(X () 1)⁻¹,0]

private theorem not_both_zero {X : RowBlock} (h : X≠0) (h0 : X () 0=0) : X () 1≠0 := by
  intro h1
  apply h
  apply Matrix.ext
  rintro ⟨⟩ j
  fin_cases j
  · exact h0
  · exact h1

private theorem pairMatrix_det {X : RowBlock} (h : X≠0) : (pairMatrix X).det=1 := by
  by_cases h0 : X () 0=0
  · have h1 := not_both_zero h h0
    simp [pairMatrix,h0,Matrix.det_fin_two,mul_inv_cancel₀ h1]
  · simp [pairMatrix,h0,Matrix.det_fin_two]

private def firstRow : RowBlock := fun _ j => (![1,0] : Fin 2→K) j

private theorem pairMatrix_first_row (X : RowBlock) : firstRow*pairMatrix X=X := by
  apply Matrix.ext
  rintro ⟨⟩ j
  have h0 : ∀ j, pairMatrix X 0 j=X () j := by
    intro j
    fin_cases j <;> by_cases hx : X () 0=0 <;> simp [pairMatrix,hx]
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp [firstRow,h0]

theorem row_elements_conjugate (X Y : Multiplicative RowBlock) (hX : X≠1) (hY : Y≠1) :
    ∃ g : Projective3, g*rowSubgroup X*g⁻¹=rowSubgroup Y := by
  have hx : X.toAdd≠0 := hX
  have hy : Y.toAdd≠0 := hY
  let PX : SL(2,K) := ⟨pairMatrix X.toAdd,pairMatrix_det hx⟩
  let PY : SL(2,K) := ⟨pairMatrix Y.toAdd,pairMatrix_det hy⟩
  let Q := PY⁻¹*PX
  have hQ : Y.toAdd*Q.val=X.toAdd := by
    have he : PY.val*(PY⁻¹).val=(1:Square) := by
      change (PY*PY⁻¹).val=(1:SL(2,K)).val
      rw [mul_inv_cancel]
    change Y.toAdd*((PY⁻¹).val*PX.val)=_
    rw [←pairMatrix_first_row Y.toAdd,show pairMatrix Y.toAdd=PY.val from rfl,
      ←Matrix.mul_assoc,Matrix.mul_assoc firstRow PY.val,he,Matrix.mul_one,pairMatrix_first_row]
  let g := proj (mapToThree (diag Q))
  refine ⟨g,?_⟩
  change proj (mapToThree (diag Q))*proj (mapToThree (shear X.toAdd))*
    (proj (mapToThree (diag Q)))⁻¹=proj (mapToThree (shear Y.toAdd))
  rw [←map_inv,←map_mul,←map_mul,←map_inv,←map_mul,←map_mul,
    diag_shear Q _ _ hQ,mul_assoc,mul_inv_cancel,mul_one]

theorem row_group_card : Nat.card (Multiplicative RowBlock)=16 := by
  change Nat.card (Unit→Fin 2→K)=16
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_unit,card_K]
  decide

theorem degree_ge_sixteen [Finite α] [MulAction Projective3 α] [FaithfulSMul Projective3 α] :
    16≤Nat.card α :=
  HS.AlmostSimple.degree_ge_sixteen_of_conjugate_subgroup
    rowSubgroup rowSubgroup_injective row_group_card row_elements_conjugate

#print axioms rowSubgroup_injective
#print axioms row_elements_conjugate
#print axioms degree_ge_sixteen
end HS.AlmostSimple.PSL34
