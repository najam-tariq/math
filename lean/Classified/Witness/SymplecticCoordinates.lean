module

public import Witness.SymplecticRepetition
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section


open Matrix
abbrev Coords (d : ℕ) := (Fin d ⊕ Fin d) → F
abbrev Sym (d : ℕ) := symplecticGroup (Fin d) F

def standard (d : ℕ) : Form (Coords d) where
  pair := (J (Fin d) F).toBilin'
  alt x := by
    rw [Matrix.toBilin'_apply',Matrix.J,fromBlocks_mulVec,Matrix.zero_mulVec,
      Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,add_zero]
    conv_lhs => lhs; rw [←Sum.elim_comp_inl_inr x]
    rw [sumElim_dotProduct_sumElim,dotProduct_neg,dotProduct_comm,neg_add_cancel]
  nondeg x hx := by
    funext i
    have h := hx (J (Fin d) F *ᵥ Pi.single i 1)
    rw [Matrix.toBilin'_apply',Matrix.mulVec_mulVec,J_squared,Matrix.neg_mulVec,
      Matrix.one_mulVec,dotProduct_neg,dotProduct_single_one] at h
    exact neg_eq_zero.mp h

theorem coords_card (d : ℕ) : Nat.card (Coords d)=2^(2*d) := by
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_sum,Nat.card_fin,two_mul]

variable {d : ℕ}

theorem preserve (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) F) (x y : Coords d) :
    (standard d).pair (M *ᵥ x) (M *ᵥ y)=(Mᵀ * J (Fin d) F * M).toBilin' x y := by
  change (J _ F).toBilin' _ _=_
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply',←Matrix.mulVec_mulVec,
    ←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x,Matrix.vecMul_transpose]

def coordinateHom (d : ℕ) : sp (standard d) →* Sym d where
  toFun g := ⟨LinearMap.toMatrix' g.val.toLinearMap, by
    rw [SymplecticGroup.mem_iff']
    apply Matrix.toBilin'.injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [←preserve,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact g.property x y⟩
  map_one' := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_id
  map_mul' g h := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_comp g.val.toLinearMap h.val.toLinearMap

theorem coordinate_bijective : Function.Bijective (coordinateHom d) := by
  constructor
  · intro g h he
    have ht := congrArg Subtype.val he
    apply sp_ext
    exact fun x => DFunLike.congr_fun (LinearMap.toMatrix'.injective ht) x
  · intro M
    let g : Coords d ≃ₗ[F] Coords d := {
      Matrix.toLin' M.val with
      invFun := Matrix.toLin' (M⁻¹).val
      left_inv x := by
        change (M⁻¹).val *ᵥ (M.val *ᵥ x)=x
        rw [Matrix.mulVec_mulVec,
          show (M⁻¹).val*M.val=1 from congrArg Subtype.val (inv_mul_cancel M),Matrix.one_mulVec]
      right_inv x := by
        change M.val *ᵥ ((M⁻¹).val *ᵥ x)=x
        rw [Matrix.mulVec_mulVec,
          show M.val*(M⁻¹).val=1 from congrArg Subtype.val (mul_inv_cancel M),Matrix.one_mulVec] }
    have hp : g∈sp (standard d) := by
      intro x y
      change (standard d).pair (M.val *ᵥ x) (M.val *ᵥ y)=_
      rw [preserve,SymplecticGroup.mem_iff'.mp M.property]
      rfl
    exact ⟨⟨g,hp⟩,Subtype.ext (LinearMap.toMatrix'_toLin' M.val)⟩

def coordinates (d : ℕ) : sp (standard d) ≃* Sym d :=
  MulEquiv.ofBijective _ coordinate_bijective

#print axioms coordinates

end
end HS.AlmostSimple.BinarySp
