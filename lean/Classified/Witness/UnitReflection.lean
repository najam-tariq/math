module

public import Witness.UnitSphere

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}
abbrev U (K : Type) [Field K] [StarRing K] (n : ℕ) := Matrix.unitaryGroup (Fin n) K

theorem reflect_mem (v : Vec K n) (a : K) (ha : a≠0) (h : lengthSq v=a+star a) :
    (1-a⁻¹ • vecMulVec v (star v)) ∈ U K n := by
  rw [Matrix.mem_unitaryGroup_iff',star_sub,star_one,star_smul,star_eq_conjTranspose,
    conjTranspose_vecMulVec,star_star,star_inv₀,sub_mul,one_mul,mul_sub,mul_one,
    smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    smul_smul,smul_smul]
  have he : (star a)⁻¹*(a⁻¹*(star v ⬝ᵥ v))=a⁻¹+(star a)⁻¹ := by
    rw [show star v ⬝ᵥ v=_ from h]
    have hs : star a≠0 := by simpa using ha
    field_simp
    exact add_comm _ _
  rw [mul_assoc,he,add_smul]
  abel

theorem reflect_equal {b : K} (hb : star b=b) {x y : Vec K n} (hx : lengthSq x=b) (hy : lengthSq y=b)
    (h : star y ⬝ᵥ x≠b) : ∃ g : U K n, g.val *ᵥ x=y := by
  let v := x-y
  let a := star v ⬝ᵥ x
  have h1 : a=b-star y ⬝ᵥ x := by
    unfold a v
    rw [star_sub,sub_dotProduct,show star x ⬝ᵥ x=b from hx]
  have ha : a≠0 := h1.symm ▸ sub_ne_zero.mpr h.symm
  have hv : lengthSq v=a+star a := by
    unfold lengthSq v
    rw [star_sub,dotProduct_sub,sub_dotProduct,sub_dotProduct,h1,star_sub,hb,
      ←star_dotProduct x y,show star x ⬝ᵥ x=b from hx,show star y ⬝ᵥ y=b from hy]
    ring
  refine ⟨⟨_,reflect_mem v a ha hv⟩,?_⟩
  change (1-a⁻¹ • vecMulVec v (star v)) *ᵥ x=y
  rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  have ht : MulOpposite.op a • v=a • v := by ext i; exact mul_comm _ _
  rw [ht,inv_smul_smul₀ ha,show v=x-y from rfl,sub_sub_cancel]

theorem reflect_to {x y : Vec K n} (hx : lengthSq x=1) (hy : lengthSq y=1)
    (h : star y ⬝ᵥ x≠1) : ∃ g : U K n, g.val *ᵥ x=y :=
  reflect_equal (star_one K) hx hy h

#print axioms reflect_equal
#print axioms reflect_to

end
end HS.AlmostSimple.Hermitian
