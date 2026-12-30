module

public import Witness.UnitTrace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ} {v : Vec K n}

omit [StarRing K] in
theorem det_outer (v w : Vec K n) :
    (1+vecMulVec v w).det=1+w ⬝ᵥ v := by
  have he : vecMulVec v w=replicateCol Unit v*replicateRow Unit w := by
    ext i j
    rw [Matrix.mul_apply]
    simp [vecMulVec_apply]
  rw [he,det_one_add_replicateCol_mul_replicateRow]

def transvection (hv : lengthSq v=0) (a : traceZero K) : SU K n := by
  refine ⟨1+a.val • vecMulVec v (star v),mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩⟩
  · rw [mem_unitaryGroup_iff',star_add,star_one,star_smul,star_eq_conjTranspose,
      conjTranspose_vecMulVec,star_star,add_mul,one_mul,mul_add,mul_one,
      smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,show star v ⬝ᵥ v=0 from hv,
      zero_smul,vecMulVec_zero,smul_zero,smul_zero,add_zero,show star a.val= -a.val from a.property,
      neg_smul,add_neg_cancel_right]
  · rw [←smul_vecMulVec,det_outer,dotProduct_smul,show star v ⬝ᵥ v=0 from hv,smul_zero,add_zero]

theorem tr_add (hv : lengthSq v=0) (a b : traceZero K) :
    transvection hv (a+b)=transvection hv a*transvection hv b := by
  apply Subtype.ext
  change 1+(a.val+b.val) • vecMulVec v (star v)=
    (1+a.val • vecMulVec v (star v))*(1+b.val • vecMulVec v (star v))
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,
    show star v ⬝ᵥ v=0 from hv,zero_smul,vecMulVec_zero,smul_zero,smul_zero,add_zero,add_smul]
  abel

def root (hv : lengthSq v=0) : Multiplicative (traceZero K) →* PSU K n where
  toFun a := QuotientGroup.mk' _ (transvection hv a.toAdd)
  map_one' := by
    have ht : transvection hv 0=1 := by
      apply Subtype.ext
      change 1+(0:K) • vecMulVec v (star v)=1
      rw [zero_smul,add_zero]
    change QuotientGroup.mk' _ (transvection hv 0)=_
    rw [ht,map_one]
  map_mul' a b := by
    change QuotientGroup.mk' _ (transvection hv (a.toAdd+b.toAdd))=_
    rw [tr_add,map_mul]

theorem tr_fix (hv : lengthSq v=0) (a : traceZero K) :
    (transvection hv a).val *ᵥ v=v := by
  change (1+a.val • vecMulVec v (star v)) *ᵥ v=v
  rw [add_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,show star v ⬝ᵥ v=0 from hv]
  simp

theorem root_inj [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (hv : lengthSq v=0) (hne : v≠0) : Function.Injective (root hv) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro a ha
  have ht : transvection hv a.toAdd∈Subgroup.center (SU K n) := (QuotientGroup.eq_one_iff _).mp ha
  obtain ⟨b,_,_,he⟩ := center_scalar h hn ht
  have hf := tr_fix hv a.toAdd
  rw [he] at hf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hb : b=1 := by
    have hh := congrFun hf i
    rw [mulVec_diagonal] at hh
    exact mul_right_cancel₀ (show v i≠0 from hi) (hh.trans (one_mul _).symm)
  rw [hb,diagonal_one] at he
  change 1+a.toAdd.val • vecMulVec v (star v)=1 at he
  have hz := (smul_eq_zero.mp (add_eq_left.mp he)).resolve_right
    (vecMulVec_ne_zero hne (by simpa using hne))
  exact Subgroup.mem_bot.mpr (show a.toAdd=(0:traceZero K) from Subtype.ext hz)

#print axioms root_inj
#print axioms tr_add
#print axioms root

end
end HS.AlmostSimple.Hermitian
