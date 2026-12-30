module

public import Witness.ProjectiveFourThreeOuterTable

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

private def F : Four := ⟨!![1,1,1,0;0,1,2,0;0,0,1,0;0,0,0,1],by decide +kernel⟩

private theorem f_rel : F*A=A^3*F := by
  apply raw4_injective
  rw [map_mul,map_mul,map_pow]
  decide +kernel

private theorem f_conj : MulAut.conj (project 4 F) AP=AP^3 := by
  change MulAut.conj (project 4 F) (project 4 A) = (project 4 A)^3
  rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul,f_rel,mul_assoc,mul_inv_cancel,mul_one,map_pow]

private theorem f_pow_conj (n : ℕ) :
    MulAut.conj ((project 4 F)^n) AP=AP^(3^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,MulAut.mul_apply,ih,map_pow,f_conj,←pow_mul,pow_succ']

private theorem fin_exponents (e : Fin 13) (he : e≠0) :
    ∃ (k : Fin 4) (n : Fin 3), (3^n.val * baseExponent k)%13=e.val := by
  revert he e
  decide +kernel

theorem psl_singer_normalized (x : PSL(4,K)) (hx : orderOf x=13) :
    ∃ (g : PSL(4,K)) (k : Fin 4), x=MulAut.conj g (AP^baseExponent k) := by
  obtain ⟨g,e,he,hx'⟩ := psl_singer_power x hx
  obtain ⟨k,n,hkn⟩ := fin_exponents e he
  refine ⟨g*(project 4 F)^n.val,k,?_⟩
  have heq : AP ^ (3^n.val*baseExponent k) = AP^e.val := by
    rw [←pow_mod_orderOf AP (3^n.val*baseExponent k),order_aP,hkn]
  rw [hx',map_mul,MulAut.mul_apply,map_pow (MulAut.conj ((project 4 F)^n.val)),
    f_pow_conj,←pow_mul,heq]

#print axioms psl_singer_normalized
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
