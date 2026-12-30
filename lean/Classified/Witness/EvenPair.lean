module

public import Witness.EvenScalar

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v x y : V}

theorem ev_unit (F : good B) (h : B.pair x y=1) :
    B.pair (evPerm B F x) (evPerm B F y)=1 := by
  have he : (tr B x 1).val y=(tr B y 1).val x := by
    rw [tr_apply,tr_apply,evsym B y,h,one_mul,one_smul,one_smul,add_comm]
  have hh := congrArg (evPerm B F) he
  rw [ev_action,ev_action,ev_spec,ev_spec,tr_apply,tr_apply,evsym B (evPerm B F y),
    one_mul] at hh
  have hn : evPerm B F x-evPerm B F y≠0 := by
    intro e
    have := (evPerm B F).injective (sub_eq_zero.mp e)
    rw [this,B.alt] at h
    exact zero_ne_one h
  apply smul_left_injective K hn
  dsimp only
  rw [smul_sub,one_smul,sub_eq_sub_iff_add_eq_add,add_comm _ (evPerm B F y),hh,add_comm]

variable [Finite K]

theorem ev_pair (hv : v≠0) (F : good B) (hf : evSig B hv F=1) (x y : V) :
    B.pair (evPerm B F x) (evPerm B F y)=B.pair x y := by
  by_cases h : B.pair x y=0
  · exact ((ev_ortho B F x y).mpr h).trans h.symm
  have hh := ev_unit B F (x:=x) (y:=(B.pair x y)⁻¹ • y)
    (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h])
  have ht (a : K) : evScalar B hv F a=a := DFunLike.congr_fun hf a
  rw [ev_smul B hv,ht,map_smul,smul_eq_mul] at hh
  apply mul_left_cancel₀ (inv_ne_zero h)
  rw [hh,inv_mul_cancel₀ h]

#print axioms ev_pair

end
end HS.AlmostSimple.Polar
