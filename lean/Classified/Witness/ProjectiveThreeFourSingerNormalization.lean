module

public import Witness.ProjectiveThreeFourPair

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.PSL34

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def orderSevenSylow (x : Projective3) (hx : orderOf x=7) : Sylow 7 (Projective3) :=
  Sylow.ofCard (Subgroup.zpowers x) (by
    rw [Nat.card_zpowers,hx,group_card,show (20160:ℕ)=7*2880 from rfl]
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.Prime.factorization_self (by decide),Nat.factorization_eq_zero_of_not_dvd (by decide)]; rfl)

theorem psl_singer_power (x : Projective3) (hx : orderOf x=7) :
    ∃ (g : Projective3) (e : Fin 7), e≠0 ∧ x=MulAut.conj g (AP^e.val) := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Projective3)
    (orderSevenSylow AP proj_A₇_order) (orderSevenSylow x hx)
  have he := congrArg (fun S : Sylow 7 (Projective3) => S.toSubgroup) hg
  change (g • orderSevenSylow AP proj_A₇_order : Sylow 7 (Projective3)).toSubgroup=
    (orderSevenSylow x hx).toSubgroup at he
  rw [Sylow.smul_def,Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def] at he
  change (Subgroup.zpowers AP).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers x at he
  have hm : x ∈ (Subgroup.zpowers AP).map (MulAut.conj g).toMonoidHom :=
    (congrArg (fun S : Subgroup (Projective3) => x∈S) he).mpr (Subgroup.mem_zpowers x)
  obtain ⟨y,hy,heq⟩ := Subgroup.mem_map.mp hm
  obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hz : AP ^ (z%7) = AP ^ z := by
    have hh := zpow_mod_orderOf AP z
    rwa [proj_A₇_order] at hh
  have hn := Int.emod_nonneg z (show (7:ℤ)≠0 by decide)
  have hl := Int.emod_lt_of_pos z (show (0:ℤ)<7 by decide)
  let e : Fin 7 := ⟨(z%7).toNat,by omega⟩
  have hze : (e.val:ℤ)=z%7 := Int.toNat_of_nonneg hn
  rw [←hz,←hze,zpow_natCast] at heq
  refine ⟨g,e,?_,heq.symm⟩
  intro hh
  have hx' : x=1 := by simpa [hh] using heq.symm
  rw [hx',orderOf_one] at hx
  contradiction

def baseExponent : Fin 2 → ℕ := ![1,3]

private def F : SL3 := ⟨!![0,1,1;0,0,1;1,1,0],by decide +kernel⟩

private theorem f_rel : F*A₇=A₇^4*F := by
  apply raw_injective
  rw [map_mul,map_mul,map_pow]
  decide +kernel

private theorem f_conj : MulAut.conj (proj F) AP=AP^4 := by
  change MulAut.conj (proj F) (proj A₇) = (proj A₇)^4
  rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul,f_rel,mul_assoc,mul_inv_cancel,mul_one,map_pow]

private theorem f_pow_conj (n : ℕ) :
    MulAut.conj ((proj F)^n) AP=AP^(4^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,MulAut.mul_apply,ih,map_pow,f_conj,←pow_mul,pow_succ']

private theorem fin_exponents (e : Fin 7) (he : e≠0) :
    ∃ (k : Fin 2) (n : Fin 3), (4^n.val * baseExponent k)%7=e.val := by
  revert he e
  decide +kernel

theorem psl_singer_normalized (x : Projective3) (hx : orderOf x=7) :
    ∃ (g : Projective3) (k : Fin 2), x=MulAut.conj g (AP^baseExponent k) := by
  obtain ⟨g,e,he,hx'⟩ := psl_singer_power x hx
  obtain ⟨k,n,hkn⟩ := fin_exponents e he
  refine ⟨g*(proj F)^n.val,k,?_⟩
  have heq : AP ^ (4^n.val*baseExponent k) = AP^e.val := by
    rw [←pow_mod_orderOf AP (4^n.val*baseExponent k),proj_A₇_order,hkn]
  rw [hx',map_mul,MulAut.mul_apply,map_pow (MulAut.conj ((proj F)^n.val)),
    f_pow_conj,←pow_mul,heq]

#print axioms psl_singer_power
#print axioms psl_singer_normalized
end HS.AlmostSimple.PSL34
