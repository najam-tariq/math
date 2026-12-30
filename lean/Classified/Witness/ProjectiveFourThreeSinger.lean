module

public import Witness.ProjectiveFourThreePair
public import Witness.ProjectiveFourThreeRepetition
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair


def raw4 : Four →* Mat 4 where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem raw4_injective : Function.Injective raw4 := Subtype.val_injective

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem aPowThirteenRaw : aRaw^13=(1:Mat 4) := by decide +kernel

theorem aPowThirteen : A^13=1 := by
  apply raw4_injective
  rw [map_pow,map_one]
  exact aPowThirteenRaw

private theorem aP_nonone : AP≠1 := by
  intro he
  have hA : A∈Subgroup.center Four := (QuotientGroup.eq_one_iff A).mp he
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have h10 := congrArg (fun M : Mat 4 => M 1 0) hc
  have hz : (Matrix.scalar (Fin 4) c) 1 0=0 := by simp [Matrix.scalar_apply]
  change (Matrix.scalar (Fin 4) c) 1 0 = A.val 1 0 at h10
  rw [hz] at h10
  exact one_ne_zero h10.symm

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem order_aP : orderOf AP=13 := by
  apply orderOf_eq_prime
  · rw [←map_pow,aPowThirteen,map_one]
  · exact aP_nonone

private def orderThirteenSylow (x : PSL(4,K)) (hx : orderOf x=13) : Sylow 13 (PSL(4,K)) :=
  Sylow.ofCard (Subgroup.zpowers x) (by
    rw [Nat.card_zpowers,hx,pslFourThree_card,show (6065280:ℕ)=13*466560 by decide]
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.Prime.factorization_self (by decide),Nat.factorization_eq_zero_of_not_dvd (by decide)]
    decide)

theorem psl_singer_power (x : PSL(4,K)) (hx : orderOf x=13) :
    ∃ (g : PSL(4,K)) (e : Fin 13), e≠0 ∧ x=MulAut.conj g (AP^e.val) := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (PSL(4,K))
    (orderThirteenSylow AP order_aP) (orderThirteenSylow x hx)
  have he := congrArg (fun S : Sylow 13 (PSL(4,K)) => S.toSubgroup) hg
  change (g • orderThirteenSylow AP order_aP : Sylow 13 (PSL(4,K))).toSubgroup=
    (orderThirteenSylow x hx).toSubgroup at he
  rw [Sylow.smul_def,Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def] at he
  change (Subgroup.zpowers AP).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers x at he
  have hm : x ∈ (Subgroup.zpowers AP).map (MulAut.conj g).toMonoidHom :=
    (congrArg (fun S : Subgroup (PSL(4,K)) => x∈S) he).mpr (Subgroup.mem_zpowers x)
  obtain ⟨y,hy,heq⟩ := Subgroup.mem_map.mp hm
  obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hz : AP ^ (z%13) = AP ^ z := by
    have hh := zpow_mod_orderOf AP z
    rwa [order_aP] at hh
  have hn := Int.emod_nonneg z (show (13:ℤ)≠0 by decide)
  have hl := Int.emod_lt_of_pos z (show (0:ℤ)<13 by decide)
  let e : Fin 13 := ⟨(z%13).toNat,by omega⟩
  have hze : (e.val:ℤ)=z%13 := Int.toNat_of_nonneg hn
  rw [←hz,←hze,zpow_natCast] at heq
  refine ⟨g,e,?_,heq.symm⟩
  intro hh
  have hx' : x=1 := by simpa [hh] using heq.symm
  rw [hx',orderOf_one] at hx
  contradiction

#print axioms order_aP
#print axioms psl_singer_power
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
