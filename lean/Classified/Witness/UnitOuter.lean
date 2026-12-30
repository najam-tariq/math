module

public import Witness.UnitScalars
public import Witness.AlmostSimpleBridge
public import Witness.ProjectiveRankTwoOuter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K] [IsSimpleGroup (PSU K n)]

theorem conj_inj (h : FieldSize K q) (hn : 3≤n) :
    Function.Injective (MulAut.conj : PSU K n →* MulAut (PSU K n)) := by
  obtain ⟨v,hv,hv0,_⟩ := plane_exists h hn
  obtain ⟨u,hu⟩ := chart_partner h hv hv0
  obtain ⟨b,hb⟩ := par_exists h
  apply FieldGeometry.conj_faithful
  refine ⟨root hv b,root hu.1 b,fun e => ?_⟩
  exact one_ne_zero (hu.2.symm.trans ((root_comm h hn hv hu.1 hb hb).mp e))

theorem outer_dvd (h : FieldSize K q) (hn : 3≤n) {f : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q=p^f) : Nat.card (OuterAut (PSU K n)) ∣ 2*f*Nat.gcd (q+1) n := by
  have ht : Nat.card (RingAut K)=2*f := RankTwo.fieldAut_card_of_card_pow
    (p:=p) (by rw [h.card,hq,←pow_mul,mul_comm f])
  have hu := Nat.mul_dvd_mul (field_index h hn) (action_dvd h hn)
  rw [Subgroup.index_mul_card,ht] at hu
  have hs := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SU K n))
  rw [center_card h hn] at hs
  change Nat.card (SU K n)=Nat.card (PSU K n)*_ at hs
  have hi : Nat.card (innerAut (PSU K n))=Nat.card (PSU K n) :=
    (Nat.card_congr (Equiv.ofInjective _ (conj_inj h hn))).symm
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut (PSU K n)),hi,hs,
    mul_comm (Nat.card (PSU K n)),←mul_assoc] at hu
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos hu

#print axioms outer_dvd

end
end HS.AlmostSimple.Hermitian
