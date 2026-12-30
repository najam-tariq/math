module

public import Witness.UnitFiveField

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]


theorem no_seventy_two {G : Type} [Group G] [Finite G] [IsSimpleGroup G] :
    Nat.card G≠72 := by
  intro he
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Sylow.nonempty.some
  have hp : Nat.card (P : Subgroup G)=9 := by rw [P.card_eq_multiplicity,he]; decide +kernel
  have hi := P.toSubgroup.index_mul_card
  rw [hp,he] at hi
  have hd := P.card_dvd_index
  rw [show P.toSubgroup.index=8 by omega] at hd
  have hm := card_sylow_modEq_one 3 G
  let H := Subgroup.normalizer (P.toSubgroup : Set G)
  have hn : H≠⊤ := by
    intro e
    have ht : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp e
    rcases ht.eq_bot_or_eq_top with h|h
    · rw [h,Subgroup.card_bot] at hp; omega
    rw [h,Subgroup.card_top,he] at hp; omega
  have hb := card_le_index_factorial_of_simple H hn
  have ho : Nat.card (Sylow 3 G)=H.index := P.card_eq_index_normalizer
  have ht : H.index≤4 := by
    rw [←ho]
    have hu := Nat.le_of_dvd (by decide : 0<8) hd
    generalize Nat.card (Sylow 3 G)=k at *
    interval_cases k <;> first | decide | contradiction
  have := hb.trans (Nat.factorial_le ht)
  norm_num [Nat.factorial] at this
  omega

#print axioms no_seventy_two

end
end HS.AlmostSimple.Hermitian
