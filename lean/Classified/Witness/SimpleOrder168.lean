module

public import Witness.SimpleCosetIndex
public import Witness.OrderBounds
public import Witness.PrimePowerQuotient

@[expose] public section

open Equiv
open scoped BigOperators

namespace HS.AlmostSimple

/-- A proper subgroup of a finite simple group gives a faithful coset
action. The resulting group order divides, rather than merely being
bounded by, the factorial of its index. -/
theorem card_dvd_index_factorial_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (H : Subgroup G) (hH : H≠⊤) :
    Nat.card G ∣ H.index.factorial := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  let f := MulAction.toPermHom G (G ⧸ H)
  let e := f.ofInjective (cosetAction_injective_of_simple H hH)
  have he : Nat.card G=Nat.card f.range := Nat.card_congr e.toEquiv
  have hp : Nat.card (Perm (G ⧸ H))=H.index.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,← Nat.card_eq_fintype_card]
    rfl
  rw [he,← hp]
  exact f.range.card_subgroup_dvd_card

/-- Divisibility rules out even index six in the simple group of order 168.
In particular the extra divisor 28 must not be included in the order sum. -/
theorem index_ge_seven_of_simple_card_168 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G=168) (H : Subgroup G) (hH : H≠⊤) :
    7≤H.index := by
  by_contra! h
  have hD := (card_dvd_index_factorial_of_simple H hH).trans
    (Nat.factorial_dvd_factorial (show H.index≤6 by omega))
  rw [hG] at hD
  exact (by decide : ¬ ((168:ℕ) ∣ Nat.factorial 6)) hD

def simple168ProperOrderEnvelope : Finset ℕ :=
  (168:ℕ).divisors.filter (·≤24)

theorem simple168ProperOrderEnvelope_sum : (∑ x ∈ simple168ProperOrderEnvelope, x)=102 := by
  decide +kernel

theorem simple168_order_cover {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G=168) (H : Subgroup G) (hH : H≠⊤) :
    Nat.card H∈simple168ProperOrderEnvelope := by
  have hI := index_ge_seven_of_simple_card_168 hG H hH
  have hSize := H.card_mul_index
  have hLe := Nat.mul_le_mul_left (Nat.card H) hI
  have hD := H.card_subgroup_dvd_card
  rw [hG] at hD hSize
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.2 ⟨hD,by decide⟩,by omega⟩

/-- In the order-168 branch the maximal-subgroup table is unnecessary.
The actual quotient order is still an explicit hypothesis. -/
theorem extension_of_simple_card_168 {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hN : Nat.card N=168) (hOut : Nat.card (G ⧸ N) ∣ 2) :
    CosetIndexRepetition G := by
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1) (by simpa using hOut)
  have hMass := kernelMass_le_order_sum (X := N) simple168ProperOrderEnvelope
    (simple168_order_cover hN)
  rw [← Nat.cast_sum,simple168ProperOrderEnvelope_sum,hN] at hMass
  have hM : quotientMassBound 2=3/2 := by decide +kernel
  apply normal_extension N (t := 2) (by decide) hOut hQ
  rw [hM]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

#print axioms card_dvd_index_factorial_of_simple
#print axioms extension_of_simple_card_168

end HS.AlmostSimple
