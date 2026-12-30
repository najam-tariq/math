module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Witness.AlternatingSixPerms
public import Witness.SimpleCosetIndex
public import Witness.OrderBounds

@[expose] public section

open Equiv
open scoped BigOperators

namespace HS.AlmostSimple

abbrev A5 := alternatingGroup (Fin 5)

theorem alternatingFive_card : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem simple_index_ge_five {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) (H : Subgroup G) (hH : H ≠ ⊤) : 5 ≤ H.index := by
  have h := card_le_index_factorial_of_simple H hH
  rw [hG] at h
  by_contra! hi
  have h' := Nat.factorial_le (show H.index ≤ 4 by omega)
  norm_num at h'
  omega

theorem simple_proper_order_le_twelve {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 60) (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card H ≤ 12 := by
  have hi := simple_index_ge_five hG H hH
  have hc := H.card_mul_index
  rw [hG] at hc
  have hb := Nat.mul_le_mul_left (Nat.card H) hi
  omega

/-- All possible proper subgroup orders for a simple group of order 60. -/
def alternatingFiveProperOrders : Finset ℕ := {1,2,3,4,5,6,10,12}

theorem alternatingFive_order_cover {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card H ∈ alternatingFiveProperOrders := by
  have hd := H.card_subgroup_dvd_card
  rw [hG] at hd
  have hc : ((60:ℕ).divisors.filter (· ≤ 12)) = alternatingFiveProperOrders := by decide +kernel
  rw [← hc]
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by decide⟩,
    simple_proper_order_le_twelve hG H hH⟩

def cycleFiveFive : Perm (Fin 5) := Fin.cycleRange (4 : Fin 5)

def fiveGenA : A5 :=
  ⟨cycleFiveFive, Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

def fiveGenB : A5 :=
  ⟨swap 1 2 * swap 3 4, Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

theorem five_genA_power : fiveGenA^5 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem five_genA_order : orderOf fiveGenA = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime five_genA_power (by decide +kernel)

theorem five_genB_power : fiveGenB^2 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem five_pair_power : (fiveGenA*fiveGenB)^3 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem five_pair_ne : fiveGenA*fiveGenB ≠ 1 := by decide +kernel

theorem five_pair_order : orderOf (fiveGenA*fiveGenB) = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime five_pair_power five_pair_ne

/-- Both a 5-cycle and the product of order three lie in the generated
subgroup, forcing its order to be at least 15. No proper subgroup is that large. -/
theorem a5_generators_generate :
    Subgroup.closure ({fiveGenA,fiveGenB} : Set A5) = ⊤ := by
  let H := Subgroup.closure ({fiveGenA,fiveGenB} : Set A5)
  have hA : fiveGenA ∈ H := Subgroup.subset_closure (by simp)
  have hB : fiveGenB ∈ H := Subgroup.subset_closure (by simp)
  have h5 := H.orderOf_dvd_natCard hA
  have h3 := H.orderOf_dvd_natCard (H.mul_mem hA hB)
  rw [five_genA_order] at h5
  rw [five_pair_order] at h3
  have h15 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 3) h5 h3
  have hlo := Nat.le_of_dvd Nat.card_pos h15
  by_contra hne
  letI : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hhi := simple_proper_order_le_twelve alternatingFive_card H hne
  omega

#print axioms simple_index_ge_five
#print axioms alternatingFive_order_cover
#print axioms a5_generators_generate

end HS.AlmostSimple
