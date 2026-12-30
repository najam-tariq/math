module

public import Witness.AlternatingSixGroups
public import Witness.AlternatingFiveExtension
public import Witness.QuotientsTwentyFour

@[expose] public section

open Equiv
namespace HS.AlmostSimple

/-- The literal symmetric group on six letters is covered by the
checked alternating-six argument, with its actual index-two quotient. -/
theorem symmetricSix_cosetIndexRepetition : CosetIndexRepetition (Perm (Fin 6)) := by
  let N := alternatingGroup (Fin 6)
  have h : Nat.card (Perm (Fin 6) ⧸ N)=2 := alternatingGroup.index_eq_two
  exact alternatingSix_extension_of_identification N (MulEquiv.refl N)
    (h ▸ (by decide : (2:ℕ) ∣ 4))

/-- The degree-at-most-six symmetric groups all satisfy repetition. The
degrees at most four use the order-dividing-24 theorem. -/
theorem smallSymmetric_cosetIndexRepetition (n : ℕ) (hn : n ≤ 6) :
    CosetIndexRepetition (Perm (Fin n)) := by
  by_cases h : n ≤ 4
  · apply cosetIndexRepetition_of_card_dvd_twentyfour
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    exact Nat.factorial_dvd_factorial h
  · have ht : n = 5 ∨ n = 6 := by omega
    rcases ht with rfl | rfl
    · exact symmetricFive_cosetIndexRepetition
    · exact symmetricSix_cosetIndexRepetition

#print axioms symmetricSix_cosetIndexRepetition
#print axioms smallSymmetric_cosetIndexRepetition
end HS.AlmostSimple
