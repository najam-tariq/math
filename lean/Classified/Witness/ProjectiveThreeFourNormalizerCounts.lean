module

public import Witness.ProjectiveThreeFourNormalizers
public import Witness.ProjectiveThreeFourNormalizerData

@[expose] public section

open Matrix
namespace HS.AlmostSimple.PSL34

theorem normalizer_seven_card : Nat.card (cycleNorm A₇)=21 := by
  have hs : CompanionShape A₇.val := by decide +kernel
  have h := liftedNormalizer_card_of_rows hs proj_A₇_order (by decide)
  rw [liftedNormalizer_card,show A₇.val=A₇raw from rfl,rows₇] at h
  omega

theorem normalizer_five_card : Nat.card (cycleNorm A₅)=10 := by
  have hs : CompanionShape A₅.val := by decide +kernel
  have h := liftedNormalizer_card_of_rows hs proj_A₅_order (by decide)
  rw [liftedNormalizer_card,show A₅.val=A₅raw from rfl,rows₅] at h
  omega

#print axioms normalizer_seven_card
#print axioms normalizer_five_card
end HS.AlmostSimple.PSL34
