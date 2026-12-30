module

public import Witness.BinaryPrefixSmall
public import Witness.BinaryPrefixMiddle
public import Witness.BinaryPrefixLarge
public import Witness.ProjectiveBinaryFiveOuter
public import Witness.BinarySixOuter
public import Witness.BinaryFourExceptional
public import Witness.ProjectiveThreeTwoOuter

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

/-- Every finite group with a self-centralizing normal subgroup
isomorphic to PSL(n,2) in the indicated interval has index repetition. -/
theorem binary_five_to_thirty_two {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 5≤n) (hn' : n≤32) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  rcases (show n=5 ∨ n=6 ∨ 7≤n by omega) with rfl|rfl|h7
  · exact pslBinaryFive_almostSimple_extension N e hC
  · exact pslBinarySix_almostSimple_extension N e hC
  by_cases h10 : n≤10
  · exact binary_seven_to_ten N h7 h10 e hC
  by_cases h20 : n≤20
  · exact binary_11_20 N (by omega) h20 e hC
  by_cases h30 : n≤30
  · exact binary_21_30 N (by omega) h30 e hC
  exact binary_31_32 N (by omega) hn' e hC

theorem binary_three_to_thirty_two {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 3≤n) (hn' : n≤32) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  rcases (show n=3 ∨ n=4 ∨ 5≤n by omega) with rfl|rfl|h5
  · exact pslThreeTwo_almostSimple_extension N e hC
  · exact BinaryFour.binary_four_extension N e hC
  · exact binary_five_to_thirty_two N h5 hn' e hC

#print axioms binary_three_to_thirty_two
#print axioms binary_five_to_thirty_two

end HS.AlmostSimple.BinaryGeometry
