module

public import Witness.ExceptionalSmallOrders

@[expose] public section

/-! The remaining numerical bounds, separate from identification
of any actual group. All indices here are the original group indices. -/
namespace HS.AlmostSimple

noncomputable section
open Function

namespace AtlasRow

def remaining : List AtlasRow := [.McL,.Suz,.Fi22,.Fi23,.Co1,.Fi24,.B,.M]

theorem split (r : AtlasRow) :
    r ∈ by_order ∨ r ∈ more_orders ∨ r = .Ru ∨ r = .Co2 ∨ r = .Co3 ∨ r ∈ remaining := by
  cases r <;> decide

theorem all_sporadic {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (r : AtlasRow)
    (hs : Nat.card N = r.size) (hq : Nat.card (G ⧸ N) ∣ 2)
    (hi : r ∈ remaining → ∀ H : Subgroup N, H ≠ ⊤ → r.floorIndex ≤ H.index) :
    CosetIndexRepetition G := by
  rcases r.split with h|h|rfl|rfl|rfl|h
  · exact r.extension_by_order N h hs hq
  · exact r.extension_primitive N h hs hq
  · exact IndexData.rudvalis.extension (IndexData.gap_valid _ (by simp)) N hs hq
  · exact IndexData.conwayTwo.extension (IndexData.gap_valid _ (by simp)) N hs hq
  · exact IndexData.conwayThree.extension (IndexData.gap_valid _ (by simp)) N hs hq
  · exact r.checked_extension N hs hq (hi h)

#print axioms all_sporadic
end AtlasRow
end

end HS.AlmostSimple
