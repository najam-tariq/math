module

public import Witness.PrimitiveScreen

@[expose] public section

/-! A weaker outer bound is sufficient for the O'Nan row. With the
primitive divisibility test there is no need for an ATLAS subgroup table. -/
namespace HS.AlmostSimple
noncomputable section
namespace AtlasRow

def onFour : List (ℕ × ℕ) := [(2,11), (3,4), (5,1), (7,3), (11,1), (19,1), (31,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem on_numerical :
    (∀ m ∈ List.range 46, ¬ possibleMaximal ON.size m (ON.doubledFactors.map Prod.fst)) ∧
    verifiesTail (ON.size * 2^2) 46 onFour = true := by decide +kernel

theorem on_extension_four {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hs : Nat.card N = ON.size) (hq : Nat.card (G ⧸ N) ∣ 4) :
    CosetIndexRepetition G :=
  extension_distinct_tail N (e := 2) Nat.prime_two hq
    (floor_of_maximal hs on_numerical.1)
    (by rw [hs]; exact verifiesTail_sound on_numerical.2)

#print axioms on_numerical
#print axioms on_extension_four

end AtlasRow
end

end HS.AlmostSimple
