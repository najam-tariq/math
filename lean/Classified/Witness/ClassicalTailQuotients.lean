module

public import Witness.ClassicalTail
public import Witness.QuotientsTwentyFour

@[expose] public section

namespace HS.AlmostSimple

/-- All 67 classical divisor-tail cases have their quotient repetition
input discharged, including the two with outer multiple 24. -/
theorem extension_classical_tail_from_cover {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (r : BucketRow) (hr : r ∈ classicalTailRows)
    (hCard : Nat.card N = r.size)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.minIndex ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ r.outer) : CosetIndexRepetition G := by
  by_cases h24 : r.outer = 24
  · exact extension_classical_tail N r hr hCard hm hDiv
      (cosetIndexRepetition_of_card_dvd_twentyfour (h24 ▸ hDiv))
  · exact extension_classical_tail_of_outer_ne_twentyfour N r hr h24 hCard hm hDiv

#print axioms extension_classical_tail_from_cover

end HS.AlmostSimple
