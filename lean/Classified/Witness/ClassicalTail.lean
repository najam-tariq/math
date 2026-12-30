module

public import Witness.ClassicalTailLinearSmall
public import Witness.ClassicalTailLinearLarge
public import Witness.ClassicalTailOther
public import Witness.SmallQuotients

@[expose] public section

namespace HS.AlmostSimple

/-- The 67 divisor-tail rows of the manuscript's classical sweep. The six
rows requiring maximal orders are covered separately by Witness.TableData. -/
def classicalTailRows : List BucketRow := tailRowsLinearSmall ++ tailRowsLinearLarge ++ tailRowsOther

theorem classicalTailRows_card : classicalTailRows.length = 67 := by decide +kernel

theorem classicalTailRows_checked (r : BucketRow) (h : r ∈ classicalTailRows) : r.Checks := by
  simp only [classicalTailRows, List.mem_append] at h
  rcases h with (h | h) | h
  · exact tailRowsLinearSmall_checked r h
  · exact tailRowsLinearLarge_checked r h
  · exact tailRowsOther_checked r h

/-- The checked tails imply the group result for the corresponding case,
given its actual socle size, minimum index and quotient input. -/
theorem extension_classical_tail {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : BucketRow) (hr : r ∈ classicalTailRows)
    (hCard : Nat.card N = r.size)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.minIndex ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ r.outer)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G :=
  r.checked_extension N (classicalTailRows_checked r hr) hCard hm hDiv hQ

theorem classicalTailRows_small_quotients_card :
    (classicalTailRows.filter (fun r => r.outer != 24)).length = 65 := by decide +kernel

/-- Only the two outer-multiple 24 rows still need a general quotient
input. The other rows have quotient order dividing 12, 8, or 5. -/
theorem extension_classical_tail_of_outer_ne_twentyfour
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : BucketRow) (hr : r ∈ classicalTailRows) (h24 : r.outer ≠ 24)
    (hCard : Nat.card N = r.size)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.minIndex ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ r.outer) : CosetIndexRepetition G := by
  have h : (classicalTailRows.all (fun r =>
      decide (r.outer = 24 ∨ r.outer ∣ 12 ∨ r.outer ∣ 8 ∨ r.outer ∣ 5))) = true := by
    decide +kernel
  have ht := of_decide_eq_true ((List.all_eq_true.mp h) r hr)
  refine extension_classical_tail N r hr hCard hm hDiv ?_
  rcases ht with ht | ht | ht | ht
  · exact (h24 ht).elim
  · exact cosetIndexRepetition_of_card_dvd_twelve (hDiv.trans ht)
  · exact cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 3) (hDiv.trans ht)
  · exact cosetIndexRepetition_of_card_dvd_prime_power (by decide : Nat.Prime 5)
      (k := 1) (hDiv.trans ht)

#print axioms classicalTailRows_card
#print axioms classicalTailRows_checked
#print axioms classicalTailRows_small_quotients_card
#print axioms extension_classical_tail
#print axioms extension_classical_tail_of_outer_ne_twentyfour

end HS.AlmostSimple
