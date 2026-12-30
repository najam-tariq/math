import NT.GroupTheory.CosetPartitions.PacketLabels
import NT.GroupTheory.CosetPartitions.SmallOddsBound

namespace HS.Packets

/-- Only the prime aggregates remain as numerical inputs. The small
odd reciprocal subtraction is already bounded in the kernel. -/
theorem manuscript_tail_of_prime_product
    (h : (11675/1000 : ℚ) < manuscriptProductMass) :
    (272/100 : ℚ) < manuscriptTailBound := by
  rw [manuscriptTailBound]
  calc
    _ = (11675/1000 : ℚ) - 1791/200 := by norm_num
    _ < manuscriptProductMass - 1791/200 := sub_lt_sub_right h _
    _ ≤ _ := sub_le_sub_left manuscript_small_odds_upper _

theorem manuscript_quotient_nonconverse_from_prime_aggregates
    (hbits : manuscriptBits ≤ 3099628)
    (hproduct : (11675/1000 : ℚ) < manuscriptProductMass) :
    ManuscriptQuotientNonconverse :=
  manuscript_quotient_nonconverse_from_two_bounds hbits (manuscript_tail_of_prime_product hproduct)

#print axioms manuscript_quotient_nonconverse_from_prime_aggregates

end HS.Packets
