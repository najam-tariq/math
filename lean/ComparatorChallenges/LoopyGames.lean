/- Frozen reference for family 060. Keep separate from the candidate import graph. -/
import NT.GraphTheory.LoopyGames.ActualG
import NT.GraphTheory.LoopyGames.ActualH
import NT.GraphTheory.LoopyGames.ScalarEnd.Compare

namespace KNSV

/-- The exact 13-vertex witnesses have identical U-polynomials and the
stated different coefficients in their loopy polynomials. -/
theorem knsv_archived_witness : ArchivedWitness := by
  have hG : ReplayPrefix 20 (graphG.drop 4) prefixG finalG :=
    terminalG_attained ▸ checkedPrefixG24
  have hH : ReplayPrefix 20 (graphH.drop 4) prefixH finalH :=
    terminalH_attained ▸ checkedPrefixH24
  exact archived_of_complete_replay_counts hG hH uFinal_equal loopyFinalG loopyFinalH

/-- The first equivalence in Conjecture 8.1 already fails. -/
theorem knsv_conjecture_8_1_false : ¬ Conjecture8_1_first :=
  refutes_8_1_of_archived knsv_archived_witness

#print axioms knsv_archived_witness
#print axioms knsv_conjecture_8_1_false

end KNSV
