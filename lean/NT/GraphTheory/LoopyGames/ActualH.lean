import NT.GraphTheory.LoopyGames.TerminalCore
import NT.GraphTheory.LoopyGames.Trials.PrefixH24

namespace KNSV

set_option maxRecDepth 90000
set_option maxHeartbeats 12000000

theorem terminalH_attained : H23.after=finalH := by
  unfold H23.after finalH
  apply congrArg unpackRows
  rfl

theorem actual_loopyH : loopyCoeff 13 graphH 16 loopyWitnessKey=6472 := by
  unfold loopyCoeff
  rw [if_pos (by decide : 16=graphH.length-loopyWitnessKey.sum),
    loopyCoeff_fast,fastTable,fastRun_prefix 4,prefixH_checked]
  have h := checkedPrefixH24.count loopyKey loopyKey_forget loopyKey_perm loopyWitnessKey
  rw [terminalH_attained] at h
  exact h.trans loopyFinalH

#print axioms actual_loopyH

end KNSV
