import NT.GraphTheory.LoopyGames.TerminalCore
import NT.GraphTheory.LoopyGames.Trials.PrefixG24

namespace KNSV

set_option maxRecDepth 90000
set_option maxHeartbeats 12000000

theorem terminalG_attained : G23.after=finalG := by
  unfold G23.after finalG
  apply congrArg unpackRows
  rfl

theorem actual_loopyG : loopyCoeff 13 graphG 16 loopyWitnessKey=6471 := by
  unfold loopyCoeff
  rw [if_pos (by decide : 16=graphG.length-loopyWitnessKey.sum),
    loopyCoeff_fast,fastTable,fastRun_prefix 4,prefixG_checked]
  have h := checkedPrefixG24.count loopyKey loopyKey_forget loopyKey_perm loopyWitnessKey
  rw [terminalG_attained] at h
  exact h.trans loopyFinalG

#print axioms actual_loopyG

end KNSV
