import NT.GraphTheory.LoopyGames.Prefix
import NT.GraphTheory.LoopyGames.Trials.H4
import NT.GraphTheory.LoopyGames.Trials.H5
import NT.GraphTheory.LoopyGames.Trials.H6
import NT.GraphTheory.LoopyGames.Trials.H7
import NT.GraphTheory.LoopyGames.Trials.H8
import NT.GraphTheory.LoopyGames.Trials.H9
import NT.GraphTheory.LoopyGames.Trials.H10
import NT.GraphTheory.LoopyGames.Trials.H11
import NT.GraphTheory.LoopyGames.Trials.H12
import NT.GraphTheory.LoopyGames.Trials.H13

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

theorem checkedPrefixH14 : ReplayPrefix 10 (graphH.drop 4) prefixH H13.after := by
  have start : prefixH = H4.input := by rfl
  rw [start]
  apply ReplayPrefix.cons H4.verified
  have link : H4.output.flatten = sources (H5.chunks.flatMap Prod.fst) := by rfl
  rw [show H4.after = H5.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H5.verified
  have link : H5.output.flatten = sources (H6.chunks.flatMap Prod.fst) := by rfl
  rw [show H5.after = H6.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H6.verified
  have link : H6.output.flatten = sources (H7.chunks.flatMap Prod.fst) := by rfl
  rw [show H6.after = H7.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H7.verified
  have link : H7.output.flatten = sources (H8.chunks.flatMap Prod.fst) := by rfl
  rw [show H7.after = H8.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H8.verified
  have link : H8.output.flatten = sources (H9.chunks.flatMap Prod.fst) := by rfl
  rw [show H8.after = H9.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H9.verified
  have link : H9.output.flatten = sources (H10.chunks.flatMap Prod.fst) := by rfl
  rw [show H9.after = H10.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H10.verified
  have link : H10.output.flatten = sources (H11.chunks.flatMap Prod.fst) := by rfl
  rw [show H10.after = H11.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H11.verified
  have link : H11.output.flatten = sources (H12.chunks.flatMap Prod.fst) := by rfl
  rw [show H11.after = H12.input from congrArg unpackRows link]
  apply ReplayPrefix.cons H12.verified
  have link : H12.output.flatten = sources (H13.chunks.flatMap Prod.fst) := by rfl
  rw [show H12.after = H13.input from congrArg unpackRows link]
  exact ReplayPrefix.cons H13.verified (ReplayPrefix.nil _ _)

#print axioms checkedPrefixH14

end KNSV
