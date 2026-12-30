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
import NT.GraphTheory.LoopyGames.Trials.H14
import NT.GraphTheory.LoopyGames.Trials.H15
import NT.GraphTheory.LoopyGames.Trials.H16
import NT.GraphTheory.LoopyGames.Trials.H17
import NT.GraphTheory.LoopyGames.Trials.H18
import NT.GraphTheory.LoopyGames.Trials.H19
import NT.GraphTheory.LoopyGames.Trials.H20
import NT.GraphTheory.LoopyGames.Trials.H21
import NT.GraphTheory.LoopyGames.Trials.H22
import NT.GraphTheory.LoopyGames.Trials.H23

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private theorem linkH4 : H4.output.flatten = sources (H5.chunks.flatMap Prod.fst) := by rfl

private theorem linkH5 : H5.output.flatten = sources (H6.chunks.flatMap Prod.fst) := by rfl

private theorem linkH6 : H6.output.flatten = sources (H7.chunks.flatMap Prod.fst) := by rfl

private theorem linkH7 : H7.output.flatten = sources (H8.chunks.flatMap Prod.fst) := by rfl

private theorem linkH8 : H8.output.flatten = sources (H9.chunks.flatMap Prod.fst) := by rfl

private theorem linkH9 : H9.output.flatten = sources (H10.chunks.flatMap Prod.fst) := by rfl

private theorem linkH10 : H10.output.flatten = sources (H11.chunks.flatMap Prod.fst) := by rfl

private theorem linkH11 : H11.output.flatten = sources (H12.chunks.flatMap Prod.fst) := by rfl

private theorem linkH12 : H12.output.flatten = sources (H13.chunks.flatMap Prod.fst) := by rfl

private theorem linkH13 : H13.output.flatten = sources (H14.chunks.flatMap Prod.fst) := by rfl

private theorem linkH14 : H14.output.flatten = sources (H15.chunks.flatMap Prod.fst) := by rfl

private theorem linkH15 : H15.output.flatten = sources (H16.chunks.flatMap Prod.fst) := by rfl

private theorem linkH16 : H16.output.flatten = sources (H17.chunks.flatMap Prod.fst) := by rfl

private theorem linkH17 : H17.output.flatten = sources (H18.chunks.flatMap Prod.fst) := by rfl

private theorem linkH18 : H18.output.flatten = sources (H19.chunks.flatMap Prod.fst) := by rfl

private theorem linkH19 : H19.output.flatten = sources (H20.chunks.flatMap Prod.fst) := by rfl

private theorem linkH20 : H20.output.flatten = sources (H21.chunks.flatMap Prod.fst) := by rfl

private theorem linkH21 : H21.output.flatten = sources (H22.chunks.flatMap Prod.fst) := by rfl

private theorem linkH22 : H22.output.flatten = sources (H23.chunks.flatMap Prod.fst) := by rfl

theorem checkedPrefixH24 : ReplayPrefix 20 (graphH.drop 4) prefixH H23.after := by
  have start : prefixH = H4.input := by rfl
  rw [start]
  apply ReplayPrefix.cons H4.verified
  rw [show H4.after = H5.input from congrArg unpackRows linkH4]
  apply ReplayPrefix.cons H5.verified
  rw [show H5.after = H6.input from congrArg unpackRows linkH5]
  apply ReplayPrefix.cons H6.verified
  rw [show H6.after = H7.input from congrArg unpackRows linkH6]
  apply ReplayPrefix.cons H7.verified
  rw [show H7.after = H8.input from congrArg unpackRows linkH7]
  apply ReplayPrefix.cons H8.verified
  rw [show H8.after = H9.input from congrArg unpackRows linkH8]
  apply ReplayPrefix.cons H9.verified
  rw [show H9.after = H10.input from congrArg unpackRows linkH9]
  apply ReplayPrefix.cons H10.verified
  rw [show H10.after = H11.input from congrArg unpackRows linkH10]
  apply ReplayPrefix.cons H11.verified
  rw [show H11.after = H12.input from congrArg unpackRows linkH11]
  apply ReplayPrefix.cons H12.verified
  rw [show H12.after = H13.input from congrArg unpackRows linkH12]
  apply ReplayPrefix.cons H13.verified
  rw [show H13.after = H14.input from congrArg unpackRows linkH13]
  apply ReplayPrefix.cons H14.verified
  rw [show H14.after = H15.input from congrArg unpackRows linkH14]
  apply ReplayPrefix.cons H15.verified
  rw [show H15.after = H16.input from congrArg unpackRows linkH15]
  apply ReplayPrefix.cons H16.verified
  rw [show H16.after = H17.input from congrArg unpackRows linkH16]
  apply ReplayPrefix.cons H17.verified
  rw [show H17.after = H18.input from congrArg unpackRows linkH17]
  apply ReplayPrefix.cons H18.verified
  rw [show H18.after = H19.input from congrArg unpackRows linkH18]
  apply ReplayPrefix.cons H19.verified
  rw [show H19.after = H20.input from congrArg unpackRows linkH19]
  apply ReplayPrefix.cons H20.verified
  rw [show H20.after = H21.input from congrArg unpackRows linkH20]
  apply ReplayPrefix.cons H21.verified
  rw [show H21.after = H22.input from congrArg unpackRows linkH21]
  apply ReplayPrefix.cons H22.verified
  rw [show H22.after = H23.input from congrArg unpackRows linkH22]
  exact ReplayPrefix.cons H23.verified (ReplayPrefix.nil _ _)

#print axioms checkedPrefixH24

end KNSV
