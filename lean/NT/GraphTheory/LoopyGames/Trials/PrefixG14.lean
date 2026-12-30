import NT.GraphTheory.LoopyGames.Prefix
import NT.GraphTheory.LoopyGames.Trials.G4
import NT.GraphTheory.LoopyGames.Trials.G5
import NT.GraphTheory.LoopyGames.Trials.G6
import NT.GraphTheory.LoopyGames.Trials.G7
import NT.GraphTheory.LoopyGames.Trials.G8
import NT.GraphTheory.LoopyGames.Trials.G9
import NT.GraphTheory.LoopyGames.Trials.G10
import NT.GraphTheory.LoopyGames.Trials.G11
import NT.GraphTheory.LoopyGames.Trials.G12
import NT.GraphTheory.LoopyGames.Trials.G13

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

theorem checkedPrefixG14 : ReplayPrefix 10 (graphG.drop 4) prefixG G13.after := by
  have start : prefixG = G4.input := by rfl
  rw [start]
  apply ReplayPrefix.cons G4.verified
  have link : G4.output.flatten = sources (G5.chunks.flatMap Prod.fst) := by rfl
  rw [show G4.after = G5.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G5.verified
  have link : G5.output.flatten = sources (G6.chunks.flatMap Prod.fst) := by rfl
  rw [show G5.after = G6.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G6.verified
  have link : G6.output.flatten = sources (G7.chunks.flatMap Prod.fst) := by rfl
  rw [show G6.after = G7.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G7.verified
  have link : G7.output.flatten = sources (G8.chunks.flatMap Prod.fst) := by rfl
  rw [show G7.after = G8.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G8.verified
  have link : G8.output.flatten = sources (G9.chunks.flatMap Prod.fst) := by rfl
  rw [show G8.after = G9.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G9.verified
  have link : G9.output.flatten = sources (G10.chunks.flatMap Prod.fst) := by rfl
  rw [show G9.after = G10.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G10.verified
  have link : G10.output.flatten = sources (G11.chunks.flatMap Prod.fst) := by rfl
  rw [show G10.after = G11.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G11.verified
  have link : G11.output.flatten = sources (G12.chunks.flatMap Prod.fst) := by rfl
  rw [show G11.after = G12.input from congrArg unpackRows link]
  apply ReplayPrefix.cons G12.verified
  have link : G12.output.flatten = sources (G13.chunks.flatMap Prod.fst) := by rfl
  rw [show G12.after = G13.input from congrArg unpackRows link]
  exact ReplayPrefix.cons G13.verified (ReplayPrefix.nil _ _)

#print axioms checkedPrefixG14

end KNSV
