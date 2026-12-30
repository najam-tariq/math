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
import NT.GraphTheory.LoopyGames.Trials.G14
import NT.GraphTheory.LoopyGames.Trials.G15
import NT.GraphTheory.LoopyGames.Trials.G16
import NT.GraphTheory.LoopyGames.Trials.G17
import NT.GraphTheory.LoopyGames.Trials.G18
import NT.GraphTheory.LoopyGames.Trials.G19
import NT.GraphTheory.LoopyGames.Trials.G20
import NT.GraphTheory.LoopyGames.Trials.G21
import NT.GraphTheory.LoopyGames.Trials.G22
import NT.GraphTheory.LoopyGames.Trials.G23

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private theorem linkG4 : G4.output.flatten = sources (G5.chunks.flatMap Prod.fst) := by rfl

private theorem linkG5 : G5.output.flatten = sources (G6.chunks.flatMap Prod.fst) := by rfl

private theorem linkG6 : G6.output.flatten = sources (G7.chunks.flatMap Prod.fst) := by rfl

private theorem linkG7 : G7.output.flatten = sources (G8.chunks.flatMap Prod.fst) := by rfl

private theorem linkG8 : G8.output.flatten = sources (G9.chunks.flatMap Prod.fst) := by rfl

private theorem linkG9 : G9.output.flatten = sources (G10.chunks.flatMap Prod.fst) := by rfl

private theorem linkG10 : G10.output.flatten = sources (G11.chunks.flatMap Prod.fst) := by rfl

private theorem linkG11 : G11.output.flatten = sources (G12.chunks.flatMap Prod.fst) := by rfl

private theorem linkG12 : G12.output.flatten = sources (G13.chunks.flatMap Prod.fst) := by rfl

private theorem linkG13 : G13.output.flatten = sources (G14.chunks.flatMap Prod.fst) := by rfl

private theorem linkG14 : G14.output.flatten = sources (G15.chunks.flatMap Prod.fst) := by rfl

private theorem linkG15 : G15.output.flatten = sources (G16.chunks.flatMap Prod.fst) := by rfl

private theorem linkG16 : G16.output.flatten = sources (G17.chunks.flatMap Prod.fst) := by rfl

private theorem linkG17 : G17.output.flatten = sources (G18.chunks.flatMap Prod.fst) := by rfl

private theorem linkG18 : G18.output.flatten = sources (G19.chunks.flatMap Prod.fst) := by rfl

private theorem linkG19 : G19.output.flatten = sources (G20.chunks.flatMap Prod.fst) := by rfl

private theorem linkG20 : G20.output.flatten = sources (G21.chunks.flatMap Prod.fst) := by rfl

private theorem linkG21 : G21.output.flatten = sources (G22.chunks.flatMap Prod.fst) := by rfl

private theorem linkG22 : G22.output.flatten = sources (G23.chunks.flatMap Prod.fst) := by rfl

theorem checkedPrefixG24 : ReplayPrefix 20 (graphG.drop 4) prefixG G23.after := by
  have start : prefixG = G4.input := by rfl
  rw [start]
  apply ReplayPrefix.cons G4.verified
  rw [show G4.after = G5.input from congrArg unpackRows linkG4]
  apply ReplayPrefix.cons G5.verified
  rw [show G5.after = G6.input from congrArg unpackRows linkG5]
  apply ReplayPrefix.cons G6.verified
  rw [show G6.after = G7.input from congrArg unpackRows linkG6]
  apply ReplayPrefix.cons G7.verified
  rw [show G7.after = G8.input from congrArg unpackRows linkG7]
  apply ReplayPrefix.cons G8.verified
  rw [show G8.after = G9.input from congrArg unpackRows linkG8]
  apply ReplayPrefix.cons G9.verified
  rw [show G9.after = G10.input from congrArg unpackRows linkG9]
  apply ReplayPrefix.cons G10.verified
  rw [show G10.after = G11.input from congrArg unpackRows linkG10]
  apply ReplayPrefix.cons G11.verified
  rw [show G11.after = G12.input from congrArg unpackRows linkG11]
  apply ReplayPrefix.cons G12.verified
  rw [show G12.after = G13.input from congrArg unpackRows linkG12]
  apply ReplayPrefix.cons G13.verified
  rw [show G13.after = G14.input from congrArg unpackRows linkG13]
  apply ReplayPrefix.cons G14.verified
  rw [show G14.after = G15.input from congrArg unpackRows linkG14]
  apply ReplayPrefix.cons G15.verified
  rw [show G15.after = G16.input from congrArg unpackRows linkG15]
  apply ReplayPrefix.cons G16.verified
  rw [show G16.after = G17.input from congrArg unpackRows linkG16]
  apply ReplayPrefix.cons G17.verified
  rw [show G17.after = G18.input from congrArg unpackRows linkG17]
  apply ReplayPrefix.cons G18.verified
  rw [show G18.after = G19.input from congrArg unpackRows linkG18]
  apply ReplayPrefix.cons G19.verified
  rw [show G19.after = G20.input from congrArg unpackRows linkG19]
  apply ReplayPrefix.cons G20.verified
  rw [show G20.after = G21.input from congrArg unpackRows linkG20]
  apply ReplayPrefix.cons G21.verified
  rw [show G21.after = G22.input from congrArg unpackRows linkG21]
  apply ReplayPrefix.cons G22.verified
  rw [show G22.after = G23.input from congrArg unpackRows linkG22]
  exact ReplayPrefix.cons G23.verified (ReplayPrefix.nil _ _)

#print axioms checkedPrefixG24

end KNSV
