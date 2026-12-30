import NT.Combinatorics.MincNine.Replay.L1B071

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin207_0_19 : childSlice orderNineWire207 0 19 = true :=
  childSlice_extend _ 0 9 10 orderNineChildren207_0_9 orderNineChildren207_9_10

theorem orderNineChildrenCount207 : orderNineWire207.decode.children.length=19 := by decide +kernel

theorem orderNineWindow207_1 : checkSlice remainingWires 207 1 = true := by
  apply remaining_single_of_children 207 (by rw [remaining_count]; decide)
  change childSlice orderNineWire207 0 orderNineWire207.decode.children.length = true
  rw [orderNineChildrenCount207]
  exact orderNineChildrenJoin207_0_19

end Minc
