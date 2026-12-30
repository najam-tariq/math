import NT.Combinatorics.MincNine.Replay.L2B049

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin142_0_19 : childSlice orderNineWire142 0 19 = true :=
  childSlice_extend _ 0 7 12 orderNineChildren142_0_7 orderNineChildren142_7_12

theorem orderNineChildrenCount142 : orderNineWire142.decode.children.length=19 := by decide +kernel

theorem orderNineWindow142_1 : checkSlice remainingWires 142 1 = true := by
  apply remaining_single_of_children 142 (by rw [remaining_count]; decide)
  change childSlice orderNineWire142 0 orderNineWire142.decode.children.length = true
  rw [orderNineChildrenCount142]
  exact orderNineChildrenJoin142_0_19

end Minc
