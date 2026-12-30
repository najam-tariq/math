import NT.Combinatorics.MincNine.Replay.L2B069

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin204_4_19 : childSlice orderNineWire204 4 19 = true :=
  childSlice_extend _ 4 9 10 orderNineChildren204_4_9 orderNineChildren204_13_10

theorem orderNineChildrenJoin204_0_23 : childSlice orderNineWire204 0 23 = true :=
  childSlice_extend _ 0 4 19 orderNineChildren204_0_4 orderNineChildrenJoin204_4_19

theorem orderNineChildrenCount204 : orderNineWire204.decode.children.length=23 := by decide +kernel

theorem orderNineWindow204_1 : checkSlice remainingWires 204 1 = true := by
  apply remaining_single_of_children 204 (by rw [remaining_count]; decide)
  change childSlice orderNineWire204 0 orderNineWire204.decode.children.length = true
  rw [orderNineChildrenCount204]
  exact orderNineChildrenJoin204_0_23

end Minc
