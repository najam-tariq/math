import NT.Combinatorics.MincNine.Replay.L2B025

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin101_4_19 : childSlice orderNineWire101 4 19 = true :=
  childSlice_extend _ 4 9 10 orderNineChildren101_4_9 orderNineChildren101_13_10

theorem orderNineChildrenJoin101_0_23 : childSlice orderNineWire101 0 23 = true :=
  childSlice_extend _ 0 4 19 orderNineChildren101_0_4 orderNineChildrenJoin101_4_19

theorem orderNineChildrenCount101 : orderNineWire101.decode.children.length=23 := by decide +kernel

theorem orderNineWindow101_1 : checkSlice remainingWires 101 1 = true := by
  apply remaining_single_of_children 101 (by rw [remaining_count]; decide)
  change childSlice orderNineWire101 0 orderNineWire101.decode.children.length = true
  rw [orderNineChildrenCount101]
  exact orderNineChildrenJoin101_0_23

end Minc
