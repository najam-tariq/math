import NT.Combinatorics.MincNine.Replay.L1B063

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin180_4_19 : childSlice orderNineWire180 4 19 = true :=
  childSlice_extend _ 4 9 10 orderNineChildren180_4_9 orderNineChildren180_13_10

theorem orderNineChildrenJoin180_0_23 : childSlice orderNineWire180 0 23 = true :=
  childSlice_extend _ 0 4 19 orderNineChildren180_0_4 orderNineChildrenJoin180_4_19

theorem orderNineChildrenCount180 : orderNineWire180.decode.children.length=23 := by decide +kernel

theorem orderNineWindow180_1 : checkSlice remainingWires 180 1 = true := by
  apply remaining_single_of_children 180 (by rw [remaining_count]; decide)
  change childSlice orderNineWire180 0 orderNineWire180.decode.children.length = true
  rw [orderNineChildrenCount180]
  exact orderNineChildrenJoin180_0_23

end Minc
