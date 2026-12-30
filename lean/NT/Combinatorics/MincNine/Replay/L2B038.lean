import NT.Combinatorics.MincNine.Replay.L2B037

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin123_5_16 : childSlice orderNineWire123 5 16 = true :=
  childSlice_extend _ 5 11 5 orderNineChildren123_5_11 orderNineChildren123_16_5

theorem orderNineChildrenJoin123_0_21 : childSlice orderNineWire123 0 21 = true :=
  childSlice_extend _ 0 5 16 orderNineChildren123_0_5 orderNineChildrenJoin123_5_16

theorem orderNineChildrenCount123 : orderNineWire123.decode.children.length=21 := by decide +kernel

theorem orderNineWindow123_1 : checkSlice remainingWires 123 1 = true := by
  apply remaining_single_of_children 123 (by rw [remaining_count]; decide)
  change childSlice orderNineWire123 0 orderNineWire123.decode.children.length = true
  rw [orderNineChildrenCount123]
  exact orderNineChildrenJoin123_0_21

end Minc
