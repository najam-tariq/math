import NT.Combinatorics.MincNine.Replay.L1B043

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin130_0_21 : childSlice orderNineWire130 0 21 = true :=
  childSlice_extend _ 0 8 13 orderNineChildren130_0_8 orderNineChildren130_8_13

theorem orderNineChildrenCount130 : orderNineWire130.decode.children.length=21 := by decide +kernel

theorem orderNineWindow130_1 : checkSlice remainingWires 130 1 = true := by
  apply remaining_single_of_children 130 (by rw [remaining_count]; decide)
  change childSlice orderNineWire130 0 orderNineWire130.decode.children.length = true
  rw [orderNineChildrenCount130]
  exact orderNineChildrenJoin130_0_21

end Minc
