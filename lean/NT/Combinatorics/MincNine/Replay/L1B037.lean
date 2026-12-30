import NT.Combinatorics.MincNine.Replay.L1B036

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin120_0_21 : childSlice orderNineWire120 0 21 = true :=
  childSlice_extend _ 0 8 13 orderNineChildren120_0_8 orderNineChildren120_8_13

theorem orderNineChildrenCount120 : orderNineWire120.decode.children.length=21 := by decide +kernel

theorem orderNineWindow120_1 : checkSlice remainingWires 120 1 = true := by
  apply remaining_single_of_children 120 (by rw [remaining_count]; decide)
  change childSlice orderNineWire120 0 orderNineWire120.decode.children.length = true
  rw [orderNineChildrenCount120]
  exact orderNineChildrenJoin120_0_21

end Minc
