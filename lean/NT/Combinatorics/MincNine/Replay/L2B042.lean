import NT.Combinatorics.MincNine.Replay.L2B041

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin128_5_16 : childSlice orderNineWire128 5 16 = true :=
  childSlice_extend _ 5 11 5 orderNineChildren128_5_11 orderNineChildren128_16_5

theorem orderNineChildrenJoin128_0_21 : childSlice orderNineWire128 0 21 = true :=
  childSlice_extend _ 0 5 16 orderNineChildren128_0_5 orderNineChildrenJoin128_5_16

theorem orderNineChildrenCount128 : orderNineWire128.decode.children.length=21 := by decide +kernel

theorem orderNineWindow128_1 : checkSlice remainingWires 128 1 = true := by
  apply remaining_single_of_children 128 (by rw [remaining_count]; decide)
  change childSlice orderNineWire128 0 orderNineWire128.decode.children.length = true
  rw [orderNineChildrenCount128]
  exact orderNineChildrenJoin128_0_21

end Minc
