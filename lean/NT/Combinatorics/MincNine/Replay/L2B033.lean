import NT.Combinatorics.MincNine.Replay.L2B032

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin118_0_19 : childSlice orderNineWire118 0 19 = true :=
  childSlice_extend _ 0 5 14 orderNineChildren118_0_5 orderNineChildren118_5_14

theorem orderNineChildrenCount118 : orderNineWire118.decode.children.length=19 := by decide +kernel

theorem orderNineWindow118_1 : checkSlice remainingWires 118 1 = true := by
  apply remaining_single_of_children 118 (by rw [remaining_count]; decide)
  change childSlice orderNineWire118 0 orderNineWire118.decode.children.length = true
  rw [orderNineChildrenCount118]
  exact orderNineChildrenJoin118_0_19

end Minc
