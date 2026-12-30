import NT.Combinatorics.MincNine.Replay.L1B047

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin137_0_30 : childSlice orderNineWire137 0 30 = true :=
  childSlice_extend _ 0 11 19 orderNineChildren137_0_11 orderNineChildren137_11_19

theorem orderNineChildrenCount137 : orderNineWire137.decode.children.length=30 := by decide +kernel

theorem orderNineWindow137_1 : checkSlice remainingWires 137 1 = true := by
  apply remaining_single_of_children 137 (by rw [remaining_count]; decide)
  change childSlice orderNineWire137 0 orderNineWire137.decode.children.length = true
  rw [orderNineChildrenCount137]
  exact orderNineChildrenJoin137_0_30

end Minc
