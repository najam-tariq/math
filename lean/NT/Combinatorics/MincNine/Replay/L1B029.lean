import NT.Combinatorics.MincNine.Replay.L1B028

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin104_0_19 : childSlice orderNineWire104 0 19 = true :=
  childSlice_extend _ 0 9 10 orderNineChildren104_0_9 orderNineChildren104_9_10

theorem orderNineChildrenCount104 : orderNineWire104.decode.children.length=19 := by decide +kernel

theorem orderNineWindow104_1 : checkSlice remainingWires 104 1 = true := by
  apply remaining_single_of_children 104 (by rw [remaining_count]; decide)
  change childSlice orderNineWire104 0 orderNineWire104.decode.children.length = true
  rw [orderNineChildrenCount104]
  exact orderNineChildrenJoin104_0_19

end Minc
