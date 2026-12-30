import NT.Combinatorics.MincNine.Replay.L2B053

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin151_0_19 : childSlice orderNineWire151 0 19 = true :=
  childSlice_extend _ 0 7 12 orderNineChildren151_0_7 orderNineChildren151_7_12

theorem orderNineChildrenCount151 : orderNineWire151.decode.children.length=19 := by decide +kernel

theorem orderNineWindow151_1 : checkSlice remainingWires 151 1 = true := by
  apply remaining_single_of_children 151 (by rw [remaining_count]; decide)
  change childSlice orderNineWire151 0 orderNineWire151.decode.children.length = true
  rw [orderNineChildrenCount151]
  exact orderNineChildrenJoin151_0_19

end Minc
