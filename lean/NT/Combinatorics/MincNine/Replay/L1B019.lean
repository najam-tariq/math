import NT.Combinatorics.MincNine.Replay.L1B018

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin71_4_19 : childSlice orderNineWire71 4 19 = true :=
  childSlice_extend _ 4 9 10 orderNineChildren71_4_9 orderNineChildren71_13_10

theorem orderNineChildrenJoin71_0_23 : childSlice orderNineWire71 0 23 = true :=
  childSlice_extend _ 0 4 19 orderNineChildren71_0_4 orderNineChildrenJoin71_4_19

theorem orderNineChildrenCount71 : orderNineWire71.decode.children.length=23 := by decide +kernel

theorem orderNineWindow71_1 : checkSlice remainingWires 71 1 = true := by
  apply remaining_single_of_children 71 (by rw [remaining_count]; decide)
  change childSlice orderNineWire71 0 orderNineWire71.decode.children.length = true
  rw [orderNineChildrenCount71]
  exact orderNineChildrenJoin71_0_23

end Minc
