import NT.Combinatorics.MincNine.Replay.L1B006

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildrenJoin18_4_19 : childSlice orderNineWire18 4 19 = true :=
  childSlice_extend _ 4 9 10 orderNineChildren18_4_9 orderNineChildren18_13_10

theorem orderNineChildrenJoin18_0_23 : childSlice orderNineWire18 0 23 = true :=
  childSlice_extend _ 0 4 19 orderNineChildren18_0_4 orderNineChildrenJoin18_4_19

theorem orderNineChildrenCount18 : orderNineWire18.decode.children.length=23 := by decide +kernel

theorem orderNineWindow18_1 : checkSlice remainingWires 18 1 = true := by
  apply remaining_single_of_children 18 (by rw [remaining_count]; decide)
  change childSlice orderNineWire18 0 orderNineWire18.decode.children.length = true
  rw [orderNineChildrenCount18]
  exact orderNineChildrenJoin18_0_23

end Minc
