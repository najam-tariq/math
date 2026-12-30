import NT.Combinatorics.MincNine.Replay.L1B060

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex180 : 180<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire180 : WireNode := remainingWires[180]'orderNineIndex180

theorem orderNineChildren180_0_4 : childSlice orderNineWire180 0 4 = true := by decide +kernel

end Minc
