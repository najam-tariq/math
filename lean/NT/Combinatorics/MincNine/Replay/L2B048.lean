import NT.Combinatorics.MincNine.Replay.L2B047

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex142 : 142<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire142 : WireNode := remainingWires[142]'orderNineIndex142

theorem orderNineChildren142_0_7 : childSlice orderNineWire142 0 7 = true := by decide +kernel

end Minc
