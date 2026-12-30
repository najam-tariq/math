import NT.Combinatorics.MincNine.Replay.L2B066

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex204 : 204<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire204 : WireNode := remainingWires[204]'orderNineIndex204

theorem orderNineChildren204_0_4 : childSlice orderNineWire204 0 4 = true := by decide +kernel

end Minc
