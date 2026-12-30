import NT.Combinatorics.MincNine.Replay.L1B045

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex137 : 137<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire137 : WireNode := remainingWires[137]'orderNineIndex137

theorem orderNineChildren137_0_11 : childSlice orderNineWire137 0 11 = true := by decide +kernel

end Minc
