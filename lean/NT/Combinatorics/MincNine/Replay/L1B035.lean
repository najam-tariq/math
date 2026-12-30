import NT.Combinatorics.MincNine.Replay.L1B034

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex120 : 120<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire120 : WireNode := remainingWires[120]'orderNineIndex120

theorem orderNineChildren120_0_8 : childSlice orderNineWire120 0 8 = true := by decide +kernel

end Minc
