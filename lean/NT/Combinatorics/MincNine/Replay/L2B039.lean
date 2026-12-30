import NT.Combinatorics.MincNine.Replay.L2B038

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex128 : 128<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire128 : WireNode := remainingWires[128]'orderNineIndex128

theorem orderNineChildren128_0_5 : childSlice orderNineWire128 0 5 = true := by decide +kernel

end Minc
