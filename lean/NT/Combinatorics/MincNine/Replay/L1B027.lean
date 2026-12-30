import NT.Combinatorics.MincNine.Replay.L1B026

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex104 : 104<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire104 : WireNode := remainingWires[104]'orderNineIndex104

theorem orderNineChildren104_0_9 : childSlice orderNineWire104 0 9 = true := by decide +kernel

end Minc
