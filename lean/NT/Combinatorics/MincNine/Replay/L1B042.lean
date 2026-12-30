import NT.Combinatorics.MincNine.Replay.L1B041

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex130 : 130<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire130 : WireNode := remainingWires[130]'orderNineIndex130

theorem orderNineChildren130_0_8 : childSlice orderNineWire130 0 8 = true := by decide +kernel

end Minc
