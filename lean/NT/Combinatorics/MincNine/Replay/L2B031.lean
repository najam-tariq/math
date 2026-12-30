import NT.Combinatorics.MincNine.Replay.L2B030

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex118 : 118<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire118 : WireNode := remainingWires[118]'orderNineIndex118

theorem orderNineChildren118_0_5 : childSlice orderNineWire118 0 5 = true := by decide +kernel

end Minc
