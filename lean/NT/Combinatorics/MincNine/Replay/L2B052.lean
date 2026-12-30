import NT.Combinatorics.MincNine.Replay.L2B051

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex151 : 151<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire151 : WireNode := remainingWires[151]'orderNineIndex151

theorem orderNineChildren151_0_7 : childSlice orderNineWire151 0 7 = true := by decide +kernel

end Minc
