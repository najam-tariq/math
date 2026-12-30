import NT.Combinatorics.MincNine.Replay.L2B022

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex101 : 101<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire101 : WireNode := remainingWires[101]'orderNineIndex101

theorem orderNineChildren101_0_4 : childSlice orderNineWire101 0 4 = true := by decide +kernel

end Minc
