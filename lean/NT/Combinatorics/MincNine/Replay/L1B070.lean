import NT.Combinatorics.MincNine.Replay.L1B069

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex207 : 207<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire207 : WireNode := remainingWires[207]'orderNineIndex207

theorem orderNineChildren207_0_9 : childSlice orderNineWire207 0 9 = true := by decide +kernel

end Minc
