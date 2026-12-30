import NT.Combinatorics.MincNine.Replay.L1B003

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex18 : 18<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire18 : WireNode := remainingWires[18]'orderNineIndex18

theorem orderNineChildren18_0_4 : childSlice orderNineWire18 0 4 = true := by decide +kernel

end Minc
