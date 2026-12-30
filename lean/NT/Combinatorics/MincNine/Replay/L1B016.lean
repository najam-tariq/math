import NT.Combinatorics.MincNine.Replay.L1B015

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex71 : 71<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire71 : WireNode := remainingWires[71]'orderNineIndex71

theorem orderNineChildren71_0_4 : childSlice orderNineWire71 0 4 = true := by decide +kernel

end Minc
