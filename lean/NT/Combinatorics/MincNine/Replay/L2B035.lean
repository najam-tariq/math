import NT.Combinatorics.MincNine.Replay.L2B034

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem orderNineIndex123 : 123<remainingWires.length := by
  rw [remaining_count]
  decide

def orderNineWire123 : WireNode := remainingWires[123]'orderNineIndex123

theorem orderNineChildren123_0_5 : childSlice orderNineWire123 0 5 = true := by decide +kernel

end Minc
