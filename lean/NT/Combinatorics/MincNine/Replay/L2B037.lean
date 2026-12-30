import NT.Combinatorics.MincNine.Replay.L2B036

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildren123_16_5 : childSlice orderNineWire123 16 5 = true := by decide +kernel

end Minc
