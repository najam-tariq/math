import NT.Combinatorics.MincNine.Replay.L1B061

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildren180_4_9 : childSlice orderNineWire180 4 9 = true := by decide +kernel

end Minc
