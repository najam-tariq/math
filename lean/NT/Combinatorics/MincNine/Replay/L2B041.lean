import NT.Combinatorics.MincNine.Replay.L2B040

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineChildren128_16_5 : childSlice orderNineWire128 16 5 = true := by decide +kernel

end Minc
