import NT.Combinatorics.MincNine.Replay.L2B007

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow32_4 : checkSlice remainingWires 32 4 = true := by decide +kernel

end Minc
