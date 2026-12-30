import NT.Combinatorics.MincNine.Replay.L2B009

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow48_2 : checkSlice remainingWires 48 2 = true := by decide +kernel

end Minc
