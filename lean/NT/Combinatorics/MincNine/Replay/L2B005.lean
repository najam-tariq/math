import NT.Combinatorics.MincNine.Replay.L2B004

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow22_3 : checkSlice remainingWires 22 3 = true := by decide +kernel

end Minc
