import NT.Combinatorics.MincNine.Replay.L2B015

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow75_3 : checkSlice remainingWires 75 3 = true := by decide +kernel

end Minc
