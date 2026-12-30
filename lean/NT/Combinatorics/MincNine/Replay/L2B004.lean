import NT.Combinatorics.MincNine.Replay.L2B003

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow19_3 : checkSlice remainingWires 19 3 = true := by decide +kernel

end Minc
