import NT.Combinatorics.MincNine.Replay.L2B002

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow15_1 : checkSlice remainingWires 15 1 = true := by decide +kernel

end Minc
