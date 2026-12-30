import NT.Combinatorics.MincNine.Replay.L1B025

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow102_2 : checkSlice remainingWires 102 2 = true := by decide +kernel

end Minc
