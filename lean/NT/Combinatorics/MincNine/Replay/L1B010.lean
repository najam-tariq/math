import NT.Combinatorics.MincNine.Replay.L1B009

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow36_8 : checkSlice remainingWires 36 8 = true := by decide +kernel

end Minc
