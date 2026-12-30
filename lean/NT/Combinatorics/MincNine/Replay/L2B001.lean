import NT.Combinatorics.MincNine.Replay.L2B000

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow8_2 : checkSlice remainingWires 8 2 = true := by decide +kernel

end Minc
