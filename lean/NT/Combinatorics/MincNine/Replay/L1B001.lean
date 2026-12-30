import NT.Combinatorics.MincNine.Replay.L1B000

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow10_2 : checkSlice remainingWires 10 2 = true := by decide +kernel

end Minc
