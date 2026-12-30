import NT.Combinatorics.MincNine.Replay.L1B001

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow14_1 : checkSlice remainingWires 14 1 = true := by decide +kernel

end Minc
