import NT.Combinatorics.MincNine.Replay.L2B001

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow12_2 : checkSlice remainingWires 12 2 = true := by decide +kernel

end Minc
