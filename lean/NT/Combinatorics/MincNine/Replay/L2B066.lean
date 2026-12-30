import NT.Combinatorics.MincNine.Replay.L2B065

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow200_2 : checkSlice remainingWires 200 2 = true := by decide +kernel

end Minc
