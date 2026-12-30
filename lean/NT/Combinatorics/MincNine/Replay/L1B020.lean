import NT.Combinatorics.MincNine.Replay.L1B019

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow80_2 : checkSlice remainingWires 80 2 = true := by decide +kernel

end Minc
