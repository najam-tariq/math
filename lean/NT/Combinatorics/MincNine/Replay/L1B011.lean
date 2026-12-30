import NT.Combinatorics.MincNine.Replay.L1B010

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow50_2 : checkSlice remainingWires 50 2 = true := by decide +kernel

end Minc
