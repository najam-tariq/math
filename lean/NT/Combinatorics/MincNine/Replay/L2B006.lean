import NT.Combinatorics.MincNine.Replay.L2B005

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow25_2 : checkSlice remainingWires 25 2 = true := by decide +kernel

end Minc
