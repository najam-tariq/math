import NT.Combinatorics.MincNine.Replay.L2B010

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow52_2 : checkSlice remainingWires 52 2 = true := by decide +kernel

end Minc
