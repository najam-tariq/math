import NT.Combinatorics.MincNine.Replay.BatchTools

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow4_4 : checkSlice remainingWires 4 4 = true := by decide +kernel

end Minc
