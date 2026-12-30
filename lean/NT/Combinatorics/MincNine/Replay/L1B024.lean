import NT.Combinatorics.MincNine.Replay.L1B023

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow96_1 : checkSlice remainingWires 96 1 = true := by decide +kernel

end Minc
