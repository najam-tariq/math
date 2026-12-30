import NT.Combinatorics.MincNine.Replay.L1B002

namespace Minc

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem orderNineWindow16_2 : checkSlice remainingWires 16 2 = true := by decide +kernel

end Minc
