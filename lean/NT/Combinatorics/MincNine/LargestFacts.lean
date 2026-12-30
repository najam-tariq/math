import NT.Combinatorics.MincNine.FrontierChecks

namespace Minc
set_option maxHeartbeats 0
set_option maxRecDepth 15000

def largeWire : WireNode := pendingWires[127]'(by rw [wire_count.2]; decide)

def largeChildren : List Node := largeWire.decode.children

theorem largeFirst : (largeChildren.take 4).all Node.runFast=true := by decide +kernel
theorem largeMiddle : ((largeChildren.drop 4).take 8).all Node.runFast=true := by decide +kernel
theorem largeLast : (largeChildren.drop 12).all Node.runFast=true := by decide +kernel


end Minc
