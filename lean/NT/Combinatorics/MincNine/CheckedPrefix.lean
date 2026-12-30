import NT.Combinatorics.MincNine.Frontier

namespace Minc

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- These seven rows form a genuinely reachable prefix containing the
binary extremizer. The kernel verifies every retained completion. -/
theorem extremal_prefix_checked :
    runNamedPrefix [⟨0,1,2⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨2,4,6⟩,⟨2,5,7⟩,⟨3,6,7⟩,⟨4,5,8⟩] = true :=
  by decide +kernel

#print axioms extremal_prefix_checked

end Minc
