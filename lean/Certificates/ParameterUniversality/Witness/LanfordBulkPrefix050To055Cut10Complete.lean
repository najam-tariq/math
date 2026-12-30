import Witness.LanfordBulkPrefix050To055Cut10Step16
import Witness.LanfordBulkPrefix050To055Cut10Step17
import Witness.LanfordBulkPrefix050To055Cut10Step18
import Witness.LanfordBulkPrefix050To055Cut10Step19
import Witness.LanfordBulkPrefix050To055Cut10Step20
import Witness.LanfordBulkPrefix050To055Cut10Step21
import Witness.LanfordBulkPrefix050To055Cut10Step22
import Witness.LanfordBulkPrefix050To055Cut10Step23
import Witness.LanfordBulkPrefix050To055Cut10Step24
import Witness.LanfordBulkPrefix050To055Cut10Step25
import Witness.LanfordBulkPrefix050To055Cut10Entry
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10
open Set

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem segment : LanfordShellSegment datum.mid datum.width 16 10
    datum.tube datum.v datum.realError 24 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p g hp hN x hx
    exact analyticEntry.entry g hp hN x hx
  · intro j hj
    interval_cases j
    · exact Step16.affine
    · exact Step17.affine
    · exact Step18.affine
    · exact Step19.affine
    · exact Step20.affine
    · exact Step21.affine
    · exact Step22.affine
    · exact Step23.affine
    · exact Step24.affine
    · exact Step25.affine
  · intro j hj
    interval_cases j
    · exact Step16.checked_guards
    · exact Step17.checked_guards
    · exact Step18.checked_guards
    · exact Step19.checked_guards
    · exact Step20.checked_guards
    · exact Step21.checked_guards
    · exact Step22.checked_guards
    · exact Step23.checked_guards
    · exact Step24.checked_guards
    · exact Step25.checked_guards
  · intro j hj
    interval_cases j <;> decide +kernel

#print axioms segment

end FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10
