import Witness.LanfordBulkCell116Step16
import Witness.LanfordBulkCell116Step17
import Witness.LanfordBulkCell116Step18
import Witness.LanfordBulkCell116Step19
import Witness.LanfordBulkCell116Step20
import Witness.LanfordBulkCell116Step21
import Witness.LanfordBulkCell116Step22
import Witness.LanfordBulkCell116Step23
import Witness.LanfordBulkCell116Step24
import Witness.LanfordBulkCell116Step25
import Witness.LanfordBulkCell116Step26
import Witness.LanfordBulkCell116Step27
import Witness.LanfordBulkCell116Step28
import Witness.LanfordBulkCell116Step29
import Witness.LanfordBulkCell116Step30
import Witness.LanfordBulkCell116Step31

namespace FeigenbaumTangency.LanfordGrid.BulkCell116
open Set
open scoped Topology

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem replay : WorkingShellReplay datum.mid datum.width datum.tube datum.v datum.realError 24 := by
  have hHigh : datum.right≤lanfordDepth32High := by
    norm_num [BulkCell.right,datum,bulkGrid,lanfordDepth32High]
  have hEntry : BulkEntryCheck datum := by
    exact ⟨by decide +kernel,hHigh,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine datum.checked_replay hEntry ?_ ?_ ?_ (by decide +kernel) ?_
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
    · exact Step26.affine
    · exact Step27.affine
    · exact Step28.affine
    · exact Step29.affine
    · exact Step30.affine
    · exact Step31.affine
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
    · exact Step26.checked_guards
    · exact Step27.checked_guards
    · exact Step28.checked_guards
    · exact Step29.checked_guards
    · exact Step30.checked_guards
    · exact Step31.checked_guards
  · intro j hj
    interval_cases j <;> decide +kernel
  · constructor <;> decide +kernel

theorem interval_eq : Icc (datum.mid-datum.width) (datum.mid+datum.width)=
    Icc ((36393621:ℝ)/10^8) ((36893621:ℝ)/10^8) := by
  rw [datum.mid_sub_width,datum.mid_add_width]
  norm_num [BulkCell.left,BulkCell.right,datum,bulkGrid]

#print axioms replay

end FeigenbaumTangency.LanfordGrid.BulkCell116
