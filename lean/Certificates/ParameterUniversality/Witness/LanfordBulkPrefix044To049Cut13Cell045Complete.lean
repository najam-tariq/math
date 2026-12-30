import Witness.LanfordBulkPrefix044To049Cut13Cell045Step29
import Witness.LanfordBulkPrefix044To049Cut13Cell045Step30
import Witness.LanfordBulkPrefix044To049Cut13Cell045Step31
import Witness.LanfordBulkPrefix044To049Cut13Complete
import Witness.LanfordBulkPrefix044To049Cut13Cell045Budget
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell045
open Set

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem segment : LanfordShellSegment datum.mid datum.width 29 3
    (fun j => datum.tube (13+j)) (fun j => datum.v (13+j)) (fun j => datum.realError (13+j)) 24 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p g hp hN x hx
    exact rebasedEntry FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.segment g hp hN x hx
  · intro j hj
    interval_cases j
    · exact Step29.affine
    · exact Step30.affine
    · exact Step31.affine
  · intro j hj
    interval_cases j
    · exact Step29.checked_guards
    · exact Step30.checked_guards
    · exact Step31.checked_guards
  · intro j hj
    interval_cases j <;> decide +kernel

#print axioms segment

theorem reference : LanfordShellReference (Icc ((11693133:ℝ)/10^8) ((11916864:ℝ)/10^8)) := by
  have hlo : datum.left=(11693133:ℝ)/10^8 := by norm_num [BulkCell.left,datum,bulkGrid]
  have hhi : datum.right=(11916864:ℝ)/10^8 := by norm_num [BulkCell.right,datum,bulkGrid]
  rw [←hlo,←hhi,←BulkCell.mid_sub_width,←BulkCell.mid_add_width]
  intro p g hp hN
  exact lanford_shell_reference_of_segments (cut:=13)
    (s:=FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.mid) (T:=FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.width)
    (s':=datum.mid) (T':=datum.width)
    (by decide)
    (BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum datum (by decide +kernel) (by decide +kernel))
    (by rw [BulkCell.mid_sub_width,hlo]; norm_num)
    (by rw [BulkCell.mid_add_width,hhi]; norm_num [lanfordDepth32High])
    FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.segment segment
    (datum.terminal_size_of_grid (by decide +kernel) (by decide +kernel))
    (by constructor <;> decide +kernel) g hp hN

#print axioms reference

end FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell045
