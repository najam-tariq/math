import Witness.LanfordBulkPrefix069To079Cut11Cell069Step27
import Witness.LanfordBulkPrefix069To079Cut11Cell069Step28
import Witness.LanfordBulkPrefix069To079Cut11Cell069Step29
import Witness.LanfordBulkPrefix069To079Cut11Cell069Step30
import Witness.LanfordBulkPrefix069To079Cut11Cell069Step31
import Witness.LanfordBulkPrefix069To079Cut11Complete
import Witness.LanfordBulkPrefix069To079Cut11Cell069Budget
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell069
open Set

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem segment : LanfordShellSegment datum.mid datum.width 27 5
    (fun j => datum.tube (11+j)) (fun j => datum.v (11+j)) (fun j => datum.realError (11+j)) 24 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p g hp hN x hx
    exact rebasedEntry FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.segment g hp hN x hx
  · intro j hj
    interval_cases j
    · exact Step27.affine
    · exact Step28.affine
    · exact Step29.affine
    · exact Step30.affine
    · exact Step31.affine
  · intro j hj
    interval_cases j
    · exact Step27.checked_guards
    · exact Step28.checked_guards
    · exact Step29.checked_guards
    · exact Step30.checked_guards
    · exact Step31.checked_guards
  · intro j hj
    interval_cases j <;> decide +kernel

#print axioms segment

theorem reference : LanfordShellReference (Icc ((17997243:ℝ)/10^8) ((18367361:ℝ)/10^8)) := by
  have hlo : datum.left=(17997243:ℝ)/10^8 := by norm_num [BulkCell.left,datum,bulkGrid]
  have hhi : datum.right=(18367361:ℝ)/10^8 := by norm_num [BulkCell.right,datum,bulkGrid]
  rw [←hlo,←hhi,←BulkCell.mid_sub_width,←BulkCell.mid_add_width]
  intro p g hp hN
  exact lanford_shell_reference_of_segments (cut:=11)
    (s:=FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.mid) (T:=FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.width)
    (s':=datum.mid) (T':=datum.width)
    (by decide)
    (BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum datum (by decide +kernel) (by decide +kernel))
    (by rw [BulkCell.mid_sub_width,hlo]; norm_num)
    (by rw [BulkCell.mid_add_width,hhi]; norm_num [lanfordDepth32High])
    FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.segment segment
    (datum.terminal_size_of_grid (by decide +kernel) (by decide +kernel))
    (by constructor <;> decide +kernel) g hp hN

#print axioms reference

end FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell069
