import Witness.LanfordBulkPrefix080To087Cut11Data
import Witness.LanfordBulkPrefix080To087Cut11Cell080Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell080
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [186701053, 158721823, 83147222, 98741999, 153720544, 36477109, 157968682, 135817458, 127375935, 45658145, 133853353, 111153710, 81760959, 110429478, 42868038, 82023623, 14675290, 62401865, 170946911, 132370161, 101993965, 14011304, 132711616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.shiftResidual datum 11=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 11=FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.v 11 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.shiftResidual datum 11)).weightedSize≤
    (2*bulkGrid)*(datum.e 11-FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.e 11) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.width
    16 11 FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 27 (datum.tube 11).center
      (Point.weightedRow (datum.v 11)) (datum.realError 11) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum) (child:=datum) (cut:=11)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell080
