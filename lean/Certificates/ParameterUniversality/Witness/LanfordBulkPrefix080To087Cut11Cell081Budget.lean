import Witness.LanfordBulkPrefix080To087Cut11Data
import Witness.LanfordBulkPrefix080To087Cut11Cell081Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell081
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [5949076, 54957916, 67827224, 44836508, 73995648, 180480628, 151405544, 45155336, 156205020, 112722340, 176980676, 79795320, 194084828, 82809176, 195700696, 28043516, 11072680, 175072580, 124677212, 122666212, 61085780, 139569568, 150947072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
end FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell081
