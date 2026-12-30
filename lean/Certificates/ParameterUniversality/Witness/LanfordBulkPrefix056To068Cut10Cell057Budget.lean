import Witness.LanfordBulkPrefix056To068Cut10Data
import Witness.LanfordBulkPrefix056To068Cut10Cell057Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell057
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [92078600, 46007750, 75314325, 31116000, 147643375, 73203950, 136390750, 73976450, 9286600, 105047200, 80709350, 93946550, 46297300, 57934000, 147975825, 26408125, 26755325, 167833200, 21907075, 55289225, 52142000, 191085400, 182925750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.shiftResidual datum 10=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 10=FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.v 10 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.shiftResidual datum 10)).weightedSize≤
    (2*bulkGrid)*(datum.e 10-FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.e 10) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.width
    16 10 FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 26 (datum.tube 10).center
      (Point.weightedRow (datum.v 10)) (datum.realError 10) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum) (child:=datum) (cut:=10)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell057
