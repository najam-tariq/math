import Witness.LanfordBulkPrefix044To049Cut13Data
import Witness.LanfordBulkPrefix044To049Cut13Cell048Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell048
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [102209319, 162434859, 175890962, 5952990, 176367902, 73149222, 188779523, 63368786, 52164131, 196092564, 199791301, 155224260, 139960358, 79778468, 157579808, 117233651, 63507860, 127624024, 85920278, 195440038, 178686130, 111942660, 191089082, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.shiftResidual datum 13=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 13=FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.v 13 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.shiftResidual datum 13)).weightedSize≤
    (2*bulkGrid)*(datum.e 13-FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.e 13) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.width
    16 13 FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 29 (datum.tube 13).center
      (Point.weightedRow (datum.v 13)) (datum.realError 13) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.datum) (child:=datum) (cut:=13)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell048
