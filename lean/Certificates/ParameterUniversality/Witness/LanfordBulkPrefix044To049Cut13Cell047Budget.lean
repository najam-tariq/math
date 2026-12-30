import Witness.LanfordBulkPrefix044To049Cut13Data
import Witness.LanfordBulkPrefix044To049Cut13Cell047Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell047
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [77053094, 176045134, 60663412, 20245740, 84671852, 162410172, 100171198, 155963636, 196196606, 69851464, 51147026, 160062760, 36894908, 125217768, 1740608, 133668126, 158956360, 148941424, 190796828, 163142588, 184755380, 77621160, 38998532, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
end FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell047
