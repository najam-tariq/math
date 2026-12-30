import Witness.LanfordBulkPrefix069To079Cut11Data
import Witness.LanfordBulkPrefix069To079Cut11Cell070Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell070
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [130167242, 53084224, 49727639, 133800266, 61329242, 133074824, 143411836, 39472597, 183168888, 191207578, 45323021, 6733322, 25334066, 41286297, 5814579, 72615128, 130073885, 188023909, 15698316, 175074748, 167806601, 73120294, 1343677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.shiftResidual datum 11=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 11=FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.v 11 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.shiftResidual datum 11)).weightedSize≤
    (2*bulkGrid)*(datum.e 11-FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.e 11) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.width
    16 11 FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 27 (datum.tube 11).center
      (Point.weightedRow (datum.v 11)) (datum.realError 11) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.datum) (child:=datum) (cut:=11)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell070
