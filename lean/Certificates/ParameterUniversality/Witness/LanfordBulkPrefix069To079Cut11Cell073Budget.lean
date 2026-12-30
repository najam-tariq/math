import Witness.LanfordBulkPrefix069To079Cut11Data
import Witness.LanfordBulkPrefix069To079Cut11Cell073Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell073
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [161328924, 103264128, 101871258, 94106652, 192492924, 36337328, 50577192, 77970734, 78809936, 90533116, 196651262, 128086684, 93290252, 190432134, 115255938, 155939216, 149413470, 186765198, 166703752, 185906856, 47594022, 144673668, 5438494, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
end FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell073
