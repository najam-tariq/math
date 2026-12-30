import Witness.LanfordBulkPrefix100To102Cut12Data
import Witness.LanfordBulkPrefix100To102Cut12Cell102Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12Cell102
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [91000000, 75000000, 104000000, 43000000, 2000000, 192000000, 182000000, 140000000, 141000000, 64000000, 13000000, 13000000, 189000000, 122000000, 77000000, 199000000, 134000000, 92000000, 6000000, 133000000, 155000000, 183000000, 30000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.shiftResidual datum 12=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 12=FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.v 12 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.shiftResidual datum 12)).weightedSize≤
    (2*bulkGrid)*(datum.e 12-FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.e 12) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.width
    16 12 FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 28 (datum.tube 12).center
      (Point.weightedRow (datum.v 12)) (datum.realError 12) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.datum) (child:=datum) (cut:=12)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12Cell102
