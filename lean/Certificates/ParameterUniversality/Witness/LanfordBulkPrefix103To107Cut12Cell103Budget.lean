import Witness.LanfordBulkPrefix103To107Cut12Data
import Witness.LanfordBulkPrefix103To107Cut12Cell103Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell103
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [172000000, 72000000, 158000000, 42000000, 124000000, 112000000, 74000000, 68000000, 36000000, 12000000, 20000000, 68000000, 12000000, 104000000, 140000000, 24000000, 86000000, 176000000, 52000000, 126000000, 118000000, 118000000, 4000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.shiftResidual datum 12=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 12=FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.v 12 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.shiftResidual datum 12)).weightedSize≤
    (2*bulkGrid)*(datum.e 12-FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.e 12) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.width
    16 12 FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 28 (datum.tube 12).center
      (Point.weightedRow (datum.v 12)) (datum.realError 12) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.datum) (child:=datum) (cut:=12)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell103
