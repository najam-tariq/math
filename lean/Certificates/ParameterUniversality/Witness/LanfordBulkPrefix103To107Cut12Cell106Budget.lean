import Witness.LanfordBulkPrefix103To107Cut12Data
import Witness.LanfordBulkPrefix103To107Cut12Cell106Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell106
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [114000000, 164000000, 21000000, 79000000, 138000000, 144000000, 63000000, 66000000, 82000000, 94000000, 190000000, 66000000, 94000000, 48000000, 130000000, 88000000, 157000000, 112000000, 74000000, 137000000, 141000000, 141000000, 198000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell106
