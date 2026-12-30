import Witness.LanfordBulkPrefix103To107Cut12Data
import Witness.LanfordBulkPrefix103To107Cut12Cell104Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell104
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [86000000, 36000000, 179000000, 121000000, 62000000, 56000000, 137000000, 134000000, 118000000, 106000000, 10000000, 134000000, 106000000, 152000000, 70000000, 112000000, 43000000, 88000000, 126000000, 63000000, 59000000, 59000000, 2000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell104
