import Witness.LanfordBulkPrefix050To055Cut10Data
import Witness.LanfordBulkPrefix050To055Cut10Cell050Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10Cell050
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [56994816, 142625522, 170830986, 131949142, 148636278, 165460242, 60961786, 145863298, 178746524, 124914976, 7958406, 26187906, 198133500, 77182604, 73739888, 8939316, 102120556, 23982748, 14762, 38986688, 23696, 180996844, 70299916, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.shiftResidual datum 10=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 10=FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.v 10 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.shiftResidual datum 10)).weightedSize≤
    (2*bulkGrid)*(datum.e 10-FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.e 10) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.width
    16 10 FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 26 (datum.tube 10).center
      (Point.weightedRow (datum.v 10)) (datum.realError 10) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10.datum) (child:=datum) (cut:=10)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10Cell050
