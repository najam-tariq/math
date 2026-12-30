import Witness.LanfordBulkPrefix023To033Cut10Data
import Witness.LanfordBulkPrefix023To033Cut10Cell023Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10Cell023
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [8859962, 11505006, 46073432, 2877321, 171329870, 41211461, 14433714, 57457418, 6961238, 72717883, 82615265, 152615060, 180953194, 174881637, 21925506, 74242440, 29034800, 180311157, 42676739, 28501153, 159216985, 153931219, 44941195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.shiftResidual datum 10=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 10=FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.v 10 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.shiftResidual datum 10)).weightedSize≤
    (2*bulkGrid)*(datum.e 10-FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.e 10) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.width
    16 10 FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 26 (datum.tube 10).center
      (Point.weightedRow (datum.v 10)) (datum.realError 10) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10.datum) (child:=datum) (cut:=10)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10Cell023
