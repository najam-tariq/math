import Witness.LanfordBulkPrefix034To043Cut10Data
import Witness.LanfordBulkPrefix034To043Cut10Cell035Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell035
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [1311216, 111901060, 27412641, 118905952, 86227830, 180214049, 144234550, 60970893, 118715966, 144032388, 157944677, 166769944, 129754948, 146915242, 57686165, 52015878, 101685588, 15670156, 196025701, 176876240, 36521070, 39345850, 50780340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.shiftResidual datum 10=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 10=FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.v 10 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.shiftResidual datum 10)).weightedSize≤
    (2*bulkGrid)*(datum.e 10-FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.e 10) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.width
    16 10 FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 26 (datum.tube 10).center
      (Point.weightedRow (datum.v 10)) (datum.realError 10) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.datum) (child:=datum) (cut:=10)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell035
