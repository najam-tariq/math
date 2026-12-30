import Witness.LanfordBulkPrefix080To087Cut11Data
import Witness.LanfordBulkPrefix080To087Cut11Cell087Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell087
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [95996660, 129416060, 99498840, 2734780, 13239680, 35008980, 197520040, 36130760, 119880700, 158016900, 181002660, 177366200, 41705980, 120875160, 130158360, 64812060, 150013800, 20235300, 128375420, 82740420, 140997300, 111006880, 42635520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.shiftResidual datum 11=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 11=FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.v 11 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.shiftResidual datum 11)).weightedSize≤
    (2*bulkGrid)*(datum.e 11-FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.e 11) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.width
    16 11 FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 27 (datum.tube 11).center
      (Point.weightedRow (datum.v 11)) (datum.realError 11) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.datum) (child:=datum) (cut:=11)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11Cell087
