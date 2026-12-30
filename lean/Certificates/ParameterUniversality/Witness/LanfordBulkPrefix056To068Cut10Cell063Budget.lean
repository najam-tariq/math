import Witness.LanfordBulkPrefix056To068Cut10Data
import Witness.LanfordBulkPrefix056To068Cut10Cell063Data
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell063
open Set
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def residual : Row := [80054312, 49969630, 87821929, 141146720, 192218155, 158004134, 101131990, 25789834, 179645672, 161627424, 174047102, 20509326, 109524516, 138279280, 153575509, 36114225, 148417649, 16810544, 81279759, 163201837, 114710640, 115536568, 199394190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem checkedResidual : FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.shiftResidual datum 10=residual := by
  apply BulkCell.shiftResidual_eq_of_all
  · rw [BulkCell.shiftResidual_length]; decide +kernel
  · decide +kernel

private theorem sameDirection : datum.v 10=FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.v 10 := rfl

private theorem entryBudget : (Ball.exact (FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.shiftResidual datum 10)).weightedSize≤
    (2*bulkGrid)*(datum.e 10-FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.e 10) := by
  rw [checkedResidual]
  decide +kernel

theorem rebasedEntry (hParent : LanfordShellSegment FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.mid FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.width
    16 10 FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.tube FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.v FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum.realError 24) :
    LanfordShellEntry datum.mid datum.width 26 (datum.tube 10).center
      (Point.weightedRow (datum.v 10)) (datum.realError 10) := by
  have hSub := BulkCell.rebase_domain_of_endpoints FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum datum
    (by decide +kernel) (by decide +kernel)
  intro p g hp hN x hx
  exact BulkCell.entry_after_shared_prefix (parent:=FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10.datum) (child:=datum) (cut:=10)
    hParent hSub sameDirection entryBudget g hp hN x hx

#print axioms rebasedEntry

end
end FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell063
