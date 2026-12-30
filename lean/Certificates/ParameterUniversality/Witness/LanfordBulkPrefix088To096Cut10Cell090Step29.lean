import Witness.LanfordBulkPrefix088To096Cut10Cell090Data
import Witness.LanfordBulkOperator010
import Witness.LanfordBulkPrefix088To096Cut10Cell090Point29
import Witness.LanfordBulkPrefix088To096Cut10Cell090Direction29

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell090.Step29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 13).WideGuards 24 := BulkPrefix088To096Cut10Cell090Direction29.testTube_guards

private theorem point_ok : Point.StepCheck 22 (datum.tube 13).coeff (datum.tube 14).coeff :=
  PointReplay.Step29.checkedPoint

private theorem dir_ok : (datum.tube 13).directionErrorAt 24 (datum.v 13) (datum.v 14)≤4226951908660861634982846202738490044083191579911859096053066157061980 :=
  BulkPrefix088To096Cut10Cell090Direction29.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 13).center (Point.weightedRow (datum.v 13))
      (datum.tube 14).center (Point.weightedRow (datum.v 14)) datum.width
      (((datum.tube 13).error:ℝ)/(unit:ℝ)) (datum.realError 13) (datum.realError 14) L ε η := by
  have hw : datum.width=(((298021:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 13).affineStep_at_fraction_grid (m:=298021) (q:=200000000) (L:=6)
    (v:=datum.v 13) (v':=datum.v 14) (e:=datum.e 13) (e':=datum.e 14)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 13).opNorm_le_of_enclosing_grid (T:=BulkOperator010.testTube)
      (by decide +kernel) BulkOperator010.testTube_guards (by decide) BulkOperator010.testTube_columns
  · have hR : (Point.value 22 (datum.tube 13).coeff).radius=237228751883592061648037905266013558022149557862541503713290 := PointReplay.Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤298021))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell090.Step29
