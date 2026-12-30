import Witness.LanfordBulkPrefix088To096Cut10Cell088Data
import Witness.LanfordBulkOperator047
import Witness.LanfordBulkPrefix088To096Cut10Cell088Point30
import Witness.LanfordBulkPrefix088To096Cut10Cell088Direction30

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell088.Step30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 14).WideGuards 24 := BulkPrefix088To096Cut10Cell088Direction30.testTube_guards

private theorem point_ok : Point.StepCheck 20 (datum.tube 14).coeff (datum.tube 15).coeff :=
  PointReplay.Step30.checkedPoint

private theorem dir_ok : (datum.tube 14).directionErrorAt 24 (datum.v 14) (datum.v 15)≤112753778692815337696078299929725732358811404202889326287135701389564890 :=
  BulkPrefix088To096Cut10Cell088Direction30.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 14).center (Point.weightedRow (datum.v 14))
      (datum.tube 15).center (Point.weightedRow (datum.v 15)) datum.width
      (((datum.tube 14).error:ℝ)/(unit:ℝ)) (datum.realError 14) (datum.realError 15) L ε η := by
  have hw : datum.width=(((381468:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 14).affineStep_at_fraction_grid (m:=381468) (q:=200000000) (L:=6)
    (v:=datum.v 14) (v':=datum.v 15) (e:=datum.e 14) (e':=datum.e 15)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 14).opNorm_le_of_enclosing_grid (T:=BulkOperator047.testTube)
      (by decide +kernel) BulkOperator047.testTube_guards (by decide) BulkOperator047.testTube_columns
  · have hR : (Point.value 20 (datum.tube 14).coeff).radius=953440333542089429072237952938927803732199983136290291073185 := PointReplay.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤381468))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell088.Step30
