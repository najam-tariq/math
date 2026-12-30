import Witness.LanfordBulkCell135Data
import Witness.LanfordBulkOperator017
import Witness.LanfordBulkCell135Point30
import Witness.LanfordBulkCell135Direction30

namespace FeigenbaumTangency.LanfordGrid.BulkCell135.Step30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 14).WideGuards 24 := BulkCell135Direction30.testTube_guards

private theorem point_ok : Point.StepCheck 20 (datum.tube 14).coeff (datum.tube 15).coeff :=
  PointReplay.Step30.checkedPoint

private theorem dir_ok : (datum.tube 14).directionErrorAt 24 (datum.v 14) (datum.v 15)≤24600599388727089034955822539905183494307534783657468404631615538816270 :=
  BulkCell135Direction30.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 14).center (Point.weightedRow (datum.v 14))
      (datum.tube 15).center (Point.weightedRow (datum.v 15)) datum.width
      (((datum.tube 14).error:ℝ)/(unit:ℝ)) (datum.realError 14) (datum.realError 15) L ε η := by
  have hw : datum.width=(((86732:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 14).affineStep_at_fraction_grid (m:=86732) (q:=200000000) (L:=6)
    (v:=datum.v 14) (v':=datum.v 15) (e:=datum.e 14) (e':=datum.e 15)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 14).opNorm_le_of_enclosing_grid (T:=BulkOperator017.testTube)
      (by decide +kernel) BulkOperator017.testTube_guards (by decide) BulkOperator017.testTube_columns
  · have hR : (Point.value 20 (datum.tube 14).coeff).radius=372814028545720445469610633522724056680025010155966206980460 := PointReplay.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤86732))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell135.Step30
