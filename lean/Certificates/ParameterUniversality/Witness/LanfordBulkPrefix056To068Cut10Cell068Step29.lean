import Witness.LanfordBulkPrefix056To068Cut10Cell068Data
import Witness.LanfordBulkOperator013
import Witness.LanfordBulkPrefix056To068Cut10Cell068Point29
import Witness.LanfordBulkPrefix056To068Cut10Cell068Direction29

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell068.Step29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 13).WideGuards 24 := BulkPrefix056To068Cut10Cell068Direction29.testTube_guards

private theorem point_ok : Point.StepCheck 22 (datum.tube 13).coeff (datum.tube 14).coeff :=
  PointReplay.Step29.checkedPoint

private theorem dir_ok : (datum.tube 13).directionErrorAt 24 (datum.v 13) (datum.v 14)≤4224044183471144989536814192476441414442362048716240516340145954522530 :=
  BulkPrefix056To068Cut10Cell068Direction29.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 13).center (Point.weightedRow (datum.v 13))
      (datum.tube 14).center (Point.weightedRow (datum.v 14)) datum.width
      (((datum.tube 13).error:ℝ)/(unit:ℝ)) (datum.realError 13) (datum.realError 14) L ε η := by
  have hw : datum.width=(((296095:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 13).affineStep_at_fraction_grid (m:=296095) (q:=200000000) (L:=6)
    (v:=datum.v 13) (v':=datum.v 14) (e:=datum.e 13) (e':=datum.e 14)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 13).opNorm_le_of_enclosing_grid (T:=BulkOperator013.testTube)
      (by decide +kernel) BulkOperator013.testTube_guards (by decide) BulkOperator013.testTube_columns
  · have hR : (Point.value 22 (datum.tube 13).coeff).radius=260129771752290464622580182753335455092975409179314845684957 := PointReplay.Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤296095))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell068.Step29
