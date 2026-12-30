import Witness.LanfordBulkPrefix044To049Cut13Cell044Data
import Witness.LanfordBulkOperator068
import Witness.LanfordBulkPrefix044To049Cut13Cell044Point30
import Witness.LanfordBulkPrefix044To049Cut13Cell044Direction30

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell044.Step30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 14).WideGuards 24 := BulkPrefix044To049Cut13Cell044Direction30.testTube_guards

private theorem point_ok : Point.StepCheck 20 (datum.tube 14).coeff (datum.tube 15).coeff :=
  PointReplay.Step30.checkedPoint

private theorem dir_ok : (datum.tube 14).directionErrorAt 24 (datum.v 14) (datum.v 15)≤60247506836499266734673643860975772786907626702863881344055195406908460 :=
  BulkPrefix044To049Cut13Cell044Direction30.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 14).center (Point.weightedRow (datum.v 14))
      (datum.tube 15).center (Point.weightedRow (datum.v 15)) datum.width
      (((datum.tube 14).error:ℝ)/(unit:ℝ)) (datum.realError 14) (datum.realError 15) L ε η := by
  have hw : datum.width=(((178985:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 14).affineStep_at_fraction_grid (m:=178985) (q:=200000000) (L:=6)
    (v:=datum.v 14) (v':=datum.v 15) (e:=datum.e 14) (e':=datum.e 15)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 14).opNorm_le_of_enclosing_grid (T:=BulkOperator068.testTube)
      (by decide +kernel) BulkOperator068.testTube_guards (by decide) BulkOperator068.testTube_columns
  · have hR : (Point.value 20 (datum.tube 14).coeff).radius=1857212441548814916846329717695499500992085439685298037478343 := PointReplay.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤178985))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13Cell044.Step30
