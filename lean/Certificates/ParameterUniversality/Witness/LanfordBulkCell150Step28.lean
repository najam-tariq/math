import Witness.LanfordBulkCell150Data
import Witness.LanfordExtendedCrossingDir28
import Witness.LanfordBulkCell150Point28
import Witness.LanfordBulkCell150Direction28

namespace FeigenbaumTangency.LanfordGrid.BulkCell150.Step28

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 12).WideGuards 24 := BulkCell150Direction28.testTube_guards

private theorem point_ok : Point.StepCheck 24 (datum.tube 12).coeff (datum.tube 13).coeff :=
  PointReplay.Step28.checkedPoint

private theorem dir_ok : (datum.tube 12).directionErrorAt 24 (datum.v 12) (datum.v 13)≤7142641659470181102207536769852588974374376207412748585111073192260 :=
  BulkCell150Direction28.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 12).center (Point.weightedRow (datum.v 12))
      (datum.tube 13).center (Point.weightedRow (datum.v 13)) datum.width
      (((datum.tube 12).error:ℝ)/(unit:ℝ)) (datum.realError 12) (datum.realError 13) L ε η := by
  have hw : datum.width=(((9056:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 12).affineStep_at_fraction_grid (m:=9056) (q:=200000000) (L:=6)
    (v:=datum.v 12) (v':=datum.v 13) (e:=datum.e 12) (e':=datum.e 13)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 12).opNorm_le_of_enclosing_grid (T:=ExtendedCrossingDir28.testTube)
      (by decide +kernel) ExtendedCrossingDir28.testTube_guards (by decide) ExtendedCrossingDir28.testTube_columns
  · have hR : (Point.value 24 (datum.tube 12).coeff).radius=21669455099916802862126860467445552279889145376591847741858 := PointReplay.Step28.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤9056))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell150.Step28
