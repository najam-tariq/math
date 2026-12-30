import Witness.LanfordBulkPrefix034To043Cut10Cell036Data
import Witness.LanfordBulkOperator070
import Witness.LanfordBulkPrefix034To043Cut10Cell036Point30
import Witness.LanfordBulkPrefix034To043Cut10Cell036Direction30

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell036.Step30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 14).WideGuards 24 := BulkPrefix034To043Cut10Cell036Direction30.testTube_guards

private theorem point_ok : Point.StepCheck 20 (datum.tube 14).coeff (datum.tube 15).coeff :=
  PointReplay.Step30.checkedPoint

private theorem dir_ok : (datum.tube 14).directionErrorAt 24 (datum.v 14) (datum.v 15)≤37347009083050979299924914108209863531862127294653424212730014575387970 :=
  BulkPrefix034To043Cut10Cell036Direction30.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 14).center (Point.weightedRow (datum.v 14))
      (datum.tube 15).center (Point.weightedRow (datum.v 15)) datum.width
      (((datum.tube 14).error:ℝ)/(unit:ℝ)) (datum.realError 14) (datum.realError 15) L ε η := by
  have hw : datum.width=(((120117:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 14).affineStep_at_fraction_grid (m:=120117) (q:=200000000) (L:=6)
    (v:=datum.v 14) (v':=datum.v 15) (e:=datum.e 14) (e':=datum.e 15)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 14).opNorm_le_of_enclosing_grid (T:=BulkOperator070.testTube)
      (by decide +kernel) BulkOperator070.testTube_guards (by decide) BulkOperator070.testTube_columns
  · have hR : (Point.value 20 (datum.tube 14).coeff).radius=2020180846658673625784162306741209832936216271355234089468690 := PointReplay.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤120117))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell036.Step30
