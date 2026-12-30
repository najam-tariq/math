import Witness.LanfordBulkPrefix088To096Cut10Cell088Data
import Witness.LanfordBulkOperator002
import Witness.LanfordBulkPrefix088To096Cut10Cell088Point28
import Witness.LanfordBulkPrefix088To096Cut10Cell088Direction28

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell088.Step28

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 12).WideGuards 24 := BulkPrefix088To096Cut10Cell088Direction28.testTube_guards

private theorem point_ok : Point.StepCheck 24 (datum.tube 12).coeff (datum.tube 13).coeff :=
  PointReplay.Step28.checkedPoint

private theorem dir_ok : (datum.tube 12).directionErrorAt 24 (datum.v 12) (datum.v 13)≤249612950353606407874410416651309877884457334774566238929342329530650 :=
  BulkPrefix088To096Cut10Cell088Direction28.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 12).center (Point.weightedRow (datum.v 12))
      (datum.tube 13).center (Point.weightedRow (datum.v 13)) datum.width
      (((datum.tube 12).error:ℝ)/(unit:ℝ)) (datum.realError 12) (datum.realError 13) L ε η := by
  have hw : datum.width=(((381468:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 12).affineStep_at_fraction_grid (m:=381468) (q:=200000000) (L:=6)
    (v:=datum.v 12) (v':=datum.v 13) (e:=datum.e 12) (e':=datum.e 13)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 12).opNorm_le_of_enclosing_grid (T:=BulkOperator002.testTube)
      (by decide +kernel) BulkOperator002.testTube_guards (by decide) BulkOperator002.testTube_columns
  · have hR : (Point.value 24 (datum.tube 12).coeff).radius=22890737518665763801648218131630808048146160239409774659962 := PointReplay.Step28.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤381468))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell088.Step28
