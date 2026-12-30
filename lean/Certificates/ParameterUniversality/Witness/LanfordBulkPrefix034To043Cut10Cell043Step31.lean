import Witness.LanfordBulkPrefix034To043Cut10Cell043Data
import Witness.LanfordBulkPrefix034To043Cut10Cell043Operator31
import Witness.LanfordBulkPrefix034To043Cut10Cell043Point31
import Witness.LanfordBulkPrefix034To043Cut10Cell043Direction31

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell043.Step31

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 15).WideGuards 24 := BulkPrefix034To043Cut10Cell043Direction31.testTube_guards

private theorem point_ok : Point.StepCheck 18 (datum.tube 15).coeff (datum.tube 16).coeff :=
  PointReplay.Step31.checkedPoint

private theorem dir_ok : (datum.tube 15).directionErrorAt 24 (datum.v 15) (datum.v 16)≤1765025850734920587266006441956376521019316007066064097042763102467938880 :=
  BulkPrefix034To043Cut10Cell043Direction31.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 15).center (Point.weightedRow (datum.v 15))
      (datum.tube 16).center (Point.weightedRow (datum.v 16)) datum.width
      (((datum.tube 15).error:ℝ)/(unit:ℝ)) (datum.realError 15) (datum.realError 16) L ε η := by
  have hw : datum.width=(((286377:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 15).affineStep_at_fraction_grid (m:=286377) (q:=200000000) (L:=6)
    (v:=datum.v 15) (v':=datum.v 16) (e:=datum.e 15) (e':=datum.e 16)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 15).opNorm_le_of_enclosing_grid (T:=BulkPrefix034To043Cut10Cell043Operator31.testTube)
      (by decide +kernel) BulkPrefix034To043Cut10Cell043Operator31.testTube_guards (by decide) BulkPrefix034To043Cut10Cell043Operator31.testTube_columns
  · have hR : (Point.value 18 (datum.tube 15).coeff).radius=9936413710554189631007800305284721080495828583800155746580413 := PointReplay.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤286377))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell043.Step31
