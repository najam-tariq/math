import Witness.LanfordBulkPrefix050To055Cut10Cell054Data
import Witness.LanfordBulkOperator014
import Witness.LanfordBulkPrefix050To055Cut10Cell054Point29
import Witness.LanfordBulkPrefix050To055Cut10Cell054Direction29

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10Cell054.Step29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 13).WideGuards 24 := BulkPrefix050To055Cut10Cell054Direction29.testTube_guards

private theorem point_ok : Point.StepCheck 22 (datum.tube 13).coeff (datum.tube 14).coeff :=
  PointReplay.Step29.checkedPoint

private theorem dir_ok : (datum.tube 13).directionErrorAt 24 (datum.v 13) (datum.v 14)≤2974235221626425949873060782604593398503707208281371583518627995501420 :=
  BulkPrefix050To055Cut10Cell054Direction29.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 13).center (Point.weightedRow (datum.v 13))
      (datum.tube 14).center (Point.weightedRow (datum.v 14)) datum.width
      (((datum.tube 13).error:ℝ)/(unit:ℝ)) (datum.realError 13) (datum.realError 14) L ε η := by
  have hw : datum.width=(((208363:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 13).affineStep_at_fraction_grid (m:=208363) (q:=200000000) (L:=6)
    (v:=datum.v 13) (v':=datum.v 14) (e:=datum.e 13) (e':=datum.e 14)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 13).opNorm_le_of_enclosing_grid (T:=BulkOperator014.testTube)
      (by decide +kernel) BulkOperator014.testTube_guards (by decide) BulkOperator014.testTube_columns
  · have hR : (Point.value 22 (datum.tube 13).coeff).radius=273973879714445210501440619933517124835083999182369200791220 := PointReplay.Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤208363))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix050To055Cut10Cell054.Step29
