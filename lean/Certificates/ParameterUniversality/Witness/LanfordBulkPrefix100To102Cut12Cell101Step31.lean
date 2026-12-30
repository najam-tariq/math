import Witness.LanfordBulkPrefix100To102Cut12Cell101Data
import Witness.LanfordBulkPrefix100To102Cut12Cell101Operator31
import Witness.LanfordBulkPrefix100To102Cut12Cell101Point31
import Witness.LanfordBulkPrefix100To102Cut12Cell101Direction31

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12Cell101.Step31

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 15).WideGuards 24 := BulkPrefix100To102Cut12Cell101Direction31.testTube_guards

private theorem point_ok : Point.StepCheck 18 (datum.tube 15).coeff (datum.tube 16).coeff :=
  PointReplay.Step31.checkedPoint

private theorem dir_ok : (datum.tube 15).directionErrorAt 24 (datum.v 15) (datum.v 16)≤2564670124557081282133438677231088264538624888799182224709225054605771860 :=
  BulkPrefix100To102Cut12Cell101Direction31.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 15).center (Point.weightedRow (datum.v 15))
      (datum.tube 16).center (Point.weightedRow (datum.v 16)) datum.width
      (((datum.tube 15).error:ℝ)/(unit:ℝ)) (datum.realError 15) (datum.realError 16) L ε η := by
  have hw : datum.width=(((500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 15).affineStep_at_fraction_grid (m:=500000) (q:=200000000) (L:=6)
    (v:=datum.v 15) (v':=datum.v 16) (e:=datum.e 15) (e':=datum.e 16)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 15).opNorm_le_of_enclosing_grid (T:=BulkPrefix100To102Cut12Cell101Operator31.testTube)
      (by decide +kernel) BulkPrefix100To102Cut12Cell101Operator31.testTube_guards (by decide) BulkPrefix100To102Cut12Cell101Operator31.testTube_columns
  · have hR : (Point.value 18 (datum.tube 15).coeff).radius=95114890416243527818401752180587371795636793061060969700958 := PointReplay.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12Cell101.Step31
