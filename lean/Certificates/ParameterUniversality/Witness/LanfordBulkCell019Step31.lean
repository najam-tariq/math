import Witness.LanfordBulkCell019Data
import Witness.LanfordBulkOperator170
import Witness.LanfordBulkCell019Point31
import Witness.LanfordBulkCell019Direction31

namespace FeigenbaumTangency.LanfordGrid.BulkCell019.Step31

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 15).WideGuards 24 := BulkCell019Direction31.testTube_guards

private theorem point_ok : Point.StepCheck 18 (datum.tube 15).coeff (datum.tube 16).coeff :=
  PointReplay.Step31.checkedPoint

private theorem dir_ok : (datum.tube 15).directionErrorAt 24 (datum.v 15) (datum.v 16)≤89332306025334437810988403635890288774363008075286032993775334597110570 :=
  BulkCell019Direction31.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 15).center (Point.weightedRow (datum.v 15))
      (datum.tube 16).center (Point.weightedRow (datum.v 16)) datum.width
      (((datum.tube 15).error:ℝ)/(unit:ℝ)) (datum.realError 15) (datum.realError 16) L ε η := by
  have hw : datum.width=(((10821:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 15).affineStep_at_fraction_grid (m:=10821) (q:=200000000) (L:=6)
    (v:=datum.v 15) (v':=datum.v 16) (e:=datum.e 15) (e':=datum.e 16)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 15).opNorm_le_of_enclosing_grid (T:=BulkOperator170.testTube)
      (by decide +kernel) BulkOperator170.testTube_guards (by decide) BulkOperator170.testTube_columns
  · have hR : (Point.value 18 (datum.tube 15).coeff).radius=17874418858628802192654868993677447952331236981308667928478065 := PointReplay.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤10821))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell019.Step31
