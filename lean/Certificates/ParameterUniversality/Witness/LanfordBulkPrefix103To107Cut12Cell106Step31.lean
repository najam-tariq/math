import Witness.LanfordBulkPrefix103To107Cut12Cell106Data
import Witness.LanfordBulkPrefix103To107Cut12Cell106Operator31
import Witness.LanfordBulkPrefix103To107Cut12Cell106Point31
import Witness.LanfordBulkPrefix103To107Cut12Cell106Direction31

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell106.Step31

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 15).WideGuards 24 := BulkPrefix103To107Cut12Cell106Direction31.testTube_guards

private theorem point_ok : Point.StepCheck 18 (datum.tube 15).coeff (datum.tube 16).coeff :=
  PointReplay.Step31.checkedPoint

private theorem dir_ok : (datum.tube 15).directionErrorAt 24 (datum.v 15) (datum.v 16)≤2561380468302718845176714785525639167854471159480656813042888729047151370 :=
  BulkPrefix103To107Cut12Cell106Direction31.direction_budget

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
  · exact (datum.tube 15).opNorm_le_of_enclosing_grid (T:=BulkPrefix103To107Cut12Cell106Operator31.testTube)
      (by decide +kernel) BulkPrefix103To107Cut12Cell106Operator31.testTube_guards (by decide) BulkPrefix103To107Cut12Cell106Operator31.testTube_columns
  · have hR : (Point.value 18 (datum.tube 15).coeff).radius=47663617060029212532029365910514735997053173303342050652308 := PointReplay.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12Cell106.Step31
