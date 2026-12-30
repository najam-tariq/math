import Witness.LanfordBulkCell150Data
import Witness.LanfordExtendedCrossingDir29
import Witness.LanfordBulkCell150Point29
import Witness.LanfordBulkCell150Direction29

namespace FeigenbaumTangency.LanfordGrid.BulkCell150.Step29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 13).WideGuards 24 := BulkCell150Direction29.testTube_guards

private theorem point_ok : Point.StepCheck 22 (datum.tube 13).coeff (datum.tube 14).coeff :=
  PointReplay.Step29.checkedPoint

private theorem dir_ok : (datum.tube 13).directionErrorAt 24 (datum.v 13) (datum.v 14)≤160160642580896284145431930599786618326986362061624252316837246553540 :=
  BulkCell150Direction29.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 13).center (Point.weightedRow (datum.v 13))
      (datum.tube 14).center (Point.weightedRow (datum.v 14)) datum.width
      (((datum.tube 13).error:ℝ)/(unit:ℝ)) (datum.realError 13) (datum.realError 14) L ε η := by
  have hw : datum.width=(((9056:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 13).affineStep_at_fraction_grid (m:=9056) (q:=200000000) (L:=6)
    (v:=datum.v 13) (v':=datum.v 14) (e:=datum.e 13) (e':=datum.e 14)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 13).opNorm_le_of_enclosing_grid (T:=ExtendedCrossingDir29.testTube)
      (by decide +kernel) ExtendedCrossingDir29.testTube_guards (by decide) ExtendedCrossingDir29.testTube_columns
  · have hR : (Point.value 22 (datum.tube 13).coeff).radius=187521791784576187592035142235173462699659700984626862910747 := PointReplay.Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤9056))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell150.Step29
