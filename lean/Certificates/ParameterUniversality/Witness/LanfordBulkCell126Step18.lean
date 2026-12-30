import Witness.LanfordBulkCell126Data
import Witness.LanfordBulkCell126Point18
import Witness.LanfordBulkCell126Direction18

namespace FeigenbaumTangency.LanfordGrid.BulkCell126.Step18

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 2).WideGuards 24 := BulkCell126Direction18.testTube_guards

private theorem point_ok : Point.StepCheck 36 (datum.tube 2).coeff (datum.tube 3).coeff :=
  PointReplay.Step18.checkedPoint

private theorem dir_ok : (datum.tube 2).directionErrorAt 24 (datum.v 2) (datum.v 3)≤5015750722892682285861538752944060274271226559841897320 :=
  BulkCell126Direction18.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 2).center (Point.weightedRow (datum.v 2))
      (datum.tube 3).center (Point.weightedRow (datum.v 3)) datum.width
      (((datum.tube 2).error:ℝ)/(unit:ℝ)) (datum.realError 2) (datum.realError 3) L ε η := by
  have hw : datum.width=(((186262:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 2).affineStep_at_fraction_grid (m:=186262) (q:=200000000) (L:=6)
    (v:=datum.v 2) (v':=datum.v 3) (e:=datum.e 2) (e':=datum.e 3)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 2).coeff)
      (r:=(datum.tube 2).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 36 (datum.tube 2).coeff).radius=372615575034533672388418018805048322352530950069086 := PointReplay.Step18.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤186262))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell126.Step18
