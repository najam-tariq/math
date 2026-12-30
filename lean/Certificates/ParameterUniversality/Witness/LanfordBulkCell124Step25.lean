import Witness.LanfordBulkCell124Data
import Witness.LanfordBulkCell124Point25
import Witness.LanfordBulkCell124Direction25

namespace FeigenbaumTangency.LanfordGrid.BulkCell124.Step25

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 9).WideGuards 24 := BulkCell124Direction25.testTube_guards

private theorem point_ok : Point.StepCheck 28 (datum.tube 9).coeff (datum.tube 10).coeff :=
  PointReplay.Step25.checkedPoint

private theorem dir_ok : (datum.tube 9).directionErrorAt 24 (datum.v 9) (datum.v 10)≤15026028214992548729378366124939364834562776984300596127911343250 :=
  BulkCell124Direction25.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 9).center (Point.weightedRow (datum.v 9))
      (datum.tube 10).center (Point.weightedRow (datum.v 10)) datum.width
      (((datum.tube 9).error:ℝ)/(unit:ℝ)) (datum.realError 9) (datum.realError 10) L ε η := by
  have hw : datum.width=(((238417:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 9).affineStep_at_fraction_grid (m:=238417) (q:=200000000) (L:=6)
    (v:=datum.v 9) (v':=datum.v 10) (e:=datum.e 9) (e':=datum.e 10)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 9).coeff)
      (r:=(datum.tube 9).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 28 (datum.tube 9).coeff).radius=32673311612647642271786531150290266421050888162555485557 := PointReplay.Step25.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤238417))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell124.Step25
