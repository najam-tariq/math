import Witness.LanfordBulkPrefix056To068Cut10Cell060Data
import Witness.LanfordBulkPrefix056To068Cut10Cell060Point26
import Witness.LanfordBulkPrefix056To068Cut10Cell060Direction26

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell060.Step26

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 10).WideGuards 24 := BulkPrefix056To068Cut10Cell060Direction26.testTube_guards

private theorem point_ok : Point.StepCheck 26 (datum.tube 10).coeff (datum.tube 11).coeff :=
  PointReplay.Step26.checkedPoint

private theorem dir_ok : (datum.tube 10).directionErrorAt 24 (datum.v 10) (datum.v 11)≤274917651517431415935705959007894861570554670974328429887273965690 :=
  BulkPrefix056To068Cut10Cell060Direction26.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 10).center (Point.weightedRow (datum.v 10))
      (datum.tube 11).center (Point.weightedRow (datum.v 11)) datum.width
      (((datum.tube 10).error:ℝ)/(unit:ℝ)) (datum.realError 10) (datum.realError 11) L ε η := by
  have hw : datum.width=(((198708:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 10).affineStep_at_fraction_grid (m:=198708) (q:=200000000) (L:=6)
    (v:=datum.v 10) (v':=datum.v 11) (e:=datum.e 10) (e':=datum.e 11)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 10).coeff)
      (r:=(datum.tube 10).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 26 (datum.tube 10).coeff).radius=924891901964261443630175272258838700540436224450016029945 := PointReplay.Step26.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤198708))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix056To068Cut10Cell060.Step26
