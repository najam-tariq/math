import Witness.LanfordBulkPrefix088To096Cut10Cell095Data
import Witness.LanfordBulkPrefix088To096Cut10Cell095Point26
import Witness.LanfordBulkPrefix088To096Cut10Cell095Direction26

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell095.Step26

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 10).WideGuards 24 := BulkPrefix088To096Cut10Cell095Direction26.testTube_guards

private theorem point_ok : Point.StepCheck 26 (datum.tube 10).coeff (datum.tube 11).coeff :=
  PointReplay.Step26.checkedPoint

private theorem dir_ok : (datum.tube 10).directionErrorAt 24 (datum.v 10) (datum.v 11)≤537305680793222088963058152898495143893028588671716249652058542810 :=
  BulkPrefix088To096Cut10Cell095Direction26.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 10).center (Point.weightedRow (datum.v 10))
      (datum.tube 11).center (Point.weightedRow (datum.v 11)) datum.width
      (((datum.tube 10).error:ℝ)/(unit:ℝ)) (datum.realError 10) (datum.realError 11) L ε η := by
  have hw : datum.width=(((390625:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 10).affineStep_at_fraction_grid (m:=390625) (q:=200000000) (L:=6)
    (v:=datum.v 10) (v':=datum.v 11) (e:=datum.e 10) (e':=datum.e 11)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 10).coeff)
      (r:=(datum.tube 10).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 26 (datum.tube 10).coeff).radius=923419151416021008903418839193223723161449148753651692815 := PointReplay.Step26.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤390625))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix088To096Cut10Cell095.Step26
