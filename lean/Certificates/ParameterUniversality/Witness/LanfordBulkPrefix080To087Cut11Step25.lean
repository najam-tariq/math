import Witness.LanfordBulkPrefix080To087Cut11Data
import Witness.LanfordBulkPrefix080To087Cut11Point25
import Witness.LanfordBulkPrefix080To087Cut11Direction25

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.Step25

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 9).WideGuards 24 := BulkPrefix080To087Cut11Direction25.testTube_guards

private theorem point_ok : Point.StepCheck 28 (datum.tube 9).coeff (datum.tube 10).coeff :=
  PointReplay.Step25.checkedPoint

private theorem dir_ok : (datum.tube 9).directionErrorAt 24 (datum.v 9) (datum.v 10)≤158840723598146952848830143646360656081993080803023033937844805820 :=
  BulkPrefix080To087Cut11Direction25.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 9).center (Point.weightedRow (datum.v 9))
      (datum.tube 10).center (Point.weightedRow (datum.v 10)) datum.width
      (((datum.tube 9).error:ℝ)/(unit:ℝ)) (datum.realError 9) (datum.realError 10) L ε η := by
  have hw : datum.width=(((2529115:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 9).affineStep_at_fraction_grid (m:=2529115) (q:=200000000) (L:=6)
    (v:=datum.v 9) (v':=datum.v 10) (e:=datum.e 9) (e':=datum.e 10)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 9).coeff)
      (r:=(datum.tube 9).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 28 (datum.tube 9).coeff).radius=32694879968313539477854634510618559451265883375934094060 := PointReplay.Step25.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤2529115))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11.Step25
