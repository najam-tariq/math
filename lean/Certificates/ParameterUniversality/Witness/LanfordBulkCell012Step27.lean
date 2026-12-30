import Witness.LanfordBulkCell012Data
import Witness.LanfordBulkCell012Point27
import Witness.LanfordBulkCell012Direction27

namespace FeigenbaumTangency.LanfordGrid.BulkCell012.Step27

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 11).WideGuards 24 := BulkCell012Direction27.testTube_guards

private theorem point_ok : Point.StepCheck 24 (datum.tube 11).coeff (datum.tube 12).coeff :=
  PointReplay.Step27.checkedPoint

private theorem dir_ok : (datum.tube 11).directionErrorAt 24 (datum.v 11) (datum.v 12)≤181633121578297908027648126818051985759157225057053536511240660720 :=
  BulkCell012Direction27.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 11).center (Point.weightedRow (datum.v 11))
      (datum.tube 12).center (Point.weightedRow (datum.v 12)) datum.width
      (((datum.tube 11).error:ℝ)/(unit:ℝ)) (datum.realError 11) (datum.realError 12) L ε η := by
  have hw : datum.width=(((4540:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 11).affineStep_at_fraction_grid (m:=4540) (q:=200000000) (L:=6)
    (v:=datum.v 11) (v':=datum.v 12) (e:=datum.e 11) (e':=datum.e 12)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 11).coeff)
      (r:=(datum.tube 11).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 24 (datum.tube 11).coeff).radius=24529340888986602153036115591016501962431494426616087076163 := PointReplay.Step27.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤4540))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell012.Step27
