import Witness.LanfordBulkPrefix034To043Cut10Data
import Witness.LanfordBulkPrefix034To043Cut10Point17
import Witness.LanfordBulkPrefix034To043Cut10Direction17

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.Step17

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 1).WideGuards 24 := BulkPrefix034To043Cut10Direction17.testTube_guards

private theorem point_ok : Point.StepCheck 36 (datum.tube 1).coeff (datum.tube 2).coeff :=
  PointReplay.Step17.checkedPoint

private theorem dir_ok : (datum.tube 1).directionErrorAt 24 (datum.v 1) (datum.v 2)≤2202785764927485897521752163273375299779837117343935070 :=
  BulkPrefix034To043Cut10Direction17.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 1).center (Point.weightedRow (datum.v 1))
      (datum.tube 2).center (Point.weightedRow (datum.v 2)) datum.width
      (((datum.tube 1).error:ℝ)/(unit:ℝ)) (datum.realError 1) (datum.realError 2) L ε η := by
  have hw : datum.width=(((1787779:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 1).affineStep_at_fraction_grid (m:=1787779) (q:=200000000) (L:=6)
    (v:=datum.v 1) (v':=datum.v 2) (e:=datum.e 1) (e':=datum.e 2)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 1).coeff)
      (r:=(datum.tube 1).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 36 (datum.tube 1).coeff).radius=372615588953313141528672358179840736599419533493897 := PointReplay.Step17.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤1787779))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10.Step17
