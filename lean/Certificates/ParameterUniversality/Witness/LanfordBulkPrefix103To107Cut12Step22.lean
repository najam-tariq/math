import Witness.LanfordBulkPrefix103To107Cut12Data
import Witness.LanfordBulkPrefix103To107Cut12Point22
import Witness.LanfordBulkPrefix103To107Cut12Direction22

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.Step22

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 6).WideGuards 24 := BulkPrefix103To107Cut12Direction22.testTube_guards

private theorem point_ok : Point.StepCheck 30 (datum.tube 6).coeff (datum.tube 7).coeff :=
  PointReplay.Step22.checkedPoint

private theorem dir_ok : (datum.tube 6).directionErrorAt 24 (datum.v 6) (datum.v 7)≤15149072253000640866506824693762484641721123104006122080338860 :=
  BulkPrefix103To107Cut12Direction22.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 6).center (Point.weightedRow (datum.v 6))
      (datum.tube 7).center (Point.weightedRow (datum.v 7)) datum.width
      (((datum.tube 6).error:ℝ)/(unit:ℝ)) (datum.realError 6) (datum.realError 7) L ε η := by
  have hw : datum.width=(((2500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 6).affineStep_at_fraction_grid (m:=2500000) (q:=200000000) (L:=6)
    (v:=datum.v 6) (v':=datum.v 7) (e:=datum.e 6) (e':=datum.e 7)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 6).coeff)
      (r:=(datum.tube 6).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 30 (datum.tube 6).coeff).radius=3478738790695703913392690287325358501026508739426157503 := PointReplay.Step22.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤2500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.Step22
