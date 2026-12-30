import Witness.LanfordBulkPrefix103To107Cut12Data
import Witness.LanfordBulkPrefix103To107Cut12Point16
import Witness.LanfordBulkPrefix103To107Cut12Direction16

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.Step16

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 0).WideGuards 24 := BulkPrefix103To107Cut12Direction16.testTube_guards

private theorem point_ok : Point.StepCheck 38 (datum.tube 0).coeff (datum.tube 1).coeff :=
  PointReplay.Step16.checkedPoint

private theorem dir_ok : (datum.tube 0).directionErrorAt 24 (datum.v 0) (datum.v 1)≤141807029339029383073091971455534600779137186371654460 :=
  BulkPrefix103To107Cut12Direction16.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 0).center (Point.weightedRow (datum.v 0))
      (datum.tube 1).center (Point.weightedRow (datum.v 1)) datum.width
      (((datum.tube 0).error:ℝ)/(unit:ℝ)) (datum.realError 0) (datum.realError 1) L ε η := by
  have hw : datum.width=(((2500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 0).affineStep_at_fraction_grid (m:=2500000) (q:=200000000) (L:=6)
    (v:=datum.v 0) (v':=datum.v 1) (e:=datum.e 0) (e':=datum.e 1)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 0).coeff)
      (r:=(datum.tube 0).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 38 (datum.tube 0).coeff).radius=29998333441353817751341633993968046279039715644136 := PointReplay.Step16.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤2500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12.Step16
