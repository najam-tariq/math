import Witness.LanfordBulkPrefix100To102Cut12Data
import Witness.LanfordBulkPrefix100To102Cut12Point22
import Witness.LanfordBulkPrefix100To102Cut12Direction22

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.Step22

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 6).WideGuards 24 := BulkPrefix100To102Cut12Direction22.testTube_guards

private theorem point_ok : Point.StepCheck 30 (datum.tube 6).coeff (datum.tube 7).coeff :=
  PointReplay.Step22.checkedPoint

private theorem dir_ok : (datum.tube 6).directionErrorAt 24 (datum.v 6) (datum.v 7)≤9090516045768201123770188543856003332088951886296033097806680 :=
  BulkPrefix100To102Cut12Direction22.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 6).center (Point.weightedRow (datum.v 6))
      (datum.tube 7).center (Point.weightedRow (datum.v 7)) datum.width
      (((datum.tube 6).error:ℝ)/(unit:ℝ)) (datum.realError 6) (datum.realError 7) L ε η := by
  have hw : datum.width=(((1500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 6).affineStep_at_fraction_grid (m:=1500000) (q:=200000000) (L:=6)
    (v:=datum.v 6) (v':=datum.v 7) (e:=datum.e 6) (e':=datum.e 7)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 6).coeff)
      (r:=(datum.tube 6).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 30 (datum.tube 6).coeff).radius=3478741504164119893217096203654287790402643482787191804 := PointReplay.Step22.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤1500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12.Step22
