import Witness.LanfordBulkPrefix044To049Cut13Data
import Witness.LanfordBulkPrefix044To049Cut13Point20
import Witness.LanfordBulkPrefix044To049Cut13Direction20

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.Step20

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 4).WideGuards 24 := BulkPrefix044To049Cut13Direction20.testTube_guards

private theorem point_ok : Point.StepCheck 34 (datum.tube 4).coeff (datum.tube 5).coeff :=
  PointReplay.Step20.checkedPoint

private theorem dir_ok : (datum.tube 4).directionErrorAt 24 (datum.v 4) (datum.v 5)≤17196046701262909776453814859605173042493110901384406752670 :=
  BulkPrefix044To049Cut13Direction20.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 4).center (Point.weightedRow (datum.v 4))
      (datum.tube 5).center (Point.weightedRow (datum.v 5)) datum.width
      (((datum.tube 4).error:ℝ)/(unit:ℝ)) (datum.realError 4) (datum.realError 5) L ε η := by
  have hw : datum.width=(((1348761:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 4).affineStep_at_fraction_grid (m:=1348761) (q:=200000000) (L:=6)
    (v:=datum.v 4) (v':=datum.v 5) (e:=datum.e 4) (e':=datum.e 5)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 4).coeff)
      (r:=(datum.tube 4).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 34 (datum.tube 4).coeff).radius=4762253466169042334690991915023010847704970267441031 := PointReplay.Step20.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤1348761))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix044To049Cut13.Step20
