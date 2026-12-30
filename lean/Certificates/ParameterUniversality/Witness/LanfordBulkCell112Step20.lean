import Witness.LanfordBulkCell112Data
import Witness.LanfordBulkCell112Point20
import Witness.LanfordBulkCell112Direction20

namespace FeigenbaumTangency.LanfordGrid.BulkCell112.Step20

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 4).WideGuards 24 := BulkCell112Direction20.testTube_guards

private theorem point_ok : Point.StepCheck 34 (datum.tube 4).coeff (datum.tube 5).coeff :=
  PointReplay.Step20.checkedPoint

private theorem dir_ok : (datum.tube 4).directionErrorAt 24 (datum.v 4) (datum.v 5)≤6377126090024744697748472113406714923516775301582656605880 :=
  BulkCell112Direction20.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 4).center (Point.weightedRow (datum.v 4))
      (datum.tube 5).center (Point.weightedRow (datum.v 5)) datum.width
      (((datum.tube 4).error:ℝ)/(unit:ℝ)) (datum.realError 4) (datum.realError 5) L ε η := by
  have hw : datum.width=(((500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 4).affineStep_at_fraction_grid (m:=500000) (q:=200000000) (L:=6)
    (v:=datum.v 4) (v':=datum.v 5) (e:=datum.e 4) (e':=datum.e 5)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 4).coeff)
      (r:=(datum.tube 4).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 34 (datum.tube 4).coeff).radius=4762251493021816948476021570116452781136369204477776 := PointReplay.Step20.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell112.Step20
