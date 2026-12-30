import Witness.LanfordBulkCell116Data
import Witness.LanfordBulkCell116Point19
import Witness.LanfordBulkCell116Direction19

namespace FeigenbaumTangency.LanfordGrid.BulkCell116.Step19

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 3).WideGuards 24 := BulkCell116Direction19.testTube_guards

private theorem point_ok : Point.StepCheck 34 (datum.tube 3).coeff (datum.tube 4).coeff :=
  PointReplay.Step19.checkedPoint

private theorem dir_ok : (datum.tube 3).directionErrorAt 24 (datum.v 3) (datum.v 4)≤292534122396987637869792458294426132234848222992019019600 :=
  BulkCell116Direction19.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 3).center (Point.weightedRow (datum.v 3))
      (datum.tube 4).center (Point.weightedRow (datum.v 4)) datum.width
      (((datum.tube 3).error:ℝ)/(unit:ℝ)) (datum.realError 3) (datum.realError 4) L ε η := by
  have hw : datum.width=(((500000:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 3).affineStep_at_fraction_grid (m:=500000) (q:=200000000) (L:=6)
    (v:=datum.v 3) (v':=datum.v 4) (e:=datum.e 3) (e':=datum.e 4)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 3).coeff)
      (r:=(datum.tube 3).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 34 (datum.tube 3).coeff).radius=4762253847749766457516344472426941921322873807947136 := PointReplay.Step19.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤500000))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell116.Step19
