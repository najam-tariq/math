import Witness.LanfordBulkCell128Data
import Witness.LanfordBulkCell128Point23
import Witness.LanfordBulkCell128Direction23

namespace FeigenbaumTangency.LanfordGrid.BulkCell128.Step23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 7).WideGuards 24 := BulkCell128Direction23.testTube_guards

private theorem point_ok : Point.StepCheck 30 (datum.tube 7).coeff (datum.tube 8).coeff :=
  PointReplay.Step23.checkedPoint

private theorem dir_ok : (datum.tube 7).directionErrorAt 24 (datum.v 7) (datum.v 8)≤19295520709159286252474745502855370910403926504813328844477110 :=
  BulkCell128Direction23.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 7).center (Point.weightedRow (datum.v 7))
      (datum.tube 8).center (Point.weightedRow (datum.v 8)) datum.width
      (((datum.tube 7).error:ℝ)/(unit:ℝ)) (datum.realError 7) (datum.realError 8) L ε η := by
  have hw : datum.width=(((145516:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 7).affineStep_at_fraction_grid (m:=145516) (q:=200000000) (L:=6)
    (v:=datum.v 7) (v':=datum.v 8) (e:=datum.e 7) (e':=datum.e 8)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 7).coeff)
      (r:=(datum.tube 7).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 30 (datum.tube 7).coeff).radius=3478527864549033597746803201674772804835573261342205171 := PointReplay.Step23.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤145516))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell128.Step23
