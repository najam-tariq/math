import Witness.LanfordBulkCell130Data
import Witness.LanfordBulkCell130Point24
import Witness.LanfordBulkCell130Direction24

namespace FeigenbaumTangency.LanfordGrid.BulkCell130.Step24

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 8).WideGuards 24 := BulkCell130Direction24.testTube_guards

private theorem point_ok : Point.StepCheck 28 (datum.tube 8).coeff (datum.tube 9).coeff :=
  PointReplay.Step24.checkedPoint

private theorem dir_ok : (datum.tube 8).directionErrorAt 24 (datum.v 8) (datum.v 9)≤329467839333478024512324991903851153496364790010316068184047630 :=
  BulkCell130Direction24.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 8).center (Point.weightedRow (datum.v 8))
      (datum.tube 9).center (Point.weightedRow (datum.v 9)) datum.width
      (((datum.tube 8).error:ℝ)/(unit:ℝ)) (datum.realError 8) (datum.realError 9) L ε η := by
  have hw : datum.width=(((113684:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 8).affineStep_at_fraction_grid (m:=113684) (q:=200000000) (L:=6)
    (v:=datum.v 8) (v':=datum.v 9) (e:=datum.e 8) (e':=datum.e 9)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 8).coeff)
      (r:=(datum.tube 8).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 28 (datum.tube 8).coeff).radius=32712641284071843573887037806030359764099460251194287854 := PointReplay.Step24.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤113684))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkCell130.Step24
