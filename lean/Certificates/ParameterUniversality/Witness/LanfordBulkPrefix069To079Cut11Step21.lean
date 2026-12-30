import Witness.LanfordBulkPrefix069To079Cut11Data
import Witness.LanfordBulkPrefix069To079Cut11Point21
import Witness.LanfordBulkPrefix069To079Cut11Direction21

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.Step21

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 5).WideGuards 24 := BulkPrefix069To079Cut11Direction21.testTube_guards

private theorem point_ok : Point.StepCheck 32 (datum.tube 5).coeff (datum.tube 6).coeff :=
  PointReplay.Step21.checkedPoint

private theorem dir_ok : (datum.tube 5).directionErrorAt 24 (datum.v 5) (datum.v 6)≤880966122514538726682818045140079600146695096351820063364110 :=
  BulkPrefix069To079Cut11Direction21.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 5).center (Point.weightedRow (datum.v 5))
      (datum.tube 6).center (Point.weightedRow (datum.v 6)) datum.width
      (((datum.tube 5).error:ℝ)/(unit:ℝ)) (datum.realError 5) (datum.realError 6) L ε η := by
  have hw : datum.width=(((3169768:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 5).affineStep_at_fraction_grid (m:=3169768) (q:=200000000) (L:=6)
    (v:=datum.v 5) (v':=datum.v 6) (e:=datum.e 5) (e':=datum.e 6)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · intro u hu
    have hh := Point.tube_inside_of_check (a:=(datum.tube 5).coeff)
      (r:=(datum.tube 5).error) (by decide +kernel)
    have hU := hh (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hU)).fderiv]
    exact lanfordReturn_derivative_norm_le_six hU
  · have hR : (Point.value 32 (datum.tube 5).coeff).radius=179701616121884274036736357668411227623583366898942284 := PointReplay.Step21.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤3169768))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11.Step21
