import Witness.LanfordBulkPrefix034To043Cut10Cell039Data
import Witness.LanfordBulkPrefix034To043Cut10Cell039Operator27
import Witness.LanfordBulkPrefix034To043Cut10Cell039Point27
import Witness.LanfordBulkPrefix034To043Cut10Cell039Direction27

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell039.Step27

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 11).WideGuards 24 := BulkPrefix034To043Cut10Cell039Direction27.testTube_guards

private theorem point_ok : Point.StepCheck 24 (datum.tube 11).coeff (datum.tube 12).coeff :=
  PointReplay.Step27.checkedPoint

private theorem dir_ok : (datum.tube 11).directionErrorAt 24 (datum.v 11) (datum.v 12)≤7054475732941247478103468432140137244724635323229638999715975276370 :=
  BulkPrefix034To043Cut10Cell039Direction27.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 11).center (Point.weightedRow (datum.v 11))
      (datum.tube 12).center (Point.weightedRow (datum.v 12)) datum.width
      (((datum.tube 11).error:ℝ)/(unit:ℝ)) (datum.realError 11) (datum.realError 12) L ε η := by
  have hw : datum.width=(((234602:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 11).affineStep_at_fraction_grid (m:=234602) (q:=200000000) (L:=6)
    (v:=datum.v 11) (v':=datum.v 12) (e:=datum.e 11) (e':=datum.e 12)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 11).opNorm_le_of_enclosing_grid (T:=BulkPrefix034To043Cut10Cell039Operator27.testTube)
      (by decide +kernel) BulkPrefix034To043Cut10Cell039Operator27.testTube_guards (by decide) BulkPrefix034To043Cut10Cell039Operator27.testTube_columns
  · have hR : (Point.value 24 (datum.tube 11).coeff).radius=24502525339683624692488478080333421198424016474919871482469 := PointReplay.Step27.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤234602))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix034To043Cut10Cell039.Step27
