import Witness.LanfordBulkPrefix069To079Cut11Cell071Data
import Witness.LanfordBulkOperator056
import Witness.LanfordBulkPrefix069To079Cut11Cell071Point30
import Witness.LanfordBulkPrefix069To079Cut11Cell071Direction30

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell071.Step30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 14).WideGuards 24 := BulkPrefix069To079Cut11Cell071Direction30.testTube_guards

private theorem point_ok : Point.StepCheck 20 (datum.tube 14).coeff (datum.tube 15).coeff :=
  PointReplay.Step30.checkedPoint

private theorem dir_ok : (datum.tube 14).directionErrorAt 24 (datum.v 14) (datum.v 15)≤88548871638366241141914953333260371244469958155403778273095426918543340 :=
  BulkPrefix069To079Cut11Cell071Direction30.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 14).center (Point.weightedRow (datum.v 14))
      (datum.tube 15).center (Point.weightedRow (datum.v 15)) datum.width
      (((datum.tube 14).error:ℝ)/(unit:ℝ)) (datum.realError 14) (datum.realError 15) L ε η := by
  have hw : datum.width=(((289153:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 14).affineStep_at_fraction_grid (m:=289153) (q:=200000000) (L:=6)
    (v:=datum.v 14) (v':=datum.v 15) (e:=datum.e 14) (e':=datum.e 15)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 14).opNorm_le_of_enclosing_grid (T:=BulkOperator056.testTube)
      (by decide +kernel) BulkOperator056.testTube_guards (by decide) BulkOperator056.testTube_columns
  · have hR : (Point.value 20 (datum.tube 14).coeff).radius=1262574447696727108302859162041146436932732967430859246617016 := PointReplay.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤289153))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix069To079Cut11Cell071.Step30
