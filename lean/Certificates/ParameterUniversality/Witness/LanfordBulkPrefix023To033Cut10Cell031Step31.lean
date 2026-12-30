import Witness.LanfordBulkPrefix023To033Cut10Cell031Data
import Witness.LanfordBulkOperator168
import Witness.LanfordBulkPrefix023To033Cut10Cell031Point31
import Witness.LanfordBulkPrefix023To033Cut10Cell031Direction31

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10Cell031.Step31

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_guards : (datum.tube 15).WideGuards 24 := BulkPrefix023To033Cut10Cell031Direction31.testTube_guards

private theorem point_ok : Point.StepCheck 18 (datum.tube 15).coeff (datum.tube 16).coeff :=
  PointReplay.Step31.checkedPoint

private theorem dir_ok : (datum.tube 15).directionErrorAt 24 (datum.v 15) (datum.v 16)≤495842012837048709935948430877175076929355921236746822189880439128315400 :=
  BulkPrefix023To033Cut10Cell031Direction31.direction_budget

theorem affine :
    ∃ L ε η, LanfordAffineStep (datum.tube 15).center (Point.weightedRow (datum.v 15))
      (datum.tube 16).center (Point.weightedRow (datum.v 16)) datum.width
      (((datum.tube 15).error:ℝ)/(unit:ℝ)) (datum.realError 15) (datum.realError 16) L ε η := by
  have hw : datum.width=(((78721:ℤ):ℝ)/((200000000:ℤ):ℝ)) := by
    norm_num [BulkCell.width,datum,bulkGrid]
  rw [hw]
  refine ⟨_,_,_,(datum.tube 15).affineStep_at_fraction_grid (m:=78721) (q:=200000000) (L:=6)
    (v:=datum.v 15) (v':=datum.v 16) (e:=datum.e 15) (e':=datum.e 16)
    (by decide) (by decide) (by decide) checked_guards ?_ point_ok (by decide +kernel) ?_⟩
  · exact (datum.tube 15).opNorm_le_of_enclosing_grid (T:=BulkOperator168.testTube)
      (by decide +kernel) BulkOperator168.testTube_guards (by decide) BulkOperator168.testTube_columns
  · have hR : (Point.value 18 (datum.tube 15).coeff).radius=15933582652440213263505844924055216418122131656092654993610966 := PointReplay.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (200000000:ℤ)*_≤_) (mul_le_mul_of_nonneg_left dir_ok (by decide : (0:ℤ)≤78721))).trans
      (by decide +kernel)

end FeigenbaumTangency.LanfordGrid.BulkPrefix023To033Cut10Cell031.Step31
