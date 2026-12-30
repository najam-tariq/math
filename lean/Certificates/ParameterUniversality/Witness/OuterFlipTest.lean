import Witness.LanfordFlipRectangleData

namespace FeigenbaumTangency.LanfordFlipBox
open LanfordGrid LanfordInterval
noncomputable section

/-- The trial interval in one replay, the two spatial faces, and
the sign test on the entire intervening strip. -/
def outerTest (d : BulkCell) (repel : Bool) (a b l r : ℚ) : Prop :=
  let S := box a b
  let X := box l r
  let Y := (jetBox (nominalCoefficients d S) (returnError d) X).1
  let M := (doubleBox d S X).2
  (d.lo:ℚ)/(bulkGrid:ℚ) ≤ a ∧ b ≤ (d.hi:ℚ)/(bulkGrid:ℚ) ∧
  -1/5≤l ∧ l<r ∧ r<0 ∧
  mag (embed l)<1 ∧ mag (embed r)<1 ∧ mag X<1 ∧
  mag (jetBox (nominalCoefficients d S) (returnError d) (embed l)).1<1 ∧
  mag (jetBox (nominalCoefficients d S) (returnError d) (embed r)).1<1 ∧
  0<Y.1 ∧ mag Y<1 ∧
  0<(doubleBox d S (embed l)).1.1 ∧ (doubleBox d S (embed r)).1.2<0 ∧
  (if repel then M.2 < -lanfordIntervalScale else -lanfordIntervalScale < M.1)

instance (d : BulkCell) (repel : Bool) (a b l r : ℚ) :
    Decidable (outerTest d repel a b l r) := by
  unfold outerTest
  dsimp only
  infer_instance

end
end FeigenbaumTangency.LanfordFlipBox
