import Witness.FlipChordCells

namespace FeigenbaumTangency.LanfordFlipBox
open LanfordGrid LanfordInterval
noncomputable section

def directionCell (d : BulkCell) : BulkCell :=
  { d with points := d.directions, directions := [], lo := 0, hi := 0 }

def hornerSecond : List LanfordInterval → LanfordInterval → LanfordInterval
  | [], _ => 0
  | _::as, z => (embed 2).mul (hornerBox as z).2 + z.mul (hornerSecond as z)

def curvatureBox (c : List LanfordInterval) (e : ℚ) (X : LanfordInterval) : LanfordInterval :=
  let X2 := X.mul X
  let Z := (embed (2/5)).mul (sub X2 (embed 1))
  let P := hornerBox c Z
  let P2 := hornerSecond c Z
  let m := mag X
  widen ((embed (-2)).mul P.1 + ((embed (-4)).mul X2).mul P.2 +
    ((embed (-16/25)).mul (X2.mul X2)).mul P2) ((4/5+4*m^2+48/25*m^4)*e)

def variationBox (d : BulkCell) (X : LanfordInterval) : LanfordInterval × LanfordInterval :=
  let X2 := X.mul X
  let Z := (embed (2/5)).mul (sub X2 (embed 1))
  let P := hornerBox (nominalCoefficients (directionCell d) (embed 0)) Z
  let m := mag X
  let v := max (1/10) (mag Z)
  let e := d.chordError 16
  let val := widen (X2.mul P.1).neg (m^2*v*e)
  let dx := ((embed (-2)).mul X).mul P.1
  let dz := (((embed (-4/5)).mul X2).mul X).mul P.2
  let slope := widen (dx+dz) ((2*m*v+(4/5)*m^3)*e)
  (val,slope)

/-- For H at x and y=H(x), enclose the linear functional in the
coefficient chord which gives the multiplier derivative at a flip. -/
def contactBox (d : BulkCell) (S X : LanfordInterval) : LanfordInterval :=
  let c := nominalCoefficients d S
  let e := returnError d
  let h := jetBox c e X
  let Y := h.1
  let A := h.2
  let B := (jetBox c e Y).2
  let C := curvatureBox c e X
  let D := curvatureBox c e Y
  let U := variationBox d X
  let V := variationBox d Y
  let Rp := V.1 + B.mul U.1
  let Rpx := B.mul U.2 + A.mul (V.2 + D.mul U.1)
  let Rxx := C.mul B + D.mul (A.mul A)
  Rpx + ((embed (1/2)).mul Rp).mul Rxx

def contactCheck (d : BulkCell) : Prop :=
  let X := box commonLeft commonRight
  let S := ampBox d
  let Y := (jetBox (nominalCoefficients d S) (returnError d) X).1
  mag X<1 ∧ mag Y<1 ∧ lanfordIntervalScale < 10*(contactBox d S X).1

instance (d : BulkCell) : Decidable (contactCheck d) := by unfold contactCheck; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked_contact_boxes (i : Fin 9) : contactCheck (cell i) := by
  fin_cases i <;> decide +kernel

#print axioms checked_contact_boxes
end
end FeigenbaumTangency.LanfordFlipBox
