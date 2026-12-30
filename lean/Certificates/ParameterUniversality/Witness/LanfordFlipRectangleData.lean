import Witness.LanfordRealIntervalReadout
import Witness.LanfordBulkPrefix050To055Cut10Cell053Data
import Witness.LanfordBulkPrefix050To055Cut10Cell054Data
import Witness.LanfordBulkPrefix050To055Cut10Cell055Data
import Witness.LanfordBulkPrefix056To068Cut10Cell056Data
import Witness.LanfordBulkPrefix056To068Cut10Cell057Data
import Witness.LanfordBulkPrefix056To068Cut10Cell058Data
import Witness.LanfordBulkPrefix056To068Cut10Cell059Data
import Witness.LanfordBulkPrefix056To068Cut10Cell060Data
import Witness.LanfordBulkPrefix056To068Cut10Cell061Data

namespace FeigenbaumTangency.LanfordFlipBox

noncomputable section

open LanfordGrid LanfordInterval

def box (x y : ℚ) : LanfordInterval := ((embed x).1,(embed y).2)

def sub (a b : LanfordInterval) : LanfordInterval := a+b.neg

def mag (a : LanfordInterval) : ℚ := (a.absUpper:ℚ)/(lanfordIntervalScale:ℚ)

def widen (a : LanfordInterval) (e : ℚ) : LanfordInterval :=
  a+box (-e) e

def cell : Fin 9 → BulkCell := ![
  BulkPrefix050To055Cut10Cell053.datum,
  BulkPrefix050To055Cut10Cell054.datum,
  BulkPrefix050To055Cut10Cell055.datum,
  BulkPrefix056To068Cut10Cell056.datum,
  BulkPrefix056To068Cut10Cell057.datum,
  BulkPrefix056To068Cut10Cell058.datum,
  BulkPrefix056To068Cut10Cell059.datum,
  BulkPrefix056To068Cut10Cell060.datum,
  BulkPrefix056To068Cut10Cell061.datum]

def nominalCoefficients (d : BulkCell) (s : LanfordInterval) : List LanfordInterval :=
  let shift := sub s (embed d.midRat)
  let a := d.points.getD 16 []
  let v := d.directions.getD 16 []
  (List.range (max a.length v.length)).map fun i =>
    embed ((a.getD i 0:ℚ)/(unit:ℚ)) + shift.mul (embed ((v.getD i 0:ℚ)/(unit:ℚ)))

def returnError (d : BulkCell) : ℚ := (d.e 16:ℚ)/(unit:ℚ)

def jetBox (c : List LanfordInterval) (e : ℚ) (x : LanfordInterval) :
    LanfordInterval × LanfordInterval :=
  let x2 := x.mul x
  let z := (embed (2/5)).mul (sub x2 (embed 1))
  let P := hornerBox c z
  let mx := mag x
  let val := widen (sub (embed 1) (x2.mul P.1)) ((2/5)*mx^2*e)
  let dx := ((embed (-2)).mul x).mul P.1
  let dz := (((embed (-4/5)).mul x2).mul x).mul P.2
  let slope := widen (dx+dz) ((4/5)*(mx+mx^3)*e)
  (val,slope)

def doubleBox (d : BulkCell) (s x : LanfordInterval) :
    LanfordInterval × LanfordInterval :=
  let c := nominalCoefficients d s
  let e := returnError d
  let y := jetBox c e x
  let r := jetBox c e y.1
  (sub r.1 x,y.2.mul r.2)

def ampBox (d : BulkCell) : LanfordInterval :=
  box (max (14/100) ((d.lo:ℚ)/(bulkGrid:ℚ)))
      (min (16/100) ((d.hi:ℚ)/(bulkGrid:ℚ)))

def commonLeft : ℚ := -182/1000
def commonRight : ℚ := -151/1000

def facesChecked (d : BulkCell) : Prop :=
  let s := ampBox d
  let xl := embed commonLeft
  let xr := embed commonRight
  let x := box commonLeft commonRight
  0 < (doubleBox d s xl).1.1 ∧
  (doubleBox d s xr).1.2 < 0 ∧
  (doubleBox d s x).2.2 < lanfordIntervalScale

instance (d : BulkCell) : Decidable (facesChecked d) := by unfold facesChecked; infer_instance

def leftEnd : ℚ := 14/100
def rightEnd : ℚ := 16/100
def leftRootLower : ℚ := -1718/10000
def leftRootUpper : ℚ := -1697/10000
def rightRootLower : ℚ := -163/1000
def rightRootUpper : ℚ := -1616/10000

def endFacesChecked (d : BulkCell) (s l r : ℚ) : Prop :=
  0 < (doubleBox d (embed s) (embed l)).1.1 ∧
  (doubleBox d (embed s) (embed r)).1.2 < 0

instance (d : BulkCell) (s l r : ℚ) : Decidable (endFacesChecked d s l r) := by
  unfold endFacesChecked
  infer_instance

/- Fixed-grid replay of the spatial face signs and the slope bound for
each of the nine boxes. This is the finite arithmetic obligation. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem checked_bulk_faces (i : Fin 9) : facesChecked (cell i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem checked_left_endpoint :
    endFacesChecked (cell 0) leftEnd leftRootLower leftRootUpper ∧
    (doubleBox (cell 0) (embed leftEnd) (box leftRootLower leftRootUpper)).2.2 <
      -lanfordIntervalScale := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem checked_right_endpoint :
    endFacesChecked (cell 8) rightEnd rightRootLower rightRootUpper ∧
    -lanfordIntervalScale <
      (doubleBox (cell 8) (embed rightEnd) (box rightRootLower rightRootUpper)).2.1 := by
  decide +kernel

#print axioms checked_bulk_faces
#print axioms checked_left_endpoint
#print axioms checked_right_endpoint
end
end FeigenbaumTangency.LanfordFlipBox
