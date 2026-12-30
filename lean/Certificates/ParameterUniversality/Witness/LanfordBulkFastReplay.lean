import Witness.LanfordBulkGridGlue
import Witness.LanfordFastGridLemmas

namespace FeigenbaumTangency.LanfordGrid

/-- These arithmetic shortcuts compute the same rounded balls. All
truncation errors and input radii are unchanged. -/
def Ball.compFast (k : ℕ) (a z : Ball) : Ball :=
  (z.hornerFast k a.center).inflate a.radius

def Ball.innerFast (k : ℕ) (a z : Ball) (K : ℤ) : Ball :=
  (z.hornerFast k (derivativeRow a.center)).inflate (K*a.radius)

theorem Ball.compFast_eq (k : ℕ) (a z : Ball) : a.compFast k z=a.compUncertain k z := by
  simp only [compFast,compUncertain,hornerFast_eq]

theorem Ball.innerFast_eq (k : ℕ) (a z : Ball) (K : ℤ) :
    a.innerFast k z K=a.innerDerivativeUncertain k z K := by
  simp only [innerFast,innerDerivativeUncertain,hornerFast_eq]

def ForwardGridTube.squareValueFast (t : ForwardGridTube) (k : ℕ) (x : Ball) : Ball :=
  (Ball.exact [unit]).add ((x.mulFast k (t.input.compFast k (argBallAt k x))).scale k (-1) 1)

def ForwardGridTube.middleFast (t : ForwardGridTube) (k : ℕ) : Ball :=
  t.squareValueFast k (t.firstAt k)

def ForwardGridTube.secondFast (t : ForwardGridTube) (k : ℕ) : Ball :=
  (t.middleFast k).mulFast k (t.middleFast k)

def ForwardGridTube.squareTangentFast (t : ForwardGridTube) (k : ℕ) (v : Row)
    (x dx : Ball) (K : ℤ) : Ball :=
  let z := argBallAt k x
  let d := (t.input.innerFast k z K).mulFast k dx
  let b := (Ball.exact v).compFast k z |>.add (d.scale k 2 5)
  let c := (x.mulFast k b).add (dx.mulFast k (t.input.compFast k z))
  c.scale k (-1) 1

def ForwardGridTube.middleTangentFast (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  t.squareTangentFast k v (t.firstAt k) (t.firstTangentAt k v) 3

def ForwardGridTube.secondTangentFast (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  ((t.middleFast k).mulFast k (t.middleTangentFast k v)).scale k 2 1

def ForwardGridTube.tangentFast (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  let u := t.squareTangentFast k v (t.secondFast k) (t.secondTangentFast k v) 4
  let q := (t.squareValueFast k (t.secondFast k)).scale k (-(v.getD 0 0)) unit
  ((u.scaleUncertain k unit t.a t.invError).add
    (q.scaleUncertain k (unit*unit) (t.a*t.a) t.invSqError)).divide

theorem ForwardGridTube.squareValueFast_eq (t : ForwardGridTube) (k : ℕ) (x : Ball) :
    t.squareValueFast k x=t.squareValueAt k x := by
  simp only [squareValueFast,squareValueAt,←Ball.mul_eq_fast,Ball.compFast_eq]

theorem ForwardGridTube.middleFast_eq (t : ForwardGridTube) (k : ℕ) :
    t.middleFast k=t.middleAt k := by
  simp only [middleFast,middleAt,squareValueFast_eq]

theorem ForwardGridTube.secondFast_eq (t : ForwardGridTube) (k : ℕ) :
    t.secondFast k=t.secondAt k := by
  simp only [secondFast,secondAt,←Ball.mul_eq_fast,middleFast_eq]

theorem ForwardGridTube.squareTangentFast_eq (t : ForwardGridTube) (k : ℕ) (v : Row)
    (x dx : Ball) (K : ℤ) : t.squareTangentFast k v x dx K=t.squareTangentAt k v x dx K := by
  simp only [squareTangentFast,squareTangentAt,←Ball.mul_eq_fast,Ball.compFast_eq,Ball.innerFast_eq]

theorem ForwardGridTube.middleTangentFast_eq (t : ForwardGridTube) (k : ℕ) (v : Row) :
    t.middleTangentFast k v=t.middleTangentAt k v := by
  simp only [middleTangentFast,middleTangentAt,squareTangentFast_eq]

theorem ForwardGridTube.secondTangentFast_eq (t : ForwardGridTube) (k : ℕ) (v : Row) :
    t.secondTangentFast k v=t.secondTangentAt k v := by
  simp only [secondTangentFast,secondTangentAt,←Ball.mul_eq_fast,middleFast_eq,middleTangentFast_eq]

theorem ForwardGridTube.tangentFast_eq (t : ForwardGridTube) (k : ℕ) (v : Row) :
    t.tangentFast k v=t.tangentAt k v := by
  simp only [tangentFast,tangentAt,squareValueFast_eq,secondFast_eq,secondTangentFast_eq,squareTangentFast_eq]

def ForwardGridTube.directionFast (t : ForwardGridTube) (k : ℕ) (v v' : Row) : ℤ :=
  ((t.tangentFast k v).add (Ball.exact (scaleRaw (-1) v'))).weightedSize

def ForwardGridTube.columnFast (t : ForwardGridTube) (k j : ℕ) : ℤ :=
  (t.tangentFast k (basisRow j)).weightedSize

theorem ForwardGridTube.directionFast_eq (t : ForwardGridTube) (k : ℕ) (v v' : Row) :
    t.directionFast k v v'=t.directionErrorAt k v v' := by
  simp only [directionFast,directionErrorAt,tangentFast_eq]

theorem ForwardGridTube.columnFast_eq (t : ForwardGridTube) (k j : ℕ) :
    t.columnFast k j=t.columnSizeAt k j := by
  simp only [columnFast,columnSizeAt,tangentFast_eq]

#print axioms ForwardGridTube.tangentFast_eq
#print axioms ForwardGridTube.directionFast_eq
#print axioms ForwardGridTube.columnFast_eq

end FeigenbaumTangency.LanfordGrid
