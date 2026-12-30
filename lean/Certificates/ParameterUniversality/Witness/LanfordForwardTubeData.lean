import Witness.LanfordForwardBallArithmetic

namespace FeigenbaumTangency.LanfordGrid

/-- The radius in the weighted coefficient grid. All rounded results
below enclose the actual unweighted coefficient operations. -/
structure ForwardGridTube where
  coeff : Row
  error : ℤ
  deriving DecidableEq

def ForwardGridTube.input (t : ForwardGridTube) : Ball := ⟨t.coeff,t.error⟩

def ForwardGridTube.a (t : ForwardGridTube) : ℤ := scaleNum t.coeff

def ForwardGridTube.aError (t : ForwardGridTube) : ℤ := quotientUpper t.error 10

def ForwardGridTube.invError (t : ForwardGridTube) : ℤ := quotientUpper (12*t.error) 10

def ForwardGridTube.invSqError (t : ForwardGridTube) : ℤ := quotientUpper (83*t.error) 10

def ForwardGridTube.first (t : ForwardGridTube) : Ball :=
  (inputBall.scaleUncertain cap t.a unit t.aError).scaleUncertain cap t.a unit t.aError

def ForwardGridTube.squareValue (t : ForwardGridTube) (x : Ball) : Ball :=
  (Ball.exact [unit]).add ((x.mul cap (t.input.compUncertain cap (argBall x))).scale cap (-1) 1)

def ForwardGridTube.middle (t : ForwardGridTube) : Ball := t.squareValue t.first

def ForwardGridTube.second (t : ForwardGridTube) : Ball := t.middle.mul cap t.middle

def ForwardGridTube.value (t : ForwardGridTube) : Ball :=
  ((Ball.exact [unit]).add
    ((t.squareValue t.second).scaleUncertain cap unit t.a t.invError)).divide

def ForwardGridTube.firstTangent (t : ForwardGridTube) (v : Row) : Ball :=
  (inputBall.scale cap (2*v.getD 0 0) unit).scaleUncertain cap t.a unit t.aError

def ForwardGridTube.squareTangent (t : ForwardGridTube) (v : Row) (x dx : Ball) (K : ℤ) : Ball :=
  let z := argBall x
  let d := (t.input.innerDerivativeUncertain cap z K).mul cap dx
  let b := (Ball.exact v).compUncertain cap z |>.add (d.scale cap 2 5)
  let c := (x.mul cap b).add (dx.mul cap (t.input.compUncertain cap z))
  c.scale cap (-1) 1

def ForwardGridTube.middleTangent (t : ForwardGridTube) (v : Row) : Ball :=
  t.squareTangent v t.first (t.firstTangent v) 3

def ForwardGridTube.secondTangent (t : ForwardGridTube) (v : Row) : Ball :=
  (t.middle.mul cap (t.middleTangent v)).scale cap 2 1

def ForwardGridTube.tangent (t : ForwardGridTube) (v : Row) : Ball :=
  let u := t.squareTangent v t.second (t.secondTangent v) 4
  let q := (t.squareValue t.second).scale cap (-(v.getD 0 0)) unit
  ((u.scaleUncertain cap unit t.a t.invError).add
    (q.scaleUncertain cap (unit*unit) (t.a*t.a) t.invSqError)).divide

/-- The head column in unweighted units is 1/10;
other columns have unit mass in their index. -/
def basisRow (j : ℕ) : Row :=
  if j=0 then [unit/10] else List.replicate j 0++[unit]

def Ball.weightedSize (a : Ball) : ℤ := mass a.center+9*|a.center.getD 0 0|+10*a.radius

def ForwardGridTube.columnSize (t : ForwardGridTube) (j : ℕ) : ℤ :=
  (t.tangent (basisRow j)).weightedSize

/-- Integer tests for scale, the two substitution disks, and the high-column
analytic bound. All inequalities are closed once the tube is supplied. -/
structure ForwardGridTube.Guards (t : ForwardGridTube) : Prop where
  radius_upper : 5000*t.error≤unit
  scale_lower : 3*unit≤10*t.a
  outer : t.input.size≤3*unit
  first : t.first.size≤unit
  middle : t.middle.size≤2*unit
  inner₁ : 100*(argBall t.first).size≤51*unit
  inner₂ : 4*(argBall t.second).size≤3*unit

end FeigenbaumTangency.LanfordGrid
