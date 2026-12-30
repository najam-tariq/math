import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeTransfer

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The two actual normalized cohomology stages of a top solve after
restricting its slow reduction from the expanding work width. -/
structure NewtonTopCohomologyTrace {V T α : ℝ} (B : CoupledNewtonData (NewtonAnalytic V))
    (S : NewtonSlowReduction (NewtonAnalytic V)) (hT : 0 < T) (hTV : T ≤ V) where
  y0 : NewtonAnalytic V
  yv : NewtonAnalytic V
  t0 : NewtonAnalytic T
  tq : NewtonAnalytic T
  y0Mean : newtonMean (hT.trans_le hTV) y0 = 0
  yvMean : newtonMean (hT.trans_le hTV) yv = 0
  y0Eq : newtonCohomology V α y0 = S.slow0
  yvEq : newtonCohomology V α yv = S.slowv
  t0Mean : newtonMean hT t0 = 0
  tqMean : newtonMean hT tq = 0
  t0Eq : newtonCohomology T α t0 = newtonRestrict hTV
    ((B.reduceTangent (newtonMean (hT.trans_le hTV)) S y0 yv).tangent0)
  tqEq : newtonCohomology T α tq = newtonRestrict hTV
    ((B.reduceTangent (newtonMean (hT.trans_le hTV)) S y0 yv).tangentq)

namespace NewtonTopCohomologyTrace

variable {V T α : ℝ} {B : CoupledNewtonData (NewtonAnalytic V)}
    {S : NewtonSlowReduction (NewtonAnalytic V)} {hT : 0 < T} {hTV : T ≤ V}

def tangent (F : NewtonTopCohomologyTrace (α:=α) B S hT hTV) :=
  B.reduceTangent (newtonMean (hT.trans_le hTV)) S F.y0 F.yv

def particular (F : NewtonTopCohomologyTrace (α:=α) B S hT hTV) : NewtonDirections (NewtonAnalytic T) :=
  direction0 (mapSlow (newtonRestrict hTV) S) (mapTangent (newtonRestrict hTV) F.tangent)
    (newtonRestrict hTV F.y0) (newtonRestrict hTV F.yv) F.t0

def free (F : NewtonTopCohomologyTrace (α:=α) B S hT hTV) : NewtonDirections (NewtonAnalytic T) :=
  directionq (mapSlow (newtonRestrict hTV) S) (mapTangent (newtonRestrict hTV) F.tangent)
    (newtonRestrict hTV F.yv) F.tq

end NewtonTopCohomologyTrace

end
end CoupledNewtonData
end BasinCrisis
