import NT.DynamicalSystems.BasinCrisis.NewtonSampledNeighborhood
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStep
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The strip solver orders its rows fast, slow, tangent, whereas
the physical frame orders them tangent, fast, slow. -/
def newtonDirectionAt {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) (z : fourierStrip s) :
    NewtonFrameVec := (p.2.2.1.val z,p.1.val z,p.2.1.val z)

theorem newtonDirectionAt_norm {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) (z : fourierStrip s) :
    ‖newtonDirectionAt p z‖ ≤ newtonDirectionSize p := by
  have hp := (newtonDirectionSize_le p _).1 le_rfl
  exact norm_newtonFrameVec_le ((p.2.2.1.val.norm_coe_le_norm z).trans hp.2.2.1)
    ((p.1.val.norm_coe_le_norm z).trans hp.1) ((p.2.1.val.norm_coe_le_norm z).trans hp.2.1)

structure ReadsRetainedNewtonRows {s : ℝ}
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s)
    (X : NewtonFrameSamples s) (E : fourierStrip s → NewtonFrameVec) : Prop where
  coeff : ReadsNewtonFrameSamples B X
  fastDiagonal : ∀ z, Λ.val z = (X.fastColumn z).2.1-X.tiltShift z*(X.fastColumn z).2.2
  defect : ∀ z, (B.tangentRhs.val z,B.fastRhs.val z,B.slowRhs.val z) = -(X.shiftedFrame z).symm (E z)

set_option maxHeartbeats 1100000 in
/-- The solved strip rows give the literal retained frame equation at
each phase, with the exact parameter columns and the normalized old
defect. In particular width transport does not change their order. -/
theorem newton_top_rows_pointwise {s α : ℝ} {B : CoupledNewtonData (NewtonAnalytic s)}
    {Λ : NewtonAnalytic s} {X : NewtonFrameSamples s} {E : fourierStrip s → NewtonFrameVec}
    (hRead : ReadsRetainedNewtonRows B Λ X E)
    {p : NewtonDirections (NewtonAnalytic s)}
    (h : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology s α) p)
    (z : fourierStrip s) :
    let W := X.shiftedFrame z
    W.symm (E z) + newtonRetainedFrameOp (X.derivative z) (X.tangent z) (X.tangent_ne z)
        (X.tilt z) (X.tiltShift z) (X.scaleLog z) (X.scaleLogShift z) (newtonDirectionAt p z) +
      p.2.2.2.1 • W.symm (X.heightParameter z) + p.2.2.2.2 • W.symm (X.angleParameter z) -
      newtonDirectionAt p (stripTranslation s α z) = 0 := by
  let a := p.1
  let b := p.2.1
  let c := p.2.2.1
  let m := p.2.2.2.1
  let v := p.2.2.2.2
  let z' := stripTranslation s α z
  let W := X.shiftedFrame z
  let u := W.symm (E z)
  let μ := W.symm (X.heightParameter z)
  let ν := W.symm (X.angleParameter z)
  obtain ⟨ha,hb,hc⟩ := h
  have haf := congrArg (fun f : NewtonAnalytic s => f.val z) ha
  have hbf := congrArg (fun f : NewtonAnalytic s => f.val z) hb
  have hcf := congrArg (fun f : NewtonAnalytic s => f.val z) hc
  change (Λ.val z*a.val z-a.val z')+m*B.fm.val z+v*B.fv.val z = B.fastRhs.val z at haf
  change (b.val z-b.val z')+B.D.val z*a.val z+m*B.sm.val z+v*B.sv.val z = B.slowRhs.val z at hbf
  change (c.val z-c.val z')+B.U.val z*a.val z+B.T.val z*b.val z+
    m*B.tm.val z+v*B.tv.val z = B.tangentRhs.val z at hcf
  have hr₁ : B.tangentRhs.val z = -u.1 := congrArg Prod.fst (hRead.defect z)
  have hr₂ : B.fastRhs.val z = -u.2.1 := congrArg (fun x : NewtonFrameVec => x.2.1) (hRead.defect z)
  have hr₃ : B.slowRhs.val z = -u.2.2 := congrArg (fun x : NewtonFrameVec => x.2.2) (hRead.defect z)
  have hm₁ : B.tm.val z = μ.1 := congrArg Prod.fst (hRead.coeff.height z)
  have hm₂ : B.fm.val z = μ.2.1 := congrArg (fun x : NewtonFrameVec => x.2.1) (hRead.coeff.height z)
  have hm₃ : B.sm.val z = μ.2.2 := congrArg (fun x : NewtonFrameVec => x.2.2) (hRead.coeff.height z)
  have hv₁ : B.tv.val z = ν.1 := congrArg Prod.fst (hRead.coeff.angle z)
  have hv₂ : B.fv.val z = ν.2.1 := congrArg (fun x : NewtonFrameVec => x.2.1) (hRead.coeff.angle z)
  have hv₃ : B.sv.val z = ν.2.2 := congrArg (fun x : NewtonFrameVec => x.2.2) (hRead.coeff.angle z)
  rw [hr₂,hm₂,hv₂,hRead.fastDiagonal] at haf
  rw [hr₃,hm₃,hv₃,hRead.coeff.D] at hbf
  rw [hr₁,hm₁,hv₁,hRead.coeff.U,hRead.coeff.T] at hcf
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change u.1+(c.val z+(X.fastColumn z).1*a.val z+
        Complex.exp (X.scaleLog z)*(X.tilt z*(X.fastColumn z).1+(X.slowColumn z).1)*b.val z)+
        m*μ.1+v*ν.1-c.val z'=0
    linear_combination hcf
  · change u.2.1+((X.fastColumn z).2.1-X.tiltShift z*(X.fastColumn z).2.2)*a.val z+
        m*μ.2.1+v*ν.2.1-a.val z'=0
    linear_combination haf
  · change u.2.2+(Complex.exp (-X.scaleLogShift z)*(X.fastColumn z).2.2*a.val z+b.val z)+
        m*μ.2.2+v*ν.2.2-b.val z'=0
    linear_combination hbf

/-- Move the solved fourth row into the exact cancellation used by
the nonlinear logarithmic residual estimate. -/
theorem newton_scale_row_cancellation {s α : ℝ}
    (d j η : NewtonAnalytic s)
    (hs : newtonCohomology s α η + j = -d) :
    d.val+(η.val-stripShift α η.val)+j.val = 0 := by
  have h := congrArg (fun f : NewtonAnalytic s => f.val) hs
  change (η.val-stripShift α η.val)+j.val = -d.val at h
  rw [add_assoc,h,add_neg_cancel]

#print axioms newtonDirectionAt_norm
#print axioms newton_top_rows_pointwise
#print axioms newton_scale_row_cancellation

end
end CoupledNewtonData
end BasinCrisis
