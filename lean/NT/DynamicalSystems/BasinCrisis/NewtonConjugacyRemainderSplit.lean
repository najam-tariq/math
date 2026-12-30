import NT.DynamicalSystems.BasinCrisis.NewtonAmbientMixedRemainders
import NT.DynamicalSystems.BasinCrisis.NewtonUniformConjugacy

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

namespace NewtonConjugacyData

variable {s α μ ν : ℝ}

def stepIncrement (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : NewtonParameterizedState :=
  (I.currentFrame z (newtonDirectionAt I.p z),I.p.2.2.2.1,I.p.2.2.2.2)

def omittedTangentColumn (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : NewtonFrameVec :=
  newtonStatePartial (I.D (I.bareOld z)) (I.samples.tangent (stripTranslation s (-α) z))-I.samples.tangent z

def shiftedSlowVector (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : NewtonFrameVec :=
  I.samples.shiftedFrame z newtonSlowUnit

end NewtonConjugacyData

set_option maxHeartbeats 1000000 in
/-- Exact nonlinear conjugacy defect of the literal updated state,
after the retained top rows cancel. The two omitted products and
the ambient Taylor remainder are all actual quantities. -/
theorem NewtonConjugacyReads.new_defect_split {s α μ ν : ℝ}
    {I : NewtonConjugacyData s α μ ν} (hRead : NewtonConjugacyReads I)
    (hSolve : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p)
    (z : fourierStrip s) :
    let ξ := newtonDirectionAt I.p z
    I.newDefect z = ξ.1 • I.omittedTangentColumn z +
      ((Complex.exp (I.oldScaleDefect z)-1)*ξ.2.2) • I.shiftedSlowVector z +
      newtonTaylorRemainder I.G I.D (I.bareOld z) (I.stepIncrement z) := by
  let z' := stripTranslation s α z
  let w := stripTranslation s (-α) z
  let ξ := newtonDirectionAt I.p z
  let ξ' := newtonDirectionAt I.p z'
  let M := I.currentFrame z
  let M' := I.samples.shiftedFrame z
  let x := I.bareOld z
  let A := newtonStatePartial (I.D x)
  let m := I.p.2.2.2.1
  let v := I.p.2.2.2.2
  let R := newtonTaylorRemainder I.G I.D x (I.stepIncrement z)
  let d := I.oldScaleDefect z
  have hsl := hRead.slope z
  unfold NewtonConjugacyData.oldNormal at hsl
  rw [hRead.derivative z] at hsl
  have hmult : ‖newtonFrameSlowMultiplier A.toLinearMap (I.samples.tangent z)
      (I.samples.tangent_ne z) (I.samples.tilt z)-1‖ ≤ 5/32 := by
    have h := hRead.multiplier z
    unfold NewtonConjugacyData.oldMultiplier at h
    rw [hRead.derivative z] at h
    exact h
  let O := newtonRetainedFrameOp A.toLinearMap (I.samples.tangent z) (I.samples.tangent_ne z)
    (I.samples.tilt z) (I.samples.tiltShift z) (I.samples.scaleLog z) (I.samples.scaleLogShift z) ξ
  have hd : Complex.log (newtonFrameSlowMultiplier A.toLinearMap (I.samples.tangent z)
      (I.samples.tangent_ne z) (I.samples.tilt z)) + I.samples.scaleLog z - I.samples.scaleLogShift z = d := by
    unfold d NewtonConjugacyData.oldScaleDefect NewtonConjugacyData.oldMultiplier
    rw [hRead.derivative z]
  have hstep : M'.symm (A (M ξ)) =
      O + ξ.1 • M'.symm (I.omittedTangentColumn z)+(0,0,(Complex.exp d-1)*ξ.2.2) := by
    have he := newton_frame_step_exact (h:=I.samples.scaleLog z) (h':=I.samples.scaleLogShift z)
      (I.samples.tangent_ne w) (I.samples.tangent_ne z) hsl (slow_multiplier_nonzero hmult) ξ
    dsimp only at he
    rw [hd] at he
    exact he
  have hsolve := newton_top_rows_pointwise hRead.rows hSolve z
  rw [hRead.derivative z,hRead.height z,hRead.angle z] at hsolve
  have hnew : I.newDefect z = I.oldDefect z+A (M ξ)+m • newtonHeightParameterColumn (I.D x)+
      v • newtonAngleParameterColumn (I.D x)-M' ξ'+R := by
    have hUpdated := hRead.updated z
    have hUpdated' := hRead.updated z'
    rw [hRead.currentFrame_shift z] at hUpdated'
    unfold NewtonConjugacyData.newDefect
    change I.G (I.Knew z,(μ:ℂ)+m,(ν:ℂ)+v)-I.Knew (z':ℂ) = _
    rw [hUpdated,hUpdated']
    change I.G (x + (M ξ,m,v))- (I.K (z':ℂ)+M' ξ') = _
    unfold R newtonTaylorRemainder NewtonConjugacyData.oldDefect
    have hp := newton_parameter_columns (I.D x) (M ξ) m v
    change I.D x (I.stepIncrement z) = _ at hp
    rw [hp]
    change I.G (x+(M ξ,m,v))-(I.K (z':ℂ)+M' ξ') =
      I.G x-I.K (z':ℂ)+A (M ξ)+m • newtonHeightParameterColumn (I.D x)+
      v • newtonAngleParameterColumn (I.D x)-M' ξ'+
      (I.G (x+(M ξ,m,v))-I.G x-
        (A (M ξ)+m • newtonHeightParameterColumn (I.D x)+v • newtonAngleParameterColumn (I.D x)))
    abel
  have he := coupled_newton_actual_defect M' (I.oldDefect z) (I.newDefect z)
    (I.omittedTangentColumn z) (A (M ξ)) (newtonHeightParameterColumn (I.D x))
    (newtonAngleParameterColumn (I.D x)) ξ ξ' O R m v d hstep hsolve hnew
  rw [show ((0,0,(Complex.exp d-1)*ξ.2.2):NewtonFrameVec) =
    ((Complex.exp d-1)*ξ.2.2) • newtonSlowUnit by
    simp [newtonSlowUnit,Prod.smul_mk,smul_eq_mul],map_smul] at he
  exact he

/-- The exact omitted tangent column is the derivative of the
physical conjugacy defect, before taking any frame inverse. -/
theorem NewtonConjugacyReads.old_defect_hasDeriv {s α μ ν : ℝ}
    {I : NewtonConjugacyData s α μ ν} (hRead : NewtonConjugacyReads I) (z : fourierStrip s)
    (hD : HasFDerivAt I.G (I.D (I.bareOld z)) (I.bareOld z)) :
    HasDerivAt I.oldDefect (I.omittedTangentColumn z) (z:ℂ) := by
  let w := stripTranslation s (-α) z
  have he : ((w:ℂ)+(α:ℂ)) = (z:ℂ) := by
    change ((z:ℂ)+((-α:ℝ):ℂ))+(α:ℂ) = (z:ℂ)
    rw [Complex.ofReal_neg]
    ring
  have ht := hRead.tangent w
  rw [he] at ht
  let inj := ContinuousLinearMap.inl ℂ NewtonFrameVec (ℂ × ℂ)
  let F := fun a : NewtonFrameVec => I.G (a,(μ:ℂ),(ν:ℂ))
  have hinj : HasFDerivAt (fun a : NewtonFrameVec => ((a,(μ:ℂ),(ν:ℂ)):NewtonParameterizedState))
      inj (I.K z) := by
    have hh := inj.hasFDerivAt (x:=I.K z)
    convert hh.add_const ((0,(μ:ℂ),(ν:ℂ)):NewtonParameterizedState) using 1
    funext a
    change (a,(μ:ℂ),(ν:ℂ)) = (a,0,0)+(0,(μ:ℂ),(ν:ℂ))
    simp
  have hF : HasFDerivAt F (newtonStatePartial (I.D (I.bareOld z))) (I.K z) := hD.comp (I.K z) hinj
  exact newton_defect_tangent hF ht (hRead.tangent z)

#print axioms NewtonConjugacyReads.new_defect_split
#print axioms NewtonConjugacyReads.old_defect_hasDeriv

end
end CoupledNewtonData
end BasinCrisis
