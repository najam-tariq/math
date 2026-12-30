import NT.DynamicalSystems.BasinCrisis.NewtonLiteralReference
import NT.DynamicalSystems.BasinCrisis.MovingFrameAmbient

namespace BasinCrisis

noncomputable section

private def refPhase : NewtonParameterizedState →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℂ _ _)
private def refFast : NewtonParameterizedState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.fst ℂ _ _)
private def refSlow : NewtonParameterizedState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.fst ℂ _ _)
private def refMu : NewtonParameterizedState →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
private def refNu : NewtonParameterizedState →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ _ _)

def complexReferenceShear (δ : ℝ) (θ : ℂ) : ℂ :=
  (δ:ℂ)*(Complex.sin (2*(Real.pi:ℂ)*θ) + 2*Complex.cos (2*(Real.pi:ℂ)*θ))

/-- The exact derivative on the vertical continuation of each
reference phase. A nonzero phase shear is allowed in the fast
column; it does not enter the quotient normal block at the base. -/
def complexReferenceAxisJet (L δ ε : ℝ) (θ z : ℂ) :
    NewtonParameterizedState →L[ℂ] NewtonFrameVec :=
  (refPhase+refNu+complexReferenceShear δ θ • refFast).prod
    (((L:ℂ) • refFast).prod
      ((1-(ε:ℂ)*complexReferenceRadialDerivative z) • refSlow - (ε:ℂ) • refMu))

private theorem sin_coord_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E →L[ℂ] ℂ) (c : ℂ) (x : E) :
    HasFDerivAt (fun y => Complex.sin (c*f y)) ((c*Complex.cos (c*f x)) • f) x := by
  have hh : HasFDerivAt (fun y => c*f y) (c • f) x := f.hasFDerivAt.const_smul c
  convert (Complex.hasDerivAt_sin (c*f x)).comp_hasFDerivAt x hh using 1
  ext y
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem cos_coord_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E →L[ℂ] ℂ) (c : ℂ) (x : E) :
    HasFDerivAt (fun y => Complex.cos (c*f y)) ((-c*Complex.sin (c*f x)) • f) x := by
  have hh : HasFDerivAt (fun y => c*f y) (c • f) x := f.hasFDerivAt.const_smul c
  convert (Complex.hasDerivAt_cos (c*f x)).comp_hasFDerivAt x hh using 1
  ext y
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1100000 in
theorem complexLiteralReference_axis_deriv (L δ ε η : ℝ) (θ z μ ν : ℂ) :
    HasFDerivAt (complexLiteralReference L δ ε η) (complexReferenceAxisJet L δ ε θ z)
      (((θ,0,z),μ,ν):NewtonParameterizedState) := by
  let u : NewtonParameterizedState := ((θ,0,z),μ,ν)
  let c : ℂ := 2*(Real.pi:ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
  have hx : refFast u = 0 := rfl
  have ht : refPhase u = θ := rfl
  have hz : refSlow u = z := rfl
  have hₓ : HasFDerivAt (fun w => Complex.sin (c*refFast w)) (c • refFast) u := by
    simpa only [hx,mul_zero,Complex.cos_zero,mul_one] using sin_coord_derivative refFast c u
  have hₓ₂ : HasFDerivAt (fun w => Complex.sin ((2*c)*refFast w)) ((2*c) • refFast) u := by
    simpa only [hx,mul_zero,Complex.cos_zero,mul_one] using sin_coord_derivative refFast (2*c) u
  have hq : HasFDerivAt (fun w => Complex.cos (c*refFast w)) (0 : NewtonParameterizedState →L[ℂ] ℂ) u := by
    have hh := cos_coord_derivative refFast c u
    have he : (-c*Complex.sin (c*refFast u)) • refFast = 0 := by
      rw [hx,mul_zero,Complex.sin_zero,mul_zero]
      exact zero_smul ℂ refFast
    rw [he] at hh
    exact hh
  have hp0 : (0:ℂ) • refPhase = 0 := zero_smul ℂ refPhase
  have hA : HasFDerivAt
      (fun w => Complex.sin (c*refFast w)*Complex.sin (c*refPhase w))
      ((Complex.sin (c*θ)*c) • refFast) u := by
    simpa only [hx,ht,mul_zero,Complex.sin_zero,zero_mul,hp0,zero_add,smul_smul,Pi.mul_apply] using
      hₓ.mul (sin_coord_derivative refPhase c u)
  have hB : HasFDerivAt
      (fun w => Complex.sin ((2*c)*refFast w)*Complex.cos (c*refPhase w))
      ((Complex.cos (c*θ)*(2*c)) • refFast) u := by
    simpa only [hx,ht,mul_zero,Complex.sin_zero,zero_mul,hp0,zero_add,smul_smul,Pi.mul_apply] using
      hₓ₂.mul (cos_coord_derivative refPhase c u)
  have ec : ((δ:ℂ)/c)*(Complex.sin (c*θ)*c+Complex.cos (c*θ)*(2*c)) =
      complexReferenceShear δ θ := by
    change _ = (δ:ℂ)*(Complex.sin (c*θ)+2*Complex.cos (c*θ))
    field_simp [hc]
  have hAngle :
      HasFDerivAt (fun w => refPhase w + refNu w +
        ((δ:ℂ)/c)*(Complex.sin (c*refFast w)*Complex.sin (c*refPhase w) +
          Complex.sin ((2*c)*refFast w)*Complex.cos (c*refPhase w)))
      (refPhase+refNu+complexReferenceShear δ θ • refFast) u := by
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_smul,smul_smul,ec] using
      (refPhase.hasFDerivAt.add refNu.hasFDerivAt).add ((hA.add hB).const_smul ((δ:ℂ)/c))
  have hrad := (complexReferenceRadial_derivative (refSlow u)).comp_hasFDerivAt u refSlow.hasFDerivAt
  have hRad : HasFDerivAt (fun w => complexReferenceRadial (refSlow w))
      (complexReferenceRadialDerivative z • refSlow) u := by
    simpa only [Function.comp_def,hz] using hrad
  have hForce := (((hasFDerivAt_const (1:ℂ) u).sub hq).const_smul (η:ℂ)).sub refMu.hasFDerivAt
  have hSlow : HasFDerivAt (fun w => refSlow w-(ε:ℂ)*complexReferenceRadial (refSlow w) +
      (ε:ℂ)*((η:ℂ)*(1-Complex.cos (c*refFast w))-refMu w))
      ((1-(ε:ℂ)*complexReferenceRadialDerivative z) • refSlow - (ε:ℂ) • refMu) u := by
    have he : (1-(ε:ℂ)*complexReferenceRadialDerivative z) • refSlow - (ε:ℂ) • refMu =
        refSlow-((ε:ℂ)*complexReferenceRadialDerivative z) • refSlow-(ε:ℂ) • refMu := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    rw [he]
    simpa only [Pi.sub_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_def,
      sub_self,smul_zero,zero_sub,smul_neg,← sub_eq_add_neg,smul_smul] using
      (refSlow.hasFDerivAt.sub (hRad.const_smul (ε:ℂ))).add (hForce.const_smul (ε:ℂ))
  exact hAngle.prodMk ((refFast.hasFDerivAt.const_smul (L:ℂ)).prodMk hSlow)

theorem complexReferenceAxisJet_fast (L δ ε : ℝ) (θ z : ℂ) :
    complexReferenceAxisJet L δ ε θ z ambientFastDirection =
      (complexReferenceShear δ θ,(L:ℂ),0) := by
  change (0+0+complexReferenceShear δ θ*1,(L:ℂ)*1,
    (1-(ε:ℂ)*complexReferenceRadialDerivative z)*0-(ε:ℂ)*0) = _
  simp

theorem complexReferenceAxisJet_slow (L δ ε : ℝ) (θ z : ℂ) :
    complexReferenceAxisJet L δ ε θ z ambientSlowDirection =
      (0,0,1-(ε:ℂ)*complexReferenceRadialDerivative z) := by
  change (0+0+complexReferenceShear δ θ*0,(L:ℂ)*0,
    (1-(ε:ℂ)*complexReferenceRadialDerivative z)*1-(ε:ℂ)*0) = _
  simp

theorem complexReferenceAxisJet_height_parameter (L δ ε : ℝ) (θ z : ℂ) :
    newtonHeightParameterColumn (complexReferenceAxisJet L δ ε θ z) = (0,0,-(ε:ℂ)) := by
  change (0+0+complexReferenceShear δ θ*0,(L:ℂ)*0,
    (1-(ε:ℂ)*complexReferenceRadialDerivative z)*0-(ε:ℂ)*1) = _
  simp

theorem complexReferenceAxisJet_angle_parameter (L δ ε : ℝ) (θ z : ℂ) :
    newtonAngleParameterColumn (complexReferenceAxisJet L δ ε θ z) = newtonTangentUnit := by
  change (0+1+complexReferenceShear δ θ*0,(L:ℂ)*0,
    (1-(ε:ℂ)*complexReferenceRadialDerivative z)*0-(ε:ℂ)*0) = (1,0,0)
  simp

/-- The two vertical Hessian responses of the literal reference.
The fast column is constant in height even with phase shear. -/
theorem complexReference_vertical_fast (L δ ε : ℝ) (θ : ℂ) :
    HasDerivAt (fun z : ℂ => complexReferenceAxisJet L δ ε θ z ambientFastDirection) 0 0 := by
  simp only [complexReferenceAxisJet_fast]
  exact hasDerivAt_const _ _

theorem complexReference_vertical_slow (L δ ε : ℝ) (θ : ℂ) :
    HasDerivAt (fun z : ℂ => complexReferenceAxisJet L δ ε θ z ambientSlowDirection)
      (0,0,-(2*(ε:ℂ))) 0 := by
  simp only [complexReferenceAxisJet_slow]
  have hh := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub (complexReferenceRadial_second_zero.const_mul (ε:ℂ))
  have he : (0:ℂ)-(ε:ℂ)*2 = -(2*(ε:ℂ)) := by ring
  rw [he] at hh
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hh)

#print axioms complexLiteralReference_axis_deriv
#print axioms complexReferenceAxisJet_height_parameter
#print axioms complexReferenceAxisJet_angle_parameter
#print axioms complexReference_vertical_fast
#print axioms complexReference_vertical_slow

end
end BasinCrisis
