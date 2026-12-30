import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor
import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone

namespace BasinCrisis

noncomputable section

/-- The complex extension of the exact real reference radial term. -/
def complexReferenceRadial (z : ℂ) : ℂ :=
  (2 / Complex.sin 1) * ((1-Complex.cos z)*Complex.sin (z+1))

def complexReferenceRadialDerivative (z : ℂ) : ℂ :=
  (2 / Complex.sin 1) *
    (Complex.sin z*Complex.sin (z+1) + (1-Complex.cos z)*Complex.cos (z+1))

private theorem sin_shift_derivative (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.sin (w+1)) (Complex.cos (z+1)) z := by
  have h : HasDerivAt (fun w : ℂ => w+1) 1 z := by
    simpa only [id_eq] using (hasDerivAt_id z).add_const 1
  simpa only [Function.comp_def,mul_one] using (Complex.hasDerivAt_sin (z+1)).comp z h

private theorem cos_shift_derivative (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cos (w+1)) (-Complex.sin (z+1)) z := by
  have h : HasDerivAt (fun w : ℂ => w+1) 1 z := by
    simpa only [id_eq] using (hasDerivAt_id z).add_const 1
  simpa only [Function.comp_def,mul_one] using (Complex.hasDerivAt_cos (z+1)).comp z h

theorem complexReferenceRadial_derivative (z : ℂ) :
    HasDerivAt complexReferenceRadial (complexReferenceRadialDerivative z) z := by
  have ha : HasDerivAt (fun w : ℂ => 1-Complex.cos w) (Complex.sin z) z := by
    simpa only [zero_sub,neg_neg] using (hasDerivAt_const z (1:ℂ)).sub (Complex.hasDerivAt_cos z)
  exact (ha.mul (sin_shift_derivative z)).const_mul _

theorem complexReferenceRadial_zero : complexReferenceRadial 0 = 0 := by
  simp [complexReferenceRadial]

theorem complexReferenceRadialDerivative_zero : complexReferenceRadialDerivative 0 = 0 := by
  simp [complexReferenceRadialDerivative]

/-- The exact reference radial term has second derivative two at the
critical height, so its vertical log-response coefficient is the
one used by the third-pivot comparison. -/
theorem complexReferenceRadial_second_zero : HasDerivAt complexReferenceRadialDerivative 2 0 := by
  have ha : HasDerivAt (fun w : ℂ => 1-Complex.cos w) (Complex.sin 0) 0 := by
    simpa only [zero_sub,neg_neg] using (hasDerivAt_const (0:ℂ) (1:ℂ)).sub (Complex.hasDerivAt_cos 0)
  have hd := (((Complex.hasDerivAt_sin 0).mul (sin_shift_derivative 0)).add
    (ha.mul (cos_shift_derivative 0))).const_mul (2/Complex.sin 1)
  have hn : Complex.sin 1 ≠ 0 := by
    have hr := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ)<1) (by linarith [Real.pi_gt_three])
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  simpa only [complexReferenceRadialDerivative,Complex.sin_zero,Complex.cos_zero,zero_add,one_mul,
    zero_mul,mul_zero,add_zero,sub_self,div_mul_cancel₀ _ hn] using hd

/-- This is the holomorphic extension of the literal real reference,
in phase, fast, slow order. Its two physical parameters are part of
the ambient state. The phase shear is retained. -/
def complexLiteralReference (L δ ε η : ℝ) (u : NewtonParameterizedState) : NewtonFrameVec :=
  let θ := u.1.1
  let x := u.1.2.1
  let z := u.1.2.2
  let μ := u.2.1
  let ν := u.2.2
  let c : ℂ := 2 * (Real.pi:ℂ)
  (θ+ν+((δ:ℂ)/c)*(Complex.sin (c*x)*Complex.sin (c*θ)+
    Complex.sin ((2*c)*x)*Complex.cos (c*θ)),
   (L:ℂ)*x,
   z-(ε:ℂ)*complexReferenceRadial z+(ε:ℂ)*((η:ℂ)*(1-Complex.cos (c*x))-μ))

def newtonReferenceCircle (θ : ℂ) : NewtonFrameVec := (θ,0,0)

theorem complexLiteralReference_carries_circle (L δ ε η α : ℝ) (θ : ℂ) :
    complexLiteralReference L δ ε η (newtonReferenceCircle θ,0,(α:ℂ)) =
      newtonReferenceCircle (θ+(α:ℂ)) := by
  simp [complexLiteralReference,newtonReferenceCircle,complexReferenceRadial_zero]

theorem newtonReferenceCircle_derivative (θ : ℂ) :
    HasDerivAt newtonReferenceCircle newtonTangentUnit θ := by
  exact (hasDerivAt_id θ).prodMk ((hasDerivAt_const θ (0:ℂ)).prodMk (hasDerivAt_const θ (0:ℂ)))

/-- Match the exact archived real lift, converting only the coordinate
order and the real-to-complex inclusion. -/
theorem complexLiteralReference_real (k : ℕ) (δ ε η μ ν : ℝ) (p : LiftState) :
    let v := referenceRealLift k δ ν ε η μ p
    complexLiteralReference (4*(k:ℝ)+1) δ ε η
      (((p.2.1:ℂ),(p.1:ℂ),(p.2.2:ℂ)),(μ:ℂ),(ν:ℂ)) = ((v.2.1:ℂ),(v.1:ℂ),(v.2.2:ℂ)) := by
  dsimp [complexLiteralReference,referenceRealLift,referenceCenterLift,complexReferenceRadial,radial]
  push_cast
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

#print axioms complexLiteralReference_real
#print axioms complexLiteralReference_carries_circle
#print axioms complexReferenceRadial_derivative
#print axioms complexReferenceRadial_second_zero

end
end BasinCrisis
