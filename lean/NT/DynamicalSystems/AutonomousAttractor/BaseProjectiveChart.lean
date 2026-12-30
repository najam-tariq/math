import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveReturn

namespace AutonomousStrange.BaseProjective

open scoped Topology
noncomputable section

def cayley (u : ℝ) : ℂ :=
  (1+(u:ℂ)*Complex.I)/(1-(u:ℂ)*Complex.I)

theorem cayley_den_ne (u : ℝ) : (1:ℂ)-(u:ℂ)*Complex.I≠0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [Complex.sub_re,Complex.mul_re] at he

theorem exp_double_eq_cayley (v : ℝ) (hv : Real.cos v≠0) :
    (Circle.exp (2*v):ℂ) = cayley (Real.tan v) := by
  unfold cayley
  apply (eq_div_iff (cayley_den_ne _)).2
  let u := Real.tan v
  change (Circle.exp (2*v):ℂ)*(1-(u:ℂ)*Complex.I)=1+(u:ℂ)*Complex.I
  have hr : ((u:ℂ)*Complex.I).re=0 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero]
  have hi : ((u:ℂ)*Complex.I).im=u := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,zero_mul,add_zero]
  have hR : ((Circle.exp (2*v):ℂ)).re=Real.cos (2*v) := by
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have hI : ((Circle.exp (2*v):ℂ)).im=Real.sin (2*v) := by
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  apply Complex.ext
  · rw [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.add_re,hR,hI,hr,hi,
      Complex.one_re,Complex.one_im,sub_zero,mul_one,zero_sub,add_zero,
      Real.cos_two_mul,Real.sin_two_mul]
    unfold u
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hv]
    nlinarith only [Real.sin_sq_add_cos_sq v,
      congrArg (fun q : ℝ => Real.cos v*q) (Real.sin_sq_add_cos_sq v)]
  · rw [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_im,hR,hI,hr,hi,
      Complex.one_re,Complex.one_im,sub_zero,mul_one,zero_sub,zero_add,
      Real.cos_two_mul,Real.sin_two_mul]
    unfold u
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hv]
    nlinarith only [congrArg (fun q : ℝ => Real.sin v*q) (Real.sin_sq_add_cos_sq v)]

theorem cayley_as_exp (u : ℝ) :
    cayley u = (Circle.exp (2*Real.arctan u):ℂ) := by
  rw [exp_double_eq_cayley _ (Real.cos_arctan_pos u).ne',Real.tan_arctan]

/-- Scaling the real tangent coordinate multiplies it by a². -/
theorem mobius_cayley (a : Pos) (u : ℝ) :
    mobiusValue (stretchParameter a).1 (cayley u) = cayley (a.1^2*u) := by
  let c : ℂ := a.1
  let s : ℂ := (u:ℂ)*Complex.I
  have hc : 1+c^2≠0 := by
    have hr : (1:ℝ)+a.1^2 ≠ 0 := by positivity
    change (1:ℂ)+(a.1:ℂ)^2 ≠ 0
    exact_mod_cast hr
  have hd := cayley_den_ne u
  have hd' := cayley_den_ne (a.1^2*u)
  change 1-s≠0 at hd
  have hd'' : 1-c^2*s≠0 := by simpa only [c,s,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc] using hd'
  have hT : (((stretchParameter a).1:ℝ):ℂ) = (1-c^2)/(1+c^2) := by
    simp only [stretchParameter,c,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_pow]
  have he : (↑(stretchParameter a).1:ℂ)*cayley u+1 ≠ 0 := by
    rw [cayley_as_exp]
    exact mobius_den_ne (stretchParameter a) _
  unfold mobiusValue
  rw [hT] at he ⊢
  change ( (1+s)/(1-s) + (1-c^2)/(1+c^2) ) / ((1-c^2)/(1+c^2)*((1+s)/(1-s))+1) =
    cayley (a.1^2*u)
  have hNum : (1+s)/(1-s)+(1-c^2)/(1+c^2) =
      (2*(1+c^2*s))/((1-s)*(1+c^2)) := by
    field_simp [hd,hc]
    <;> ring
  have hDen : (1-c^2)/(1+c^2)*((1+s)/(1-s))+1 =
      (2*(1-c^2*s))/((1-s)*(1+c^2)) := by
    field_simp [hd,hc]
    <;> ring
  rw [hNum,hDen]
  have hR : cayley (a.1^2*u)=(1+c^2*s)/(1-c^2*s) := by
    simp only [cayley,c,s,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
  rw [hR]
  field_simp [hd,hc,hd'']

theorem phaseCircle_exp (x : ℝ) : phaseCircle (x:UnitAddCircle) = Circle.exp (2*Real.pi*x) := by
  rw [phaseCircle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]

/-- The global return is exactly the manuscript's arctangent expression
where the usual tangent coordinate is defined. -/
theorem stretch_arctan_chart (a : Pos) (x : ℝ) (hx : Real.cos (Real.pi*x)≠0) :
    stretch a (x:UnitAddCircle) =
      ((Real.arctan (a.1^2*Real.tan (Real.pi*x))/Real.pi:ℝ):UnitAddCircle) := by
  apply phaseCircle.injective
  change phaseCircle (phaseCircle.symm (mobius (stretchParameter a) (phaseCircle (x:UnitAddCircle)))) = _
  rw [phaseCircle.apply_symm_apply]
  apply Subtype.ext
  rw [mobius_coe,phaseCircle_exp,phaseCircle_exp,
    show 2*Real.pi*x=2*(Real.pi*x) by ring,
    show 2*Real.pi*(Real.arctan (a.1^2*Real.tan (Real.pi*x))/Real.pi) =
      2*Real.arctan (a.1^2*Real.tan (Real.pi*x)) by field_simp [Real.pi_ne_zero],
    exp_double_eq_cayley _ hx,mobius_cayley,cayley_as_exp]

#print axioms exp_double_eq_cayley
#print axioms stretch_arctan_chart

end
end AutonomousStrange.BaseProjective
