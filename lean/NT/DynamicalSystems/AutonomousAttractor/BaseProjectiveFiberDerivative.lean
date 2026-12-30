import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitGrowth

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

/-- The cocycle as continuous real-linear maps on the complex model of ℝ². -/
def planeStretchCLM (a : Pos) : ℂ →L[ℝ] ℂ :=
  ((a.1⁻¹:ℝ):ℂ) • (Complex.ofRealCLM.comp Complex.reCLM) +
    ((a.1:ℂ)*Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM)

theorem planeStretchCLM_apply (a : Pos) (z : ℂ) : planeStretchCLM a z=planeStretch a z := by
  simp only [planeStretchCLM,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  apply Complex.ext <;>
    simp [planeStretch,Complex.mul_re,Complex.mul_im] <;> ring

def planeStepCLM (p : Parameter) (θ : UnitAddCircle) : ℂ →L[ℝ] ℂ :=
  (Circle.exp (twistAngle p θ):ℂ) • planeStretchCLM p.2.1

theorem planeStepCLM_apply (p : Parameter) (θ : UnitAddCircle) (z : ℂ) :
    planeStepCLM p θ z=planeStep p θ z := by
  simp only [planeStepCLM,ContinuousLinearMap.smul_apply,smul_eq_mul,planeStretchCLM_apply,planeStep]

def planeOrbitCLM (p : Parameter) (θ : UnitAddCircle) : ℕ→ ℂ →L[ℝ] ℂ
  | 0 => ContinuousLinearMap.id ℝ ℂ
  | n+1 => (planeStepCLM p (phaseOrbit p θ n)).comp (planeOrbitCLM p θ n)

theorem planeOrbitCLM_apply (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (z : ℂ) :
    planeOrbitCLM p θ n z=planeOrbit p θ z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [planeOrbitCLM,ContinuousLinearMap.comp_apply,ih,planeStepCLM_apply,planeOrbit]

/-- The unit representative of a projective angular coordinate of period one. -/
def unitVector (x : ℝ) : ℂ := (Circle.exp (Real.pi*x):ℂ)

theorem unitVector_ne (x : ℝ) : unitVector x≠0 := (Circle.exp _).coe_ne_zero

theorem unitVector_deriv (x : ℝ) :
    HasDerivAt unitVector ((Real.pi:ℂ)*(Complex.I*unitVector x)) x := by
  have h : HasDerivAt (fun y : ℝ => (Real.pi*y:ℝ)) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h' := (h.ofReal_comp.mul_const Complex.I).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (((Real.pi*y:ℝ):ℂ)*Complex.I)) _ x
  simpa only [unitVector,Circle.coe_exp,mul_left_comm,mul_comm,mul_assoc] using h'

theorem lineUnit_mul {v w : ℂ} (hv : v≠0) (hw : w≠0) :
    lineUnit (v*w) (mul_ne_zero hv hw) = lineUnit v hv*lineUnit w hw := by
  apply Subtype.ext
  simp only [coe_lineUnit,Circle.coe_mul,map_mul,mul_div_mul_comm]

theorem circleLine_mul {v w : ℂ} (hv : v≠0) (hw : w≠0) :
    circleLine (v*w) (mul_ne_zero hv hw)=circleLine v hv+circleLine w hw := by
  apply phaseCircle.injective
  rw [phaseCircle_add,phaseCircle_line,phaseCircle_line,phaseCircle_line,lineUnit_mul]

theorem circleLine_unitVector (x : ℝ) : circleLine (unitVector x) (unitVector_ne x) = (x:UnitAddCircle) := by
  apply phaseCircle.injective
  rw [phaseCircle_line,phaseCircle_exp]
  apply Subtype.ext
  rw [coe_lineUnit,unitVector,← Circle.coe_inv_eq_conj,Circle.coe_inv,div_inv_eq_mul,
    ← Circle.coe_mul,← Circle.exp_add]
  congr 2
  ring

theorem wedge_unitVector (x : ℝ) : wedge (unitVector x) (Complex.I*unitVector x) = 1 := by
  have h := Circle.normSq_coe (Circle.exp (Real.pi*x))
  change Complex.normSq (unitVector x)=1 at h
  rw [← h,Complex.normSq_apply]
  simp only [wedge,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,zero_sub]
  ring

/-- A nonzero vector whose real part is nonzero lies in an ordinary
arctangent chart, independently of its sign. -/
theorem circleLine_arctan {z : ℂ} (hz : z≠0) (hre : z.re≠0) :
    circleLine z hz = ((Real.arctan (z.im/z.re)/Real.pi:ℝ):UnitAddCircle) := by
  apply phaseCircle.injective
  rw [phaseCircle_line,phaseCircle_exp]
  apply Subtype.ext
  rw [coe_lineUnit,show 2*Real.pi*(Real.arctan (z.im/z.re)/Real.pi)=
    2*Real.arctan (z.im/z.re) by field_simp [Real.pi_ne_zero],← cayley_as_exp]
  have hc : starRingEnd ℂ z≠0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz
  have hd := cayley_den_ne (z.im/z.re)
  have he : (z.re:ℂ)≠0 := by exact_mod_cast hre
  have eZ : z=(z.re:ℂ)+(z.im:ℂ)*Complex.I := (Complex.re_add_im z).symm
  have eC : starRingEnd ℂ z=(z.re:ℂ)-(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  unfold cayley
  rw [Complex.ofReal_div] at hd ⊢
  apply (eq_div_iff hd).mpr
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hc).mpr
  conv_lhs => lhs; rw [eZ]
  rw [eC]
  field_simp [he]
  <;> ring

/-- The vector curve for the n-th iterate in its fiber coordinate. -/
def orbitCurve (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) : ℂ :=
  planeOrbit p θ (unitVector x) n

def orbitTangent (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) : ℂ :=
  planeOrbit p θ (Complex.I*unitVector x) n

theorem orbitCurve_ne (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    orbitCurve p θ n x≠0 := planeOrbit_ne p θ (unitVector_ne x) n

theorem orbitCurve_deriv (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    HasDerivAt (orbitCurve p θ n) ((Real.pi:ℂ)*orbitTangent p θ n x) x := by
  let A := planeOrbitCLM p θ n
  have hd := A.hasFDerivAt.comp_hasDerivAt x (unitVector_deriv x)
  have hM : A ((Real.pi:ℂ)*(Complex.I*unitVector x)) =
      (Real.pi:ℂ)*A (Complex.I*unitVector x) := by
    simpa only [Complex.real_smul] using A.map_smul Real.pi (Complex.I*unitVector x)
  rw [hM] at hd
  simpa only [A,Function.comp_def,orbitCurve,orbitTangent,planeOrbitCLM_apply] using hd

theorem orbitCurve_wedge (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    wedge (orbitCurve p θ n x) (orbitTangent p θ n x)=1 := by
  rw [orbitCurve,orbitTangent,wedge_orbit,wedge_unitVector]

/-- The local lift is recentered at the image point, so it can be used
even if the orbit hits the seam of the original tangent chart. -/
def centeredCurve (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x y : ℝ) : ℂ :=
  orbitCurve p θ n y / orbitCurve p θ n x

theorem centeredCurve_ne (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x y : ℝ) :
    centeredCurve p θ n x y≠0 :=
  div_ne_zero (orbitCurve_ne p θ n y) (orbitCurve_ne p θ n x)

theorem centeredCurve_self (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    centeredCurve p θ n x x=1 := div_self (orbitCurve_ne p θ n x)

def angularLift (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.arctan ((centeredCurve p θ n x y).im/(centeredCurve p θ n x y).re)/Real.pi

def iterFiber (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (φ : UnitAddCircle) : UnitAddCircle :=
  (((baseReturn p)^[n]) (θ,φ)).2

theorem iterFiber_unitVector (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (y : ℝ) :
    iterFiber p θ n (y:UnitAddCircle)=circleLine (orbitCurve p θ n y) (orbitCurve_ne p θ n y) := by
  rw [← circleLine_unitVector y,iterFiber,baseReturn_planeOrbit]
  rfl

theorem angularLift_represents (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    ∀ᶠ y : ℝ in 𝓝 x, iterFiber p θ n (y:UnitAddCircle) =
      iterFiber p θ n (x:UnitAddCircle)+(angularLift p θ n x y:UnitAddCircle) := by
  have hD := (orbitCurve_deriv p θ n x).div_const (orbitCurve p θ n x)
  have hcont : ContinuousAt (fun y => (centeredCurve p θ n x y).re) x :=
    Complex.continuous_re.continuousAt.comp hD.continuousAt
  have hpos : 0 < (centeredCurve p θ n x x).re := by simp [centeredCurve_self]
  filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy
  have hn := centeredCurve_ne p θ n x y
  have hz := orbitCurve_ne p θ n x
  have he : orbitCurve p θ n x*centeredCurve p θ n x y=orbitCurve p θ n y := by
    rw [centeredCurve,mul_div_cancel₀ _ hz]
  rw [iterFiber_unitVector,iterFiber_unitVector,angularLift,← circleLine_arctan hn hy.ne',← circleLine_mul hz hn]
  congr 1
  exact he.symm

theorem angularLift_deriv (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    HasDerivAt (angularLift p θ n x) (‖orbitCurve p θ n x‖^2)⁻¹ x := by
  let f := centeredCurve p θ n x
  let D := (Real.pi:ℂ)*orbitTangent p θ n x/orbitCurve p θ n x
  have hf : HasDerivAt f D x := (orbitCurve_deriv p θ n x).div_const _
  have hre : HasDerivAt (fun y => (f y).re) D.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y => (f y).im) D.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hfx : f x=1 := centeredCurve_self p θ n x
  have hQ : HasDerivAt (fun y => (f y).im/(f y).re) D.im x := by
    simpa only [hfx,Complex.one_re,Complex.one_im,mul_one,zero_mul,sub_zero,one_pow,div_one] using
      him.div hre (by simp [hfx])
  have hA : HasDerivAt (angularLift p θ n x) (D.im/Real.pi) x := by
    have h := (Real.hasDerivAt_arctan ((f x).im/(f x).re)).comp x hQ
    simpa only [hfx,Complex.one_re,Complex.one_im,zero_div,zero_pow (by decide : (2:ℕ)≠0),
      add_zero,div_one,one_mul,Function.comp_def,angularLift,f] using h.div_const Real.pi
  have hD : D.im = Real.pi*(wedge (orbitCurve p θ n x) (orbitTangent p θ n x))/
      Complex.normSq (orbitCurve p θ n x) := by
    unfold D wedge
    simp only [Complex.div_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    ring
  have hSlope : D.im/Real.pi=(‖orbitCurve p θ n x‖^2)⁻¹ := by
    have hn := norm_ne_zero_iff.mpr (orbitCurve_ne p θ n x)
    rw [hD,orbitCurve_wedge,Complex.normSq_eq_norm_sq,mul_one]
    field_simp [Real.pi_ne_zero,hn]
  exact hSlope ▸ hA

/-- The local angular lift realizes the inverse-square fiber Jacobian formula
for every initial point and iterate of the exact base map. -/
theorem iterFiber_local_derivative (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    ∃ g : ℝ→ℝ, g x=0 ∧ HasDerivAt g (‖orbitCurve p θ n x‖^2)⁻¹ x ∧
      ∀ᶠ y : ℝ in 𝓝 x, iterFiber p θ n (y:UnitAddCircle) =
        iterFiber p θ n (x:UnitAddCircle)+(g y:UnitAddCircle) := by
  exact ⟨angularLift p θ n x,by simp [angularLift,centeredCurve_self],
    angularLift_deriv p θ n x,angularLift_represents p θ n x⟩

def fiberJacobian (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) : ℝ :=
  (‖orbitCurve p θ n x‖^2)⁻¹

/-- The log-norm exponent of the unit representative transfers exactly,
with factor −2, to the angular fiber derivative. -/
theorem fiber_log_jacobian_tendsto (p : Parameter) (θ : UnitAddCircle) (x L : ℝ)
    (h : growthLimit p θ (unitVector x) L) :
    Tendsto (fun n : ℕ => Real.log (fiberJacobian p θ n x)/(n:ℝ)) atTop (𝓝 (-2*L)) := by
  have ht := h.const_mul (-2:ℝ)
  exact ht.congr (fun n => by
    rw [fiberJacobian,Real.log_inv,Real.log_pow,show orbitCurve p θ n x =
      planeOrbit p θ (unitVector x) n from rfl]
    ring)

#print axioms planeOrbitCLM_apply
#print axioms orbitCurve_deriv
#print axioms angularLift_represents
#print axioms angularLift_deriv
#print axioms iterFiber_local_derivative
#print axioms fiber_log_jacobian_tendsto

end
end AutonomousStrange.BaseProjective
