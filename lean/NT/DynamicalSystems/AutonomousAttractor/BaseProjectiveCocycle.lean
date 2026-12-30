import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveChart

namespace AutonomousStrange.BaseProjective

open Function Set
open scoped Topology
noncomputable section

/-- The diagonal part of the matrix acts on a vector written as a complex number. -/
def planeStretch (a : Pos) (v : ℂ) : ℂ :=
  ⟨a.1⁻¹*v.re,a.1*v.im⟩

def twistAngle (p : Parameter) (θ : UnitAddCircle) : ℝ :=
  Real.pi*(BaseSine.sine θ+p.2.2)

def planeStep (p : Parameter) (θ : UnitAddCircle) (v : ℂ) : ℂ :=
  (Circle.exp (twistAngle p θ):ℂ)*planeStretch p.2.1 v

/-- The two real coordinates are exactly rotation by π(sin(2πθ)+τ)
after the diagonal stretch with entries a⁻¹ and a. -/
theorem planeStep_coordinates (p : Parameter) (θ : UnitAddCircle) (v : ℂ) :
    (planeStep p θ v).re = Real.cos (twistAngle p θ)*(p.2.1.1⁻¹*v.re) -
      Real.sin (twistAngle p θ)*(p.2.1.1*v.im) ∧
    (planeStep p θ v).im = Real.cos (twistAngle p θ)*(p.2.1.1*v.im) +
      Real.sin (twistAngle p θ)*(p.2.1.1⁻¹*v.re) := by
  simp only [planeStep,Complex.mul_re,Complex.mul_im,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,planeStretch,and_self]

def wedge (v w : ℂ) : ℝ := v.re*w.im-v.im*w.re

theorem planeStretch_ne (a : Pos) {v : ℂ} (hv : v≠0) : planeStretch a v≠0 := by
  intro h
  apply hv
  apply Complex.ext
  · have he := congrArg Complex.re h
    change a.1⁻¹*v.re=0 at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero a.2.ne')
  · have he := congrArg Complex.im h
    change a.1*v.im=0 at he
    exact (mul_eq_zero.mp he).resolve_left a.2.ne'

theorem planeStep_ne (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0) :
    planeStep p θ v≠0 :=
  mul_ne_zero (Circle.exp _).coe_ne_zero (planeStretch_ne p.2.1 hv)

theorem wedge_stretch (a : Pos) (v w : ℂ) :
    wedge (planeStretch a v) (planeStretch a w)=wedge v w := by
  change a.1⁻¹*v.re*(a.1*w.im)-a.1*v.im*(a.1⁻¹*w.re)=v.re*w.im-v.im*w.re
  field_simp [a.2.ne']

theorem wedge_mul_unit (r : Circle) (v w : ℂ) :
    wedge ((r:ℂ)*v) ((r:ℂ)*w) = wedge v w := by
  have h := Circle.normSq_coe r
  have he : wedge ((r:ℂ)*v) ((r:ℂ)*w) = Complex.normSq (r:ℂ)*wedge v w := by
    simp only [wedge,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [he,h,one_mul]

theorem wedge_step (p : Parameter) (θ : UnitAddCircle) (v w : ℂ) :
    wedge (planeStep p θ v) (planeStep p θ w) = wedge v w := by
  rw [planeStep,planeStep,wedge_mul_unit,wedge_stretch]

/-- Projectivize a nonzero vector by doubling its angle. -/
def lineUnit (v : ℂ) (hv : v≠0) : Circle :=
  ⟨v/(starRingEnd ℂ v),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hv)])⟩

def circleLine (v : ℂ) (hv : v≠0) : UnitAddCircle := phaseCircle.symm (lineUnit v hv)

@[simp] theorem coe_lineUnit (v : ℂ) (hv : v≠0) :
    (lineUnit v hv:ℂ)=v/(starRingEnd ℂ v) := rfl

@[simp] theorem phaseCircle_line (v : ℂ) (hv : v≠0) :
    phaseCircle (circleLine v hv)=lineUnit v hv := phaseCircle.apply_symm_apply _

theorem phaseCircle_add (x y : UnitAddCircle) : phaseCircle (x+y)=phaseCircle x*phaseCircle y := by
  simp only [phaseCircle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]

theorem planeStretch_mobiusForm (a : Pos) (v : ℂ) :
    planeStretch a v =
      (((a.1⁻¹+a.1)/2:ℝ):ℂ)*(v+((stretchParameter a).1:ℂ)*(starRingEnd ℂ v)) := by
  let t : ℝ := (stretchParameter a).1
  let k : ℝ := (a.1⁻¹+a.1)/2
  have hK1 : k*(1+t)=a.1⁻¹ := by
    change (a.1⁻¹+a.1)/2*(1+(1-a.1^2)/(1+a.1^2))=a.1⁻¹
    have ha : (1:ℝ)+a.1^2≠0 := by positivity
    field_simp [a.2.ne',ha]
    <;> ring
  have hK2 : k*(1-t)=a.1 := by
    change (a.1⁻¹+a.1)/2*(1-(1-a.1^2)/(1+a.1^2))=a.1
    have ha : (1:ℝ)+a.1^2≠0 := by positivity
    field_simp [a.2.ne',ha]
    <;> ring
  change planeStretch a v = (k:ℂ)*(v+(t:ℂ)*(starRingEnd ℂ v))
  apply Complex.ext
  · simp only [planeStretch,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,zero_mul,sub_zero]
    linear_combination -v.re*hK1
  · simp only [planeStretch,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_im,zero_mul,add_zero]
    linear_combination -v.im*hK2

theorem lineUnit_stretch (a : Pos) (v : ℂ) (hv : v≠0) :
    lineUnit (planeStretch a v) (planeStretch_ne a hv) =
      mobius (stretchParameter a) (lineUnit v hv) := by
  let t : ℂ := (stretchParameter a).1
  let k : ℂ := ((a.1⁻¹+a.1)/2:ℝ)
  let w := starRingEnd ℂ v
  have hk : k≠0 := by
    change ((((a.1⁻¹+a.1)/2:ℝ):ℂ))≠0
    exact_mod_cast (by have := a.2; positivity : ((a.1⁻¹+a.1)/2:ℝ)≠0)
  have hw : w≠0 := by exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv
  have hd := mobius_den_ne (stretchParameter a) (lineUnit v hv)
  change t*(v/w)+1≠0 at hd
  have hD : t*v+w≠0 := by
    intro h
    apply hd
    apply mul_right_cancel₀ hw
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hw,one_mul,zero_mul,h]
  apply Subtype.ext
  simp only [coe_lineUnit,mobius_coe,mobiusValue]
  rw [planeStretch_mobiusForm a v]
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_conj]
  change (k*(v+t*w))/(k*(w+t*v)) = (v/w+t)/(t*(v/w)+1)
  rw [mul_div_mul_left _ _ hk,add_comm w]
  field_simp [hw,hD]
  <;> ring

theorem lineUnit_rotate (r : Circle) (v : ℂ) (hv : v≠0) :
    lineUnit ((r:ℂ)*v) (mul_ne_zero r.coe_ne_zero hv) = r*r*lineUnit v hv := by
  apply Subtype.ext
  simp only [coe_lineUnit,Circle.coe_mul,map_mul,← Circle.coe_inv_eq_conj,Circle.coe_inv]
  rw [mul_div_mul_comm,div_inv_eq_mul,mul_assoc]

theorem twist_doubles (p : Parameter) (θ : UnitAddCircle) :
    Circle.exp (twistAngle p θ)*Circle.exp (twistAngle p θ) =
      phaseCircle (BaseSine.forcing θ +(p.2.2:UnitAddCircle)) := by
  rw [← Circle.exp_add,BaseSine.forcing,← AddCircle.coe_add,phaseCircle_exp]
  congr 1
  unfold twistAngle
  ring

/-- The determinant-one plane map projects to the exact base return,
including the fiber line omitted by the tangent chart. -/
theorem circleLine_step (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (hv : v≠0) :
    circleLine (planeStep p θ v) (planeStep_ne p θ hv) =
      (baseReturn p (θ,circleLine v hv)).2 := by
  apply phaseCircle.injective
  rw [phaseCircle_line]
  change lineUnit ((Circle.exp (twistAngle p θ):ℂ)*planeStretch p.2.1 v) _ =
    phaseCircle (stretch p.2.1 (circleLine v hv)+BaseSine.forcing θ+(p.2.2:UnitAddCircle))
  rw [lineUnit_rotate _ _ (planeStretch_ne p.2.1 hv),lineUnit_stretch p.2.1 v hv,
    twist_doubles,phaseCircle_add,phaseCircle_add]
  have he : phaseCircle (stretch p.2.1 (circleLine v hv)) =
      mobius (stretchParameter p.2.1) (lineUnit v hv) := by
    change phaseCircle (phaseCircle.symm (mobius (stretchParameter p.2.1)
      (phaseCircle (circleLine v hv)))) = _
    rw [phaseCircle.apply_symm_apply,phaseCircle_line]
  simp only [phaseCircle_add,he]
  ac_rfl

def phaseOrbit (p : Parameter) (θ : UnitAddCircle) (n : ℕ) : UnitAddCircle :=
  θ+n • (p.1:UnitAddCircle)

def planeOrbit (p : Parameter) (θ : UnitAddCircle) (v : ℂ) : ℕ→ℂ
  | 0 => v
  | n+1 => planeStep p (phaseOrbit p θ n) (planeOrbit p θ v n)

theorem planeOrbit_ne (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0) (n : ℕ) :
    planeOrbit p θ v n≠0 := by
  induction n with
  | zero => exact hv
  | succ n ih => exact planeStep_ne _ _ ih

theorem wedge_orbit (p : Parameter) (θ : UnitAddCircle) (v w : ℂ) (n : ℕ) :
    wedge (planeOrbit p θ v n) (planeOrbit p θ w n)=wedge v w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planeOrbit,planeOrbit,wedge_step,ih]

theorem baseReturn_planeOrbit (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (hv : v≠0) (n : ℕ) :
    ((baseReturn p)^[n]) (θ,circleLine v hv) =
      (phaseOrbit p θ n,circleLine (planeOrbit p θ v n) (planeOrbit_ne p θ hv n)) := by
  induction n with
  | zero => simp [phaseOrbit,planeOrbit]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    apply Prod.ext
    · change phaseOrbit p θ n+(p.1:UnitAddCircle)=phaseOrbit p θ (n+1)
      simp [phaseOrbit,succ_nsmul,add_comm,add_left_comm]
    · exact (circleLine_step _ _ _ (planeOrbit_ne p θ hv n)).symm

#print axioms planeStep_coordinates
#print axioms wedge_step
#print axioms circleLine_step
#print axioms wedge_orbit
#print axioms baseReturn_planeOrbit

end
end AutonomousStrange.BaseProjective
