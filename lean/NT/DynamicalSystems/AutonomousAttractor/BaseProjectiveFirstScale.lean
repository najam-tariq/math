import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberDerivative

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped Topology
noncomputable section

/-- Squared vertical weight of a line, defined on the projective circle
without choosing a sign for a unit representative. -/
def verticalWeight (x : UnitAddCircle) : ℝ :=
  (1-((phaseCircle x : Circle) : ℂ).re)/2

theorem verticalWeight_continuous : Continuous verticalWeight :=
  (continuous_const.sub
    (Complex.continuous_re.comp (continuous_subtype_val.comp phaseCircle.continuous))).div_const _

theorem verticalWeight_circleLine (v : ℂ) (hv : v≠0) :
    verticalWeight (circleLine v hv) = v.im^2/‖v‖^2 := by
  rw [verticalWeight,phaseCircle_line,coe_lineUnit,Complex.div_re,
    Complex.normSq_conj,← Complex.normSq_eq_norm_sq]
  simp only [Complex.conj_re,Complex.conj_im]
  have h : Complex.normSq v ≠ 0 := (Complex.normSq_pos.mpr hv).ne'
  have hR := Complex.normSq_apply v
  field_simp [h]
  nlinarith only [hR]

theorem unitVector_parts (x : ℝ) :
    (unitVector x).re=Real.cos (Real.pi*x) ∧ (unitVector x).im=Real.sin (Real.pi*x) := by
  simp only [unitVector,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,and_self]

theorem verticalWeight_coe (x : ℝ) :
    verticalWeight (x:UnitAddCircle)=Real.sin (Real.pi*x)^2 := by
  rw [← circleLine_unitVector x,verticalWeight_circleLine,
    (unitVector_parts x).2,show ‖unitVector x‖=1 from Circle.norm_coe _]
  norm_num

def scaleAnisotropy (b : ℝ) (hb : 0<b) : Pos := ⟨b^2,by positivity⟩

/-- The initial expanding arc about the horizontal line. -/
def firstExpanding (b : ℝ) : Set UnitAddCircle := {x | verticalWeight x  ≤  (b⁻¹)^6}

/-- The closed contracting arc, disjoint from the initial expanding arc
for b>1. -/
def firstContracting (b : ℝ) : Set UnitAddCircle := {x | (b⁻¹)^2  ≤  verticalWeight x}

def firstCritical (b τ : ℝ) : Set UnitAddCircle :=
  {θ | |Real.cos (Real.pi*(BaseSine.sine θ+τ))| < 3/b}

theorem firstScale_closed_regions (b : ℝ) (hb : 1<b) :
    IsClosed (firstExpanding b) ∧ IsClosed (firstContracting b) ∧
    (firstExpanding b).Nonempty ∧ (firstContracting b).Nonempty ∧
    Disjoint (firstExpanding b) (firstContracting b) := by
  have hi : 0<b⁻¹ := inv_pos.mpr (by linarith)
  have hi₁ : b⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr hb
  have hs : (b⁻¹)^6 < (b⁻¹)^2 := calc
    _ = (b⁻¹)^2*(b⁻¹)^4 := by ring
    _ < (b⁻¹)^2*1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hi.le hi₁ (by decide : (4:ℕ) ≠ 0))
      (sq_pos_of_pos hi)
    _ = _ := by ring
  refine ⟨isClosed_le verticalWeight_continuous continuous_const,
    isClosed_le continuous_const verticalWeight_continuous,?_ ,?_,?_⟩
  · refine ⟨((0:ℝ):UnitAddCircle),?_⟩
    change verticalWeight ((0:ℝ):UnitAddCircle) ≤ (b⁻¹)^6
    rw [verticalWeight_coe,mul_zero,Real.sin_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  · refine ⟨((1/2:ℝ):UnitAddCircle),?_⟩
    change (b⁻¹)^2 ≤ verticalWeight ((1/2:ℝ):UnitAddCircle)
    rw [verticalWeight_coe,show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two,one_pow]
    exact pow_le_one₀ hi.le hi₁.le
  · exact Set.disjoint_left.mpr (fun x hE hC => hs.not_ge (hC.trans hE))

theorem orbitCurve_one (p : Parameter) (θ : UnitAddCircle) (x : ℝ) :
    orbitCurve p θ 1 x = planeStep p θ (unitVector x) := by
  simp [orbitCurve,planeOrbit,phaseOrbit]

theorem scaledJacobian_den (b : ℝ) (hb : 0<b) (α τ : ℝ) (θ : UnitAddCircle) (x : ℝ) :
    ‖orbitCurve (α,scaleAnisotropy b hb,τ) θ 1 x‖^2 =
      (b⁻¹)^4*Real.cos (Real.pi*x)^2+b^4*Real.sin (Real.pi*x)^2 := by
  rw [orbitCurve_one,planeStep,norm_mul,Circle.norm_coe,one_mul,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,planeStretch,scaleAnisotropy,unitVector_parts,inv_pow]
  ring

/-- Explicit one-step fiber estimates for the actual projective return.
They are stated at every real representative, including chart seams. -/
theorem firstScale_fiber_derivative (b : ℝ) (hb : 0<b) (h₄ : 4 ≤ b)
    (α τ : ℝ) (θ : UnitAddCircle) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (angularLift (α,scaleAnisotropy b hb,τ) θ 1 x) d x ∧
      (b⁻¹)^5<d ∧ d<b^5 ∧
      ((x:UnitAddCircle)∈firstExpanding b → b<d) ∧
      ((x:UnitAddCircle)∈firstContracting b → d<b⁻¹) := by
  let c := Real.cos (Real.pi*x)
  let s := Real.sin (Real.pi*x)
  let D := (b⁻¹)^4*c^2+b^4*s^2
  have hden : ‖orbitCurve (α,scaleAnisotropy b hb,τ) θ 1 x‖^2 = D :=
    scaledJacobian_den b hb α τ θ x
  have hD : 0<D := by
    rw [← hden]
    exact pow_pos (norm_pos_iff.mpr (orbitCurve_ne _ _ _ _)) _
  have hc : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have hi : 0<b⁻¹ := inv_pos.mpr hb
  have hi₄ : b⁻¹ ≤ 1/4 := by rw [← one_div]; exact (div_le_iff₀ hb).mpr (by linarith)
  have hi₁ : b⁻¹<1 := by linarith
  have hpow : (b⁻¹)^4 ≤ b^4 := by
    gcongr
    linarith
  have hsmall : (b⁻¹)^4 ≤ D := calc
    _ = (b⁻¹)^4*c^2+(b⁻¹)^4*s^2 := by rw [← mul_add,hc,mul_one]
    _  ≤  _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
  have hlarge : D ≤ b^4 := calc
    _  ≤  b^4*c^2+b^4*s^2 := add_le_add (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (le_refl _)
    _ = _ := by rw [← mul_add,hc,mul_one]
  have hlo : (b⁻¹)^4 ≤ D⁻¹ := by
    simpa only [inv_pow] using (inv_anti₀ hD hlarge)
  have hhi : D⁻¹ ≤ b^4 := by
    simpa only [inv_pow,inv_inv] using (inv_anti₀ (pow_pos hi 4) hsmall)
  refine ⟨D⁻¹, hden ▸ angularLift_deriv _ _ _ _, ?_, ?_, ?_, ?_⟩
  · apply lt_of_lt_of_le _ hlo
    rw [pow_succ]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hi₁ (pow_pos hi 4)
  · apply lt_of_le_of_lt hhi
    rw [pow_succ]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (show 1<b by linarith) (pow_pos hb 4)
  · intro hE
    change verticalWeight (x:UnitAddCircle) ≤ (b⁻¹)^6 at hE
    rw [verticalWeight_coe] at hE
    have hs : s^2 ≤ (b⁻¹)^6 := hE
    have hc' : c^2 ≤ 1 := by linarith only [hc,sq_nonneg s]
    have h1 : D ≤ (b⁻¹)^4+(b⁻¹)^2 := calc
      _  ≤  (b⁻¹)^4*1+b^4*(b⁻¹)^6 := add_le_add
        (mul_le_mul_of_nonneg_left hc' (pow_nonneg hi.le _))
        (mul_le_mul_of_nonneg_left hs (pow_nonneg hb.le _))
      _ = _ := by field_simp [hb.ne']
    have h2 : (b⁻¹)^4 ≤ (b⁻¹)^2 := by
      have hp : (b⁻¹)^2 ≤ 1 := by
        nlinarith [mul_nonneg hi.le (sub_nonneg.mpr hi₁.le)]
      calc
        _ = (b⁻¹)^2*(b⁻¹)^2 := by ring
        _  ≤  (b⁻¹)^2*1 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ = _ := by ring
    have h3 : D<b⁻¹ := by nlinarith only [h1,h2,mul_pos hi (show 0<1-2*b⁻¹ by linarith)]
    simpa only [inv_inv] using inv_strictAnti₀ hD h3
  · intro hC
    change (b⁻¹)^2 ≤ verticalWeight (x:UnitAddCircle) at hC
    rw [verticalWeight_coe] at hC
    have hs : (b⁻¹)^2 ≤ s^2 := hC
    have h1 : b^2 ≤ D := calc
      _ = b^4*(b⁻¹)^2 := by field_simp [hb.ne']
      _  ≤  b^4*s^2 := mul_le_mul_of_nonneg_left hs (pow_nonneg hb.le _)
      _  ≤  _ := le_add_of_nonneg_left (by positivity)
    have h2 : b<D := (by nlinarith only [mul_pos hb (show 0<b-1 by linarith)] : b<b^2).trans_le h1
    exact inv_strictAnti₀ hb h2

/-- Phases away from the initial critical set send fibers on or outside
the expanding boundary strictly into the contracting arc (the first-scale
trapping condition for the literal sine-forced map). -/
theorem firstScale_trapping_of_weight (b : ℝ) (hb : 0<b) (h₄ : 4 ≤ b)
    (α τ : ℝ) (θ x : UnitAddCircle) (hθ : θ∉firstCritical b τ)
    (hx : (b⁻¹)^6 ≤ verticalWeight x) :
    (b⁻¹)^2<verticalWeight (baseReturn (α,scaleAnisotropy b hb,τ) (θ,x)).2 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let w := planeStretch p.2.1 (unitVector u)
  let z := planeStep p θ (unitVector u)
  let t := twistAngle p θ
  have hi : 0<b⁻¹ := inv_pos.mpr hb
  have hi₁ : b⁻¹<1 := (inv_lt_one₀ hb).mpr (by linarith)
  have hsin : (b⁻¹)^3 ≤ |Real.sin (Real.pi*u)| := by
    rw [verticalWeight_coe] at hx
    have he : ((b⁻¹)^3)^2=(b⁻¹)^6 := by ring
    have hh : ((b⁻¹)^3)^2 ≤ Real.sin (Real.pi*u)^2 := by rwa [he]
    simpa only [abs_of_nonneg (pow_nonneg hi.le _)] using sq_le_sq.mp hh
  have hwx : |w.re| ≤ (b⁻¹)^2 := by
    change |(b^2)⁻¹*(unitVector u).re| ≤ _
    rw [(unitVector_parts u).1,abs_mul,← inv_pow,abs_of_nonneg (pow_nonneg hi.le _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hi.le _)
  have hwy : b⁻¹ ≤ |w.im| := by
    change b⁻¹ ≤ |b^2*(unitVector u).im|
    rw [(unitVector_parts u).2,abs_mul,abs_of_nonneg (sq_nonneg b)]
    calc
      _ = b^2*(b⁻¹)^3 := by field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsin (sq_nonneg b)
  have hnorm : ‖z‖=‖w‖ := by
    change ‖(Circle.exp t:ℂ)*w‖=_
    rw [norm_mul,Circle.norm_coe,one_mul]
  have hnorm' : ‖z‖<2*|w.im| := by
    rw [hnorm]
    have hsmall : (b⁻¹)^2<b⁻¹ := by nlinarith only [mul_pos hi (sub_pos.mpr hi₁)]
    linarith only [Complex.norm_le_abs_re_add_abs_im w,hwx,hsmall,hwy]
  have hcos : 3/b ≤ |Real.cos t| := le_of_not_gt hθ
  have hmain : (3/b)*|w.im| ≤ |Real.cos t*w.im| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
  have herror : |Real.sin t*w.re|≤(b⁻¹)*|w.im| := by
    rw [abs_mul]
    calc
      _  ≤  1*|w.re| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _  ≤  (b⁻¹)^2 := by rwa [one_mul]
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hwy hi.le
  have him : z.im=Real.cos t*w.im+Real.sin t*w.re := (planeStep_coordinates p θ _).2
  have htri : |Real.cos t*w.im| ≤ |z.im|+|Real.sin t*w.re| := by
    simpa only [him,add_sub_cancel_right] using abs_sub z.im (Real.sin t*w.re)
  have hin : (b⁻¹)*‖z‖ < |z.im| := by
    have htwo := mul_lt_mul_of_pos_left hnorm' hi
    rw [div_eq_mul_inv,mul_assoc] at hmain
    linarith only [htwo,hmain,herror,htri]
  have hz : z≠0 := planeStep_ne p θ (unitVector_ne u)
  have hsq : ((b⁻¹)*‖z‖)^2<z.im^2 := by
    apply sq_lt_sq.mpr
    rwa [abs_of_nonneg (mul_nonneg hi.le (norm_nonneg _))]
  rw [← circleLine_unitVector u, ← circleLine_step p θ, verticalWeight_circleLine]
  exact (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mpr (by simpa only [mul_pow] using hsq)

theorem firstScale_trapping (b : ℝ) (hb : 0<b) (h₄ : 4 ≤ b)
    (α τ : ℝ) (θ x : UnitAddCircle) (hθ : θ∉firstCritical b τ)
    (hx : x∉firstExpanding b) :
    (b⁻¹)^2<verticalWeight (baseReturn (α,scaleAnisotropy b hb,τ) (θ,x)).2 :=
  firstScale_trapping_of_weight b hb h₄ α τ θ x hθ (le_of_lt (lt_of_not_ge hx))

#print axioms firstScale_trapping_of_weight
#print axioms firstScale_fiber_derivative
#print axioms firstScale_trapping
#print axioms firstScale_closed_regions

end
end AutonomousStrange.BaseProjective
