import NT.DiscreteGeometry.LiftingGap.Tent

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def sinSq (x : ℝ) : ℝ := Real.sin (Real.pi*x)^2
def scale (x : ℝ) : ℝ := (Real.pi*x)^2
def splineTransform (x : ℝ) : ℝ :=
  (3/2)*(1+(2/3)*scale x)*(squaredSinc x)^2 -
    (1+scale x+(8/15)*(scale x)^2)*(squaredSinc x)^3
def leading (x : ℝ) : ℝ := squaredSinc x*(sinSq x-(8/15)*(sinSq x)^2)
def kernel (ε x : ℝ) : ℝ := 1-cosine ε x

theorem sinSq_bdd (x : ℝ) : 0 ≤ sinSq x ∧ sinSq x ≤ 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have h := sq_le_sq.mpr
    (show |Real.sin (Real.pi*x)| ≤ |(1:ℝ)| by simpa using Real.abs_sin_le_one (Real.pi*x))
  simpa [sinSq] using h

theorem squaredSinc_bdd (x : ℝ) : 0 ≤ squaredSinc x ∧ squaredSinc x ≤ 1 := by
  refine ⟨squaredSinc_nonneg _,?_⟩
  have h := sq_le_sq.mpr
    (show |Real.sinc (Real.pi*x)| ≤ |(1:ℝ)| by simpa using Real.abs_sinc_le_one (Real.pi*x))
  simpa [squaredSinc] using h

theorem scale_mul_sinc (x : ℝ) : scale x*squaredSinc x=sinSq x := by
  by_cases h : x=0
  · subst x; simp [scale,squaredSinc,sinSq]
  · unfold scale squaredSinc sinSq
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' h),div_pow]
    field_simp [Real.pi_pos.ne',h]

theorem leading_poly (x : ℝ) :
    sinSq x-(8/15)*(sinSq x)^2 = 3/10-(7/30)*cosine 1 x-(1/15)*cosine 2 x := by
  have h₁ : cosine 1 x = 1-2*sinSq x := by
    unfold cosine sinSq
    rw [show 2*Real.pi*(1:ℝ)*x = 2*(Real.pi*x) by ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*x)]
  have h₂ : cosine 2 x=2*(cosine 1 x)^2-1 := by
    unfold cosine
    rw [show 2*Real.pi*(2:ℝ)*x = 2*(2*Real.pi*1*x) by ring,Real.cos_two_mul]
  rw [h₂,h₁]
  ring

theorem cos_product (a b x : ℝ) :
    cosine a x*cosine b x=(cosine (a+b) x+cosine (a-b) x)/2 := by
  unfold cosine
  rw [show 2*Real.pi*(a+b)*x=2*Real.pi*a*x+2*Real.pi*b*x by ring,
    show 2*Real.pi*(a-b)*x=2*Real.pi*a*x-2*Real.pi*b*x by ring,Real.cos_add,Real.cos_sub]
  ring

theorem integrable_mul_kernel {f : ℝ → ℝ} (hf : Integrable f) (ε : ℝ) :
    Integrable (fun t => f t*kernel ε t) := by
  simpa [kernel, mul_sub] using hf.sub (integrable_mul_cosine hf ε)

theorem kernel_eval (ε n : ℝ) :
    (∫ t, (squaredSinc t*cosine n t)*kernel ε t) =
      tent n-(tent (n+ε)+tent (n-ε))/2 := by
  have h1 := integrable_mul_cosine squaredSinc_integrable n
  have h2 := integrable_mul_cosine h1 ε
  have h3 := integrable_mul_cosine squaredSinc_integrable (n+ε)
  have h4 := integrable_mul_cosine squaredSinc_integrable (n-ε)
  simp only [kernel,mul_sub,mul_one]
  rw [integral_sub h1 h2]
  have hprod : (fun t => squaredSinc t * cosine n t * cosine ε t) =
    fun t => (squaredSinc t*cosine (n+ε) t+squaredSinc t*cosine (n-ε) t)/2 := by
    funext t
    rw [mul_assoc,cos_product]
    ring
  rw [hprod,integral_div,integral_add h3 h4]
  change realTransform squaredSinc n - (realTransform squaredSinc (n+ε) +
    realTransform squaredSinc (n-ε))/2 = _
  simp only [squaredSinc_transform]

theorem omitted_linear_term {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∫ t, leading t*kernel ε t) = (5/12)*ε := by
  have i₀ : Integrable (fun t => squaredSinc t*kernel ε t) :=
    integrable_mul_kernel squaredSinc_integrable ε
  have i₁ := integrable_mul_kernel (integrable_mul_cosine squaredSinc_integrable 1) ε
  have i₂ := integrable_mul_kernel (integrable_mul_cosine squaredSinc_integrable 2) ε
  have e (t : ℝ) : leading t*kernel ε t =
      (3/10)*(squaredSinc t*kernel ε t) -
      (7/30)*((squaredSinc t*cosine 1 t)*kernel ε t) -
      (1/15)*((squaredSinc t*cosine 2 t)*kernel ε t) := by
    unfold leading
    rw [leading_poly]
    ring
  simp_rw [e]
  let f₀ (t : ℝ) := (3/10)*(squaredSinc t*kernel ε t)
  let f₁ (t : ℝ) := (7/30)*((squaredSinc t*cosine 1 t)*kernel ε t)
  let f₂ (t : ℝ) := (1/15)*((squaredSinc t*cosine 2 t)*kernel ε t)
  have hf₀ : Integrable f₀ := i₀.const_mul _
  have hf₁ : Integrable f₁ := i₁.const_mul _
  have hf₂ : Integrable f₂ := i₂.const_mul _
  change (∫ t, (f₀-f₁) t-f₂ t)=_
  rw [integral_sub (hf₀.sub hf₁) hf₂]
  change (∫ t, f₀ t-f₁ t)-(∫ t, f₂ t)=_
  rw [integral_sub hf₀ hf₁]
  simp only [f₀,f₁,f₂,integral_const_mul]
  have e0 := kernel_eval ε 0
  simp only [cosine,mul_zero,zero_mul,Real.cos_zero,mul_one,zero_add,zero_sub,tent_even ε] at e0
  rw [e0,kernel_eval ε 1,kernel_eval ε 2]
  unfold tent
  have hA : 0 ≤ 1-ε := by linarith
  have hB : 0 ≤ 2-ε := by linarith
  simp only [abs_zero,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),abs_of_nonneg hε,
    max_eq_left hA,abs_one,sub_self,max_self,
    abs_of_nonneg (show 0 ≤ 1+ε by linarith),abs_of_nonneg hA,
    abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),abs_of_nonneg (show 0 ≤ 2+ε by linarith),
    abs_of_nonneg hB,
    max_eq_right (show 1-(1+ε) ≤ 0 by linarith),
    max_eq_left (show 0 ≤ 1-(1-ε) by linarith),
    max_eq_right (show 1-(2:ℝ) ≤ 0 by norm_num),
    max_eq_right (show 1-(2+ε) ≤ 0 by linarith),
    max_eq_right (show 1-(2-ε) ≤ 0 by linarith)]
  ring

theorem remainder_eq (t : ℝ) :
    splineTransform t-leading t =
      (squaredSinc t)^2*((3/2)-squaredSinc t-sinSq t) := by
  unfold splineTransform leading
  rw [←scale_mul_sinc]
  ring

theorem kernel_nonneg (ε x : ℝ) : 0 ≤ kernel ε x := sub_nonneg.2 (Real.cos_le_one _)

theorem kernel_le (ε x : ℝ) : kernel ε x ≤ 2*Real.pi^2*ε^2*x^2 := by
  unfold kernel cosine
  rw [show 2*Real.pi*ε*x = 2*(Real.pi*ε*x) by ring,Real.cos_two_mul]
  have h := sq_le_sq.2 (Real.abs_sin_le_abs (x := Real.pi*ε*x))
  nlinarith only [h,Real.sin_sq_add_cos_sq (Real.pi*ε*x)]

theorem spline_remainder_integrable (ε : ℝ) :
    Integrable (fun t => (splineTransform t-leading t)*kernel ε t) := by
  apply Integrable.mono' (g := fun t => (3*ε^2)*squaredSinc t)
    (squaredSinc_integrable.const_mul _) (by
      simp_rw [remainder_eq]
      unfold squaredSinc sinSq kernel cosine
      fun_prop)
  refine Eventually.of_forall fun t => ?_
  have hS := squaredSinc_bdd t
  have hs := sinSq_bdd t
  have hQ : |(3/2:ℝ)-squaredSinc t-sinSq t| ≤ 3/2 := by
    apply abs_le.2
    constructor <;> linarith [hS.1,hS.2,hs.1,hs.2]
  rw [Real.norm_eq_abs,remainder_eq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (kernel_nonneg ε t)]
  calc
    _  ≤  (squaredSinc t)^2 * (3/2) * (2*Real.pi^2*ε^2*t^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)) (kernel_le ε t)
        (kernel_nonneg ε t) (by positivity)
    _ = (3*ε^2)*(scale t*squaredSinc t)*squaredSinc t := by unfold scale; ring
    _  ≤  _ := by
      rw [scale_mul_sinc]
      have hm := mul_le_of_le_one_right (show 0 ≤ 3*ε^2 by positivity) hs.2
      exact mul_le_mul_of_nonneg_right hm hS.1

theorem spline_tail_correction {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1) :
    |(∫ t, splineTransform t*kernel ε t) - (5/12)*ε|  ≤  3*ε^2 := by
  rw [←omitted_linear_term hε h1]
  have hI : Integrable (fun t => leading t*kernel ε t) := by
    apply integrable_mul_kernel
    unfold leading
    apply squaredSinc_integrable.mul_bdd (c := 2)
      (by unfold sinSq; fun_prop)
    exact Eventually.of_forall fun t => by
      have h := sinSq_bdd t
      have hh := pow_le_pow_left₀ h.1 h.2 2
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [sq_nonneg (sinSq t)]
  have hE := spline_remainder_integrable ε
  have hQ (t : ℝ) : splineTransform t*kernel ε t =
      (splineTransform t-leading t)*kernel ε t+leading t*kernel ε t := by ring
  simp_rw [hQ]
  rw [integral_add hE hI,add_sub_cancel_right]
  have hin : (∫ t, squaredSinc t)=1 := by
    have h := squaredSinc_transform 0
    simpa [realTransform,cosine,tent] using h
  -- Use the explicit integrable majorant also for the integral norm.
  have hb (t : ℝ) :
      ‖(splineTransform t-leading t)*kernel ε t‖  ≤  (3*ε^2)*squaredSinc t := by
    have hS := squaredSinc_bdd t
    have hs := sinSq_bdd t
    have hQ : |(3/2:ℝ)-squaredSinc t-sinSq t| ≤ 3/2 := by
      apply abs_le.2
      constructor <;> linarith [hS.1,hS.2,hs.1,hs.2]
    rw [Real.norm_eq_abs,remainder_eq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (kernel_nonneg ε t)]
    calc
      _  ≤  (squaredSinc t)^2 * (3/2) * (2*Real.pi^2*ε^2*t^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)) (kernel_le ε t)
          (kernel_nonneg ε t) (by positivity)
      _ = (3*ε^2)*(scale t*squaredSinc t)*squaredSinc t := by unfold scale; ring
      _  ≤  _ := by
        rw [scale_mul_sinc]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hs.2) hS.1
  have hB := (norm_integral_le_integral_norm (f := fun t => (splineTransform t-leading t)*kernel ε t)).trans
    (integral_mono hE.norm (squaredSinc_integrable.const_mul _) hb)
  rw [integral_const_mul,hin,mul_one,Real.norm_eq_abs] at hB
  exact hB

#print axioms spline_tail_correction
end
end CohnElkies
