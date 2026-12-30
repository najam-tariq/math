import NT.DiscreteGeometry.LiftingGap.Tail
import NT.DiscreteGeometry.LiftingGap.Poisson

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

theorem kernel_identity (r t : ℝ) :
    kernel r t= (2*Real.pi^2*r^2*t^2)*squaredSinc (r*t) := by
  have h := scale_mul_sinc (r*t)
  unfold scale sinSq at h
  unfold kernel cosine
  rw [show 2*Real.pi*r*t=2*(Real.pi*(r*t)) by ring,Real.cos_two_mul]
  nlinarith only [h,Real.sin_sq_add_cos_sq (Real.pi*(r*t))]

theorem kernel_quotient {r : ℝ} (hr : r≠0) (t : ℝ) :
    kernel r t/r^2=(2*Real.pi^2*t^2)*squaredSinc (r*t) := by
  rw [kernel_identity]
  field_simp [hr]

theorem spline_infinite_second_moment :
    ¬ Integrable (fun t => t^2*|splineTransform t|) := by
  intro hi
  let M := 2*Real.pi^2*(∫ t,t^2*|splineTransform t|)
  have hM : 0 ≤ M := by
    have h : 0 ≤ (∫ t,t^2*|splineTransform t|) :=
      integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    unfold M
    positivity
  let r := 1/(24*(M+3))
  have hr : 0<r := by unfold r; positivity
  have hi' : r≤1 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith only [hM]
  have hI : Integrable (fun t => splineTransform t*kernel r t) := by
    have h₁ := spline_remainder_integrable r
    have h₂ : Integrable (fun t => leading t*kernel r t) := by
      apply integrable_mul_kernel
      apply squaredSinc_integrable.mul_bdd (c := 2)
        (by unfold sinSq; fun_prop)
      exact Eventually.of_forall fun t => by
        have h := sinSq_bdd t
        have hs := pow_le_pow_left₀ h.1 h.2 2
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [sq_nonneg (sinSq t)]
    convert h₁.add h₂ using 1
    funext t
    dsimp
    ring
  have hdom (t : ℝ) : splineTransform t*kernel r t≤ (2*Real.pi^2*r^2)*(t^2*|splineTransform t|) := by
    calc
      _ ≤ |splineTransform t| *kernel r t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (kernel_nonneg _ _)
      _ ≤ |splineTransform t| *(2*Real.pi^2*r^2*t^2) :=
        mul_le_mul_of_nonneg_left (kernel_le _ _) (abs_nonneg _)
      _ = _ := by ring
  have hu := integral_mono hI (hi.const_mul (2*Real.pi^2*r^2)) hdom
  rw [integral_const_mul] at hu
  have hu' : (∫ t,splineTransform t*kernel r t)≤M*r^2 := by unfold M; nlinarith only [hu]
  have hc := (abs_le.mp (spline_tail_correction hr.le hi')).1
  have hprod : (M+3)*r = 1/24 := by unfold r; field_simp [show M+3≠0 by positivity]
  have h := congrArg (fun x : ℝ => x*r) hprod
  nlinarith only [hc,hu',h,hr]

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem transform_le_zero_value (h : OptimalInput f b) (r : ℝ) :
    realTransform f r≤f 0 := by
  have hs := summable_translates h.exponent h.cont_F h.decay_F r
  have hS : Summable (fun n : ℤ => realTransform f (r+n)) := hs.of_norm
  have h0 := hS.le_tsum 0 (fun j _ => h.sign_F (r+j))
  simpa only [Int.cast_zero,add_zero,h.sum_F r] using h0

theorem diff_transform (h : OptimalInput f b) (r : ℝ) :
    (∫ t,f t*kernel r t) = f 0-realTransform f r := by
  simp only [kernel,mul_sub,mul_one]
  rw [integral_sub h.int_f (integrable_mul_cosine h.int_f r)]
  rw [←realTransform_zero,h.equal_zero]
  rfl

theorem abs_moment_integrable (h : OptimalInput f b) :
    Integrable (fun t => t^2*|f t|) := by
  let fpos (t : ℝ) := max (f t) 0
  let fneg (t : ℝ) := max (-f t) 0
  let P (t : ℝ) := fpos t*t^2
  let R (t : ℝ) := fneg t*t^2
  have hcF := h.continuous
  have hPc : Continuous P := by unfold P fpos; fun_prop
  have hRc : Continuous R := by unfold R fneg; fun_prop
  have hR0 (t : ℝ) : 0 ≤ R t := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hP0 (t : ℝ) : 0 ≤ P t := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hPi : Integrable P := by
    apply hPc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    intro t ht
    by_contra! hn
    have habs : 1 ≤ |t| := by
      apply le_of_not_gt
      intro hw
      exact hn ⟨(abs_lt.mp hw).1.le,(abs_lt.mp hw).2.le⟩
    exact ht (by simp [P,fpos,max_eq_right (h.sign_f t habs)])
  have hPbase : Integrable fpos := h.int_f.pos_part
  have hRbase : Integrable fneg := h.int_f.neg.pos_part
  have hDiff (t : ℝ) : f t=fpos t-fneg t := by
    by_cases hn : 0 ≤ f t
    · simp [fpos,fneg,max_eq_left hn,max_eq_right (neg_nonpos.2 hn)]
    · have hn' : f t ≤ 0 := le_of_not_ge hn
      simp [fpos,fneg,max_eq_right hn',max_eq_left (neg_nonneg.2 hn')]
  have hnonneg (r : ℝ) : 0 ≤ ∫ t,f t*kernel r t := by
    rw [h.diff_transform]
    exact sub_nonneg.2 (h.transform_le_zero_value r)
  have hi (r : ℝ) (hr : r≠0) :
      Integrable (fun t => R t*squaredSinc (r*t)) ∧
      (∫ t,R t*squaredSinc (r*t)) ≤ ∫ t,P t := by
    let c := 2*Real.pi^2*r^2
    have hc : 0<c := by unfold c; positivity
    have hK (t : ℝ) : fneg t*kernel r t = c*(R t*squaredSinc (r*t)) := by
      rw [kernel_identity]
      unfold c R
      ring
    have hJ (t : ℝ) : fpos t*kernel r t = c*(P t*squaredSinc (r*t)) := by
      rw [kernel_identity]
      unfold c P
      ring
    have hI₁ := integrable_mul_kernel hRbase r
    have hI₂ := integrable_mul_kernel hPbase r
    simp_rw [hK] at hI₁
    simp_rw [hJ] at hI₂
    have hL : Integrable (fun t => R t*squaredSinc (r*t)) := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') (fun t => R t*squaredSinc (r*t))).1 hI₁
    have hM : Integrable (fun t => P t*squaredSinc (r*t)) := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') (fun t => P t*squaredSinc (r*t))).1 hI₂
    refine ⟨hL,?_⟩
    have hineq : (∫ t,R t*squaredSinc (r*t)) ≤ ∫ t,P t*squaredSinc (r*t) := by
      have hh := hnonneg r
      have he (t : ℝ) : f t*kernel r t=(fpos t*kernel r t)-(fneg t*kernel r t) := by
        rw [hDiff t,sub_mul]
      simp_rw [he,hK,hJ] at hh
      rw [integral_sub hI₂ hI₁,integral_const_mul,integral_const_mul,sub_nonneg] at hh
      exact (mul_le_mul_iff_of_pos_left hc).1 hh
    exact hineq.trans (integral_mono hM hPi (fun t =>
      mul_le_of_le_one_right (hP0 t) (squaredSinc_bdd _).2))
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hrpos (n : ℕ) : 0<r n := by unfold r; positivity
  let G (n : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (R t*squaredSinc (r n*t))
  have hG (n : ℕ) : Measurable (G n) :=
    ENNReal.measurable_ofReal.comp (hRc.mul (squaredSinc_cont.comp (by fun_prop))).measurable
  have hGlim (t : ℝ) : Tendsto (fun n => G n t) atTop (𝓝 (ENNReal.ofReal (R t))) := by
    have harg : Tendsto (fun n => r n*t) atTop (𝓝 0) := by simpa using hrt.mul_const t
    have hS := squaredSinc_cont.continuousAt.tendsto.comp harg
    have hS' : Tendsto (fun n => squaredSinc (r n*t)) atTop (𝓝 1) := by
      simpa [squaredSinc] using hS
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := R t)).mul hS')
  have hbnd (n : ℕ) : (∫⁻ t,G n t) ≤ ENNReal.ofReal (∫ t,P t) := by
    have H := hi (r n) (hrpos n).ne'
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal H.1
      (Eventually.of_forall fun t => mul_nonneg (hR0 t) (squaredSinc_nonneg _))]
    exact ENNReal.ofReal_le_ofReal H.2
  have hFatou := lintegral_liminf_le (μ := volume) hG
  simp_rw [(hGlim _).liminf_eq] at hFatou
  have hh : (∫⁻ t,ENNReal.ofReal (R t)) < ⊤ := by
    exact lt_of_le_of_lt (hFatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hbnd).frequently))
      ENNReal.ofReal_lt_top
  have hRi : Integrable R := by
    refine ⟨hRc.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hR0 _)]
    exact hh
  have he (t : ℝ) : t^2*|f t|=P t+R t := by
    by_cases hn : 0 ≤ f t
    · simp [P,R,fpos,fneg,abs_of_nonneg hn,max_eq_left hn, max_eq_right (neg_nonpos.2 hn),mul_comm]
    · have hn' : f t≤0 := le_of_not_ge hn
      simp [P,R,fpos,fneg,abs_of_nonpos hn',max_eq_right hn', max_eq_left (neg_nonneg.2 hn'),mul_comm]
  simpa only [he] using hPi.add hRi

#print axioms abs_moment_integrable
end OptimalInput
end
end CohnElkies
