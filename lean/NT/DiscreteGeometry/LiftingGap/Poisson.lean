import NT.DiscreteGeometry.LiftingGap.RealFourier

namespace CohnElkies
open MeasureTheory Set Filter FourierTransform Asymptotics TopologicalSpace
open scoped FourierTransform Topology
noncomputable section

def decay {E : Type*} [Norm E] (f : ℝ → E) (b : ℝ) : Prop :=
  f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b))

def phase (r x : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*r*x) : ℂ)*Complex.I)

theorem phase_norm (r x : ℝ) : ‖phase r x‖=1 := by simp [phase,Complex.norm_exp]

theorem phase_re (r x : ℝ) : (phase r x).re=cosine r x := Complex.exp_ofReal_mul_I_re _

theorem phase_im (r x : ℝ) : (phase r x).im=sine r x := Complex.exp_ofReal_mul_I_im _

theorem phase_split (r x y : ℝ) : phase r (x+y)=phase r x*phase r y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero (x : ℝ) : phase 0 x=1 := by simp [phase]

theorem phase_at_zero (r : ℝ) : phase r 0=1 := by simp [phase]

theorem phase_cancel (r x : ℝ) : phase (-r) x*phase r x=1 := by
  unfold phase
  rw [←Complex.exp_add, ←Complex.exp_zero]
  push_cast
  ring

theorem realTransform_zero (f : ℝ → ℝ) : realTransform f 0=∫ t, f t := by
  simp [realTransform,cosine]

theorem realTransform_cont {f : ℝ → ℝ} (hf : Integrable f) (he : Function.Even f) :
    Continuous (realTransform f) := by
  have h := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂ ((integrable_complexify_iff f).2 hf)
  have hB : Continuous (𝓕 (complexify f)) := h
  have hR : (fun x => (𝓕 (complexify f) x).re) = realTransform f := by
    funext x
    rw [complexFourier_even hf he,Complex.ofReal_re]
  rw [← hR]
  exact Complex.continuous_re.comp hB

theorem integrable_of_decay {f : ℝ → ℝ} {b : ℝ} (hb : 1<b)
    (hc : Continuous f) (he : Function.Even f) (hd : decay f b) :
    Integrable f := by
  apply hc.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (g := fun x : ℝ => x^(-b))
  · exact Eventually.of_forall (fun x => by change ‖f x‖=‖f (-x)‖; rw [he x])
  · have h := (isBigO_sup.mp (show f =O[atBot ⊔ atTop] (fun x : ℝ => |x|^(-b)) by
      simpa only [decay,cocompact_eq_atBot_atTop] using hd)).2
    apply h.trans
    apply Filter.EventuallyEq.isBigO
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [abs_of_nonneg hx]
  · exact integrableAtFilter_rpow_atTop_iff.mpr (by linarith)

theorem summable_translates {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {b : ℝ} (hb : 1<b) (hc : Continuous f) (hd : decay f b) (x : ℝ) :
    Summable (fun n : ℤ => ‖f (x+n)‖) := by
  let K : Compacts ℝ := ⟨{x},isCompact_singleton⟩
  let F : C(ℝ,E) := ⟨f,hc⟩
  let g (t : ℝ) := ‖(F.comp (ContinuousMap.addRight t)).restrict K‖
  have hK : g =O[cocompact ℝ] (fun x : ℝ => |x|^(-b)) :=
    isBigO_norm_restrict_cocompact F (by linarith) hd K
  have hsg : Summable (fun n : ℤ => g n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hK.comp_tendsto Int.tendsto_coe_cofinite)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsg
  intro n
  exact ContinuousMap.norm_coe_le_norm ((F.comp (ContinuousMap.addRight n)).restrict K)
    (⟨x,by change x ∈ ({x} : Set ℝ); simp⟩ : K)

theorem modulation_fourier (f : ℝ → ℝ) (r w : ℝ) :
    𝓕 (fun t => phase r t * complexify f t) w = 𝓕 (complexify f) (w-r) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  simp only [smul_eq_mul,phase,←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem poisson_modulated {f : ℝ → ℝ} {b : ℝ} (hb : 1<b) (hc : Continuous f)
    (he : Function.Even f) (hf : Integrable f) (hd : decay f b)
    (hD : decay (realTransform f) b) (r x : ℝ) :
    (∑' m : ℤ, phase r (x+m)*complexify f (x+m)) =
      ∑' n : ℤ, complexify (realTransform f) (n-r)*phase n x := by
  let g (t : ℝ) := phase r t*complexify f t
  have hcG : Continuous g := by unfold g phase complexify; fun_prop
  have hs : Summable (fun n : ℤ => 𝓕 g n) := by
    have hS := summable_translates hb (realTransform_cont hf he) hD (-r)
    apply Summable.of_norm
    convert hS using 1
    funext n
    change ‖𝓕 g n‖=_
    rw [modulation_fourier f r n, complexFourier_even hf he,Complex.norm_real]
    rw [show (n:ℝ)-r = -r+(n:ℝ) by ring]
  have hDg : decay g b := by
    rcases Asymptotics.IsBigO.bound hd with ⟨c,hc⟩
    apply Asymptotics.IsBigO.of_bound c
    filter_upwards [hc] with t ht
    simpa only [g,norm_mul,phase_norm,one_mul,complexify,Complex.norm_real] using ht
  have H := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcG hb hDg hs x
  simp only [g,modulation_fourier,complexFourier_even hf he] at H
  have hPhase (n : ℤ) : fourier n (x : UnitAddCircle) = phase n x := by
    rw [fourier_coe_apply]
    unfold phase
    norm_num
    congr 1
    ring
  simpa only [hPhase] using H

structure OptimalInput (f : ℝ → ℝ) (b : ℝ) : Prop where
  exponent : 1<b
  continuous : Continuous f
  even : Function.Even f
  decay_f : decay f b
  decay_F : decay (realTransform f) b
  positive_zero : 0<f 0
  equal_zero : realTransform f 0=f 0
  sign_f : ∀ x, 1≤|x| → f x≤0
  sign_F : ∀ x, 0≤realTransform f x

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem int_f (h : OptimalInput f b) : Integrable f :=
  integrable_of_decay h.exponent h.continuous h.even h.decay_f

theorem cont_F (h : OptimalInput f b) : Continuous (realTransform f) :=
  realTransform_cont h.int_f h.even

theorem int_F (h : OptimalInput f b) : Integrable (realTransform f) :=
  integrable_of_decay h.exponent h.cont_F (transform_even f) h.decay_F

theorem inverse (h : OptimalInput f b) : realTransform (realTransform f)=f :=
  funext (realTransform_inv h.int_f h.int_F h.continuous h.even)

theorem abs_translates (h : OptimalInput f b) (x : ℝ) :
    Summable (fun n : ℤ => |f (x+n)|) := by
  simpa only [Real.norm_eq_abs] using summable_translates h.exponent h.continuous h.decay_f x

theorem int_zeros (h : OptimalInput f b) {n : ℤ} (hn : n≠0) :
    f n=0 ∧ realTransform f n=0 := by
  have hN := summable_translates h.exponent h.continuous h.decay_f 0
  have hz := poisson_modulated h.exponent h.continuous h.even h.int_f h.decay_f h.decay_F 0 0
  simp only [phase_zero,one_mul,zero_add,sub_zero,phase_at_zero,mul_one] at hz
  let u (n : ℤ) : ℝ := if n=0 then f 0 else 0
  have hu : Summable u := (hasSum_ite_eq 0 (f 0)).summable
  have ha : Summable (fun n : ℤ => f n) := by
    simpa [Real.norm_eq_abs] using hN.of_norm
  have hB := summable_translates h.exponent h.cont_F h.decay_F 0
  have hB' : Summable (fun n : ℤ => realTransform f n) := by
    simpa [Real.norm_eq_abs] using hB.of_norm
  have he : (∑' n : ℤ, f n) = ∑' n : ℤ, realTransform f n := by
    apply Complex.ofReal_injective
    simpa only [complexify, ← Complex.ofReal_tsum] using hz
  have hz' : ∑' n : ℤ, u n = f 0 := (hasSum_ite_eq 0 (f 0)).tsum_eq
  have hNf (j : ℤ) : 0 ≤ u j-f j := by
    by_cases hj : j=0
    · subst j; simp [u]
    · simp only [u,if_neg hj,zero_sub,neg_nonneg]
      apply h.sign_f
      rw [←Int.cast_abs]
      exact_mod_cast (Int.one_le_abs hj)
  have hNF (j : ℤ) : 0 ≤ realTransform f j-u j := by
    by_cases hj : j=0
    · subst j; simp [u,h.equal_zero]
    · simpa only [u,if_neg hj,sub_zero] using h.sign_F j
  have hTsum₁ : 0 ≤ ∑' n : ℤ, (u n-f n) := tsum_nonneg hNf
  have hTsum₂ : 0 ≤ ∑' n : ℤ, (realTransform f n-u n) := tsum_nonneg hNF
  rw [Summable.tsum_sub hu ha,hz'] at hTsum₁
  rw [Summable.tsum_sub hB' hu,hz'] at hTsum₂
  have hOne := (hu.sub ha).le_tsum n (fun j _ => hNf j)
  have hTwo := (hB'.sub hu).le_tsum n (fun j _ => hNF j)
  rw [Summable.tsum_sub hu ha,hz'] at hOne
  rw [Summable.tsum_sub hB' hu,hz'] at hTwo
  simp only [u,if_neg hn,zero_sub] at hOne
  simp only [u,if_neg hn,sub_zero] at hTwo
  have hh' := hNf n
  have hh'' := hNF n
  simp only [u,if_neg hn,zero_sub] at hh'
  simp only [u,if_neg hn,sub_zero] at hh''
  constructor <;> linarith only [hOne,hTwo,hh',hh'',hTsum₁,hTsum₂,he]

theorem sum_F (h : OptimalInput f b) (x : ℝ) :
    (∑' m : ℤ, realTransform f (x+m))=f 0 := by
  have hS := poisson_modulated h.exponent h.cont_F (transform_even f) h.int_F h.decay_F
    (by rw [h.inverse]; exact h.decay_f) 0 x
  simp only [phase_zero,one_mul,sub_zero,h.inverse] at hS
  have hN := summable_translates h.exponent h.continuous h.decay_f 0
  have hS' : Summable (fun n : ℤ => complexify f n*phase n x) := by
      apply Summable.of_norm
      simpa only [norm_mul,phase_norm,mul_one,complexify,Complex.norm_real,zero_add,Real.norm_eq_abs] using hN
  have hTerm (n : ℤ) : complexify f n*phase n x=(if n=0 then (f 0:ℂ) else 0) := by
    by_cases hn : n=0
    · subst n; simp [complexify,phase_zero]
    · simp [complexify,hn,(h.int_zeros hn).1]
  simp_rw [hTerm] at hS
  rw [(hasSum_ite_eq 0 (f 0:ℂ)).tsum_eq] at hS
  apply Complex.ofReal_injective
  simpa only [complexify, ← Complex.ofReal_tsum] using hS

end OptimalInput
end
end CohnElkies
