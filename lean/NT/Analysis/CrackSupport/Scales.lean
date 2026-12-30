import Mathlib

namespace MumfordShah

open Filter Real
open scoped Topology

noncomputable def dyadicScale (j : ℕ) : ℝ := 2^(j+10)
noncomputable def fidelity (t : ℝ) : ℝ := t^2
noncomputable def contrast (t : ℝ) : ℝ := exp (-t/4)
noncomputable def notchHalfHeight (t : ℝ) : ℝ := (fidelity t ^ 6)⁻¹
noncomputable def gap (t : ℝ) : ℝ := contrast t / (100*fidelity t)
noncomputable def collarError (t : ℝ) : ℝ := (1 + t^4 + t^2)*exp (-2*t)
noncomputable def datumError (t : ℝ) : ℝ := fidelity t^2*contrast t*notchHalfHeight t

theorem dyadicScale_diverges : Tendsto dyadicScale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).comp (tendsto_add_atTop_nat 10)

theorem fidelity_diverges : Tendsto fidelity atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_id |>.congr (fun t => (pow_two t).symm)

theorem power_exp_decays (n : ℕ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun t : ℝ => t^n*exp (-a*t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop ha : Tendsto (fun t : ℝ => a*t) atTop atTop)
  have hf := h.const_mul (a^n)⁻¹
  rw [mul_zero] at hf
  apply hf.congr
  intro t
  change (a^n)⁻¹*((a*t)^n*exp (-(a*t))) = t^n*exp (-a*t)
  rw [mul_pow,show -(a*t)=-a*t by ring]
  field_simp [pow_ne_zero _ ha.ne']

theorem collar_error_small :
    Tendsto (fun t => collarError t / gap t) atTop (𝓝 0) := by
  have h2 := power_exp_decays 2 (a:=7/4) (by norm_num)
  have h4 := power_exp_decays 4 (a:=7/4) (by norm_num)
  have h6 := power_exp_decays 6 (a:=7/4) (by norm_num)
  have h := ((h2.add h6).add h4).const_mul (100:ℝ)
  simp only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold collarError gap contrast fidelity
  rw [show -(7/4)*t = -2*t-(-t/4) by ring,exp_sub]
  field_simp [(exp_pos (-t/4)).ne', ht.ne']

theorem datum_error_small :
    Tendsto (fun t => datumError t / gap t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 100/(t^6)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (6:ℕ)≠0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold datumError gap contrast notchHalfHeight fidelity
  field_simp [(exp_pos (-t/4)).ne', ht.ne']

theorem sqrt_gap {t : ℝ} (ht : 0<t) :
    sqrt (gap t) = exp (-(1/8)*t)/(10*t) := by
  apply (sqrt_eq_iff_eq_sq (by unfold gap contrast fidelity; positivity) (by positivity)).mpr
  unfold gap contrast fidelity
  rw [div_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(1/8)*t) = -t/4 by push_cast; ring]
  congr 1; ring

theorem window_scale_decays :
    Tendsto (fun t => fidelity t^3*sqrt (gap t)) atTop (𝓝 0) := by
  have h := (power_exp_decays 5 (a:=1/8) (by norm_num)).div_const (10:ℝ)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [sqrt_gap ht]
  unfold fidelity
  field_simp [ht.ne']

theorem notch_lower_scale_diverges :
    Tendsto (fun t => notchHalfHeight t*((fidelity t)^4)⁻¹ / sqrt (gap t)) atTop atTop := by
  have ht : Tendsto (fun t : ℝ => t^19*exp (-(1/8)*t)/10) atTop (𝓝 0) := by
    simpa using (power_exp_decays 19 (a:=1/8) (by norm_num)).div_const 10
  have hp : ∀ᶠ t : ℝ in atTop, 0<t^19*exp (-(1/8)*t)/10 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  have ht' : Tendsto (fun t : ℝ => t^19*exp (-(1/8)*t)/10) atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨ht,tendsto_principal.mpr hp⟩
  have hInv : Tendsto (fun t : ℝ => (t^19*exp (-(1/8)*t)/10)⁻¹) atTop atTop :=
    ht'.inv_tendsto_nhdsGT_zero
  apply hInv.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h0
  rw [sqrt_gap h0]
  unfold notchHalfHeight fidelity
  field_simp [(exp_pos (-(1/8)*t)).ne',h0.ne']

/-- The two gluing errors are genuinely smaller than the strip gap on the
literal dyadic sequence, while the notch lower bound exceeds any fixed ceiling. -/
theorem simultaneous_scales {C D M : ℝ} (hD : 0<D) :
    ∀ᶠ j : ℕ in atTop,
      0 < gap (dyadicScale j) ∧
      C*(collarError (dyadicScale j)+datumError (dyadicScale j)) < gap (dyadicScale j)/2 ∧
      M < D*(notchHalfHeight (dyadicScale j)*((fidelity (dyadicScale j))^4)⁻¹ /
        sqrt (gap (dyadicScale j))) := by
  have ho := ((collar_error_small.add datum_error_small).const_mul C).comp dyadicScale_diverges
  simp only [add_zero,mul_zero] at ho
  have ho' := ho.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hM := (notch_lower_scale_diverges.const_mul_atTop hD).comp dyadicScale_diverges
  filter_upwards [ho',hM.eventually_gt_atTop M] with j hj hjM
  have hgap : 0<gap (dyadicScale j) := by unfold gap contrast fidelity dyadicScale; positivity
  refine ⟨hgap,?_,hjM⟩
  change C*(collarError (dyadicScale j) / gap (dyadicScale j) +
    datumError (dyadicScale j) / gap (dyadicScale j)) < 1/2 at hj
  rw [← add_div,← mul_div_assoc,div_lt_iff₀ hgap] at hj
  linarith only [hj]

#print axioms simultaneous_scales

end MumfordShah
