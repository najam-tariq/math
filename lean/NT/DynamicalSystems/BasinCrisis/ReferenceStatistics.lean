import NT.DynamicalSystems.BasinCrisis.Reference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace BasinCrisis

open Real Set MeasureTheory
open scoped Topology

noncomputable def frequency (j : ℤ) : ℝ := (j:ℝ)*(2*π)

noncomputable def waveSin (j : ℤ) (x : ℝ) : ℝ := sin (frequency j*x)
noncomputable def waveCos (j : ℤ) (x : ℝ) : ℝ := cos (frequency j*x)

theorem frequency_ne {j : ℤ} (hj : j≠0) : frequency j≠0 :=
  mul_ne_zero (by exact_mod_cast hj) (by positivity)

theorem sin_frequency (j : ℤ) : sin (frequency j)=0 := by
  unfold frequency
  simpa only [zero_add,sin_zero] using sin_add_int_mul_two_pi 0 j

theorem integral_waveSin {j : ℤ} (hj : j≠0) :
    (∫ x in (0:ℝ)..1, waveSin j x)=0 := by
  unfold waveSin
  rw [intervalIntegral.integral_comp_mul_left _ (frequency_ne hj),integral_sin,mul_zero,mul_one,
    cos_zero,frequency,cos_int_mul_two_pi,sub_self,smul_zero]

theorem integral_waveCos {j : ℤ} (hj : j≠0) :
    (∫ x in (0:ℝ)..1, waveCos j x)=0 := by
  unfold waveCos
  rw [intervalIntegral.integral_comp_mul_left _ (frequency_ne hj),integral_cos,mul_zero,mul_one,
    sin_zero,sin_frequency,sub_self,smul_zero]

theorem waveSin_continuous (j : ℤ) : Continuous (waveSin j) := by unfold waveSin; fun_prop
theorem waveCos_continuous (j : ℤ) : Continuous (waveCos j) := by unfold waveCos; fun_prop

theorem integral_waveSin_sq {j : ℤ} (hj : j≠0) :
    (∫ x in (0:ℝ)..1, waveSin j x ^ 2)=1/2 := by
  have he : (fun x => waveSin j x ^ 2) = fun x => (1-waveCos (2*j) x)/2 := by
    funext x
    unfold waveSin waveCos frequency
    rw [show (↑(2*j):ℝ)*(2*π)*x=2*((j:ℝ)*(2*π)*x) by push_cast; ring,
      cos_two_mul']
    nlinarith only [sin_sq_add_cos_sq ((j:ℝ)*(2*π)*x)]
  rw [he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((waveCos_continuous _).intervalIntegrable 0 1),
    integral_waveCos (by omega),intervalIntegral.integral_const]
  norm_num

theorem integral_waveSin_cross :
    (∫ x in (0:ℝ)..1, waveSin 1 x*waveSin 2 x)=0 := by
  have he : (fun x => waveSin 1 x*waveSin 2 x) =
      fun x => (waveCos (-1) x-waveCos 3 x)/2 := by
    funext x
    have h := two_mul_sin_mul_sin (frequency 1*x) (frequency 2*x)
    rw [show frequency 1*x-frequency 2*x = frequency (-1)*x by unfold frequency; push_cast; ring,
      show frequency 1*x+frequency 2*x=frequency 3*x by unfold frequency; push_cast; ring] at h
    unfold waveSin waveCos
    linarith only [h]
  rw [he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((waveCos_continuous _).intervalIntegrable 0 1)
      ((waveCos_continuous _).intervalIntegrable 0 1),
    integral_waveCos (by norm_num : (-1:ℤ)≠0),integral_waveCos (by norm_num : (3:ℤ)≠0)]
  norm_num

noncomputable def angularSignal (θ x : ℝ) : ℝ :=
  cos (2*π*θ)*waveSin 1 x - sin (2*π*θ)*waveSin 2 x

theorem angularSignal_continuous (θ : ℝ) : Continuous (angularSignal θ) :=
  (continuous_const.mul (waveSin_continuous _)).sub (continuous_const.mul (waveSin_continuous _))

theorem angularSignal_bound (θ x : ℝ) : |angularSignal θ x|≤2 := by
  have hs (j : ℤ) : |waveSin j x|≤1 := abs_sin_le_one _
  unfold angularSignal
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (hs 1))
    (mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (hs 2))).trans_eq (by norm_num)

theorem angularSignal_mean (θ : ℝ) : (∫ x in (0:ℝ)..1, angularSignal θ x)=0 := by
  have h₁ : IntervalIntegrable (fun x => cos (2*π*θ)*waveSin 1 x) volume 0 1 :=
    ((waveSin_continuous 1).const_mul (cos (2*π*θ))).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun x => sin (2*π*θ)*waveSin 2 x) volume 0 1 :=
    ((waveSin_continuous 2).const_mul (sin (2*π*θ))).intervalIntegrable 0 1
  unfold angularSignal
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_waveSin (by norm_num : (1:ℤ)≠0),integral_waveSin (by norm_num : (2:ℤ)≠0)]
  ring

theorem angularSignal_square (θ : ℝ) : (∫ x in (0:ℝ)..1, angularSignal θ x ^ 2)=1/2 := by
  let c := cos (2*π*θ)
  let s := sin (2*π*θ)
  let f₁ := fun x => c^2*(waveSin 1 x)^2
  let f₂ := fun x => s^2*(waveSin 2 x)^2
  let f₃ := fun x => (2*c*s)*(waveSin 1 x*waveSin 2 x)
  have hf₁ : Continuous f₁ := continuous_const.mul ((waveSin_continuous 1).pow 2)
  have hf₂ : Continuous f₂ := continuous_const.mul ((waveSin_continuous 2).pow 2)
  have hf₃ : Continuous f₃ := continuous_const.mul ((waveSin_continuous 1).mul (waveSin_continuous 2))
  have he : (fun x => angularSignal θ x ^ 2) = fun x => f₁ x+f₂ x-f₃ x := by
    funext x
    dsimp [angularSignal,c,s,f₁,f₂,f₃]
    ring
  have hA : IntervalIntegrable (fun x => f₁ x+f₂ x) volume 0 1 :=
    (hf₁.add hf₂).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub hA (hf₃.intervalIntegrable 0 1),
    intervalIntegral.integral_add (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1)]
  dsimp [f₁,f₂,f₃]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_waveSin_sq (by norm_num : (1:ℤ)≠0),
    integral_waveSin_sq (by norm_num : (2:ℤ)≠0),integral_waveSin_cross]
  nlinarith only [sin_sq_add_cos_sq (2*π*θ)]

/-- The elementary logarithm inequality used for the uniform
angular contraction estimate. -/
theorem log_quadratic_bound {t : ℝ} (ht : |t|≤1/4) :
    log (1+t)≤t-t^2/4 := by
  let f := fun x : ℝ => x-x^2/4-log (1+x)
  have hdom := abs_le.mp ht
  have hd (x : ℝ) (hx : -(1/4:ℝ)≤x) :
      HasDerivAt f (x*(1-x)/(2*(1+x))) x := by
    have hn : 1+x≠0 := by linarith only [hx]
    have H := ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 4)).sub
      (((hasDerivAt_id x).const_add 1).log hn)
    convert H using 1
    simp only [id_eq]
    field_simp
    ring
  have hf0 : f 0=0 := by simp [f]
  suffices hf : 0≤f t by dsimp [f] at hf; linarith only [hf]
  rcases le_total t 0 with h|h
  · have ha : AntitoneOn f (Icc (-(1/4):ℝ) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact continuousOn_of_forall_continuousAt (fun x hx => (hd x hx.1).continuousAt)
      · intro x hx
        exact (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x∈Icc (-(1/4):ℝ) 0 := interior_subset hx
        rw [(hd x hx'.1).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx'.2 (by linarith only [hx'.2]))
          (by linarith only [hx'.1])
    exact hf0 ▸ ha ⟨hdom.1,h⟩ (by norm_num) h
  · have hm : MonotoneOn f (Icc (0:ℝ) (1/4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact continuousOn_of_forall_continuousAt (fun x hx => (hd x (by linarith only [hx.1])).continuousAt)
      · intro x hx
        have hx' : x∈Icc (0:ℝ) (1/4) := interior_subset hx
        exact (hd x (by linarith only [hx'.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x∈Icc (0:ℝ) (1/4) := interior_subset hx
        rw [(hd x (by linarith only [hx'.1])).deriv]
        exact div_nonneg (mul_nonneg hx'.1 (by linarith only [hx'.2])) (by linarith only [hx'.1])
    exact hf0 ▸ hm (by norm_num) ⟨h,hdom.2⟩ h

theorem angular_log_mean {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1/8) (θ : ℝ) :
    (∫ x in (0:ℝ)..1, log (1+δ*angularSignal θ x))≤ -(δ^2)/8 := by
  have ha x : |δ*angularSignal θ x|≤1/4 := by
    rw [abs_mul,abs_of_pos hδ]
    have h := mul_le_mul_of_nonneg_left (angularSignal_bound θ x) hδ.le
    linarith only [h,hδ₁]
  have hL : Continuous (fun x => log (1+δ*angularSignal θ x)) := by
    apply Continuous.log (continuous_const.add (continuous_const.mul (angularSignal_continuous θ)))
    intro x
    have hh := (abs_le.mp (ha x)).1
    change 1+δ*angularSignal θ x≠0
    linarith only [hh]
  let p := fun x => δ*angularSignal θ x
  let q := fun x => (δ^2/4)*(angularSignal θ x)^2
  have hp : Continuous p := continuous_const.mul (angularSignal_continuous θ)
  have hq : Continuous q := continuous_const.mul ((angularSignal_continuous θ).pow 2)
  have hh : ∀ x∈Icc (0:ℝ) 1, log (1+δ*angularSignal θ x)≤p x-q x := by
    intro x _
    convert log_quadratic_bound (ha x) using 1
    dsimp [p,q]
    ring
  have hP : IntervalIntegrable (fun x => p x-q x) volume 0 1 :=
    (hp.sub hq).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (hL.intervalIntegrable 0 1) hP hh
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable 0 1) (hq.intervalIntegrable 0 1)] at h
  dsimp [p,q] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    angularSignal_mean, angularSignal_square] at h
  linarith only [h]

/-- Real lift of the reference phase update, using the two specified harmonics. -/
noncomputable def phaseLift (δ ν x θ : ℝ) : ℝ :=
  θ+ν+(δ/(2*π))*(waveSin 1 x*sin (2*π*θ)+waveSin 2 x*cos (2*π*θ))

theorem phaseLift_derivative (δ ν x θ : ℝ) :
    HasDerivAt (phaseLift δ ν x) (1+δ*angularSignal θ x) θ := by
  have hlin := (hasDerivAt_id θ).const_mul (2*π)
  have hsin := hlin.sin.const_mul (waveSin 1 x)
  have hcos := hlin.cos.const_mul (waveSin 2 x)
  have h := ((hasDerivAt_id θ).add_const ν).add ((hsin.add hcos).const_mul (δ/(2*π)))
  convert h using 1
  unfold angularSignal
  simp only [id_eq]
  field_simp [Real.pi_pos.ne']
  ring

theorem phaseLift_negative_log_derivative {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1/8) (ν θ : ℝ) :
    (∫ x in (0:ℝ)..1, log (deriv (phaseLift δ ν x) θ))≤ -(δ^2)/8 := by
  simp_rw [(phaseLift_derivative δ ν _ θ).deriv]
  exact angular_log_mean hδ hδ₁ θ

#print axioms phaseLift_negative_log_derivative

#print axioms angular_log_mean

end BasinCrisis
