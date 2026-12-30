import NT.DiscreteGeometry.LiftingGap.Moment

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem abs_fourier_samples (h : OptimalInput f b) (x : ℝ) :
    Summable (fun n : ℤ => realTransform f (x+n)) :=
  (summable_translates h.exponent h.cont_F h.decay_F x).of_norm

theorem poisson (h : OptimalInput f b) (r x : ℝ) :
    (∑' m : ℤ, phase r (x+m)*complexify f (x+m)) =
      ∑' n : ℤ, complexify (realTransform f) (n-r)*phase n x :=
  poisson_modulated h.exponent h.continuous h.even h.int_f h.decay_f h.decay_F r x

theorem sum_f (h : OptimalInput f b) (x : ℝ) :
    (∑' m : ℤ, f (x+m))=f 0 := by
  have H := h.poisson 0 x
  simp only [phase_zero,one_mul,sub_zero] at H
  have ht (n : ℤ) : complexify (realTransform f) n*phase n x =
      (if n=0 then (f 0:ℂ) else 0) := by
    by_cases hn : n=0
    · subst n; simp [complexify,phase_zero,h.equal_zero]
    · simp [complexify,hn,(h.int_zeros hn).2]
  simp_rw [ht] at H
  rw [(hasSum_ite_eq 0 (f 0:ℂ)).tsum_eq] at H
  apply Complex.ofReal_injective
  simpa only [complexify,←Complex.ofReal_tsum] using H

theorem modulation_norm (h : OptimalInput f b) (r x : ℝ) :
    ‖∑' m : ℤ, phase r (x+m)*complexify f (x+m)‖ ≤ f 0 := by
  rw [h.poisson]
  have he (n : ℤ) : ‖complexify (realTransform f) (n-r)*phase n x‖ =
      realTransform f (-r+n) := by
    simp only [norm_mul,phase_norm,mul_one,complexify,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.sign_F _)]
    congr 1
    ring
  have hl : Summable (fun n : ℤ => ‖complexify (realTransform f) (n-r)*phase n x‖) := by
    simpa only [he] using h.abs_fourier_samples (-r)
  exact (norm_tsum_le_tsum_norm hl).trans_eq (by simp only [he,h.sum_F (-r)])

theorem real_modulation_bound (h : OptimalInput f b) (r x : ℝ) :
    (∑' n : ℤ, f (x+n)*cosine r n)≤f 0 := by
  let Q (n : ℤ) := phase r n*complexify f (x+n)
  let R (n : ℤ) := phase r (x+n)*complexify f (x+n)
  have hQ : Summable Q := by
    apply Summable.of_norm
    simpa only [Q,norm_mul,phase_norm,one_mul,complexify,Complex.norm_real] using h.abs_translates x
  have he (n : ℤ) : R n=phase r x*Q n := by simp only [R,Q,phase_split,mul_assoc]
  have hu : ‖∑' n : ℤ,Q n‖ ≤ f 0 := by
    have H : ‖∑' n : ℤ,R n‖ ≤ f 0 := h.modulation_norm r x
    simp_rw [he] at H
    rwa [tsum_mul_left,norm_mul,phase_norm,one_mul] at H
  have hR := ((le_abs_self ((∑' n : ℤ,Q n).re)).trans (Complex.abs_re_le_norm _)).trans hu
  rw [Complex.re_tsum hQ] at hR
  simpa [Q,Complex.mul_re,complexify,phase_re,mul_comm] using hR

theorem nonnegative_modulation_kernel (h : OptimalInput f b) (r x : ℝ) :
    0 ≤ ∑' n : ℤ, (f (x+n)*kernel r n) := by
  have hS : Summable (fun n : ℤ => f (x+n)) := (h.abs_translates x).of_abs
  have hR : Summable (fun n : ℤ => f (x+n)*cosine r n) := by
    refine Summable.of_norm ((h.abs_translates x).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_)
    intro n
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (by simp [cosine,Real.abs_cos_le_one])
  simp only [kernel,mul_sub,mul_one]
  rw [hS.tsum_sub hR,h.sum_f]
  exact sub_nonneg.2 (h.real_modulation_bound r x)

set_option maxHeartbeats 1500000 in
theorem imaginary_modulation_bound (h : OptimalInput f b) (r x : ℝ) :
    |∑' m : ℤ, (f (x+m)*sine r (x+m))| ≤  f 0-realTransform f r := by
  let Q (n : ℤ) := phase r (x+n)*complexify f (x+n)
  let R (n : ℤ) := complexify (realTransform f) (n-r)*phase n x
  have he : (∑' n : ℤ,Q n)=∑' n : ℤ,R n := h.poisson r x
  have hQ : Summable Q := by
    apply Summable.of_norm
    simpa only [Q,norm_mul,phase_norm,one_mul,complexify,Complex.norm_real] using h.abs_translates x
  have hR : Summable R := by
    apply Summable.of_norm
    convert h.abs_fourier_samples (-r) using 1
    funext n
    simp only [R,norm_mul,phase_norm,mul_one,complexify,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.sign_F _)]
    congr 1
    ring
  have hi := congrArg Complex.im he
  change (∑' n : ℤ,Q n).im=(∑' n : ℤ,R n).im at hi
  rw [Complex.im_tsum hQ,Complex.im_tsum hR] at hi
  have hId : (∑' n : ℤ,(f (x+n)*sine r (x+n))) = ∑' n : ℤ,(R n).im := by
    simpa [Q,complexify,Complex.mul_im,phase_im,mul_comm] using hi
  have hRI : Summable (fun n => (R n).im) := (Complex.hasSum_im hR.hasSum).summable
  rw [hId,hRI.tsum_eq_add_tsum_ite 0]
  have hz : (R 0).im=0 := by simp [R,phase_zero,complexify]
  rw [hz,zero_add]
  have hn : Summable (fun n : ℤ => if n=0 then 0 else (R n).im) :=
    by
      apply Summable.of_norm
      refine hRI.abs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro n; by_cases hn : n=0 <;> simp [hn,Real.norm_eq_abs]
  let v (n : ℤ) := realTransform f (-r+n)
  have hv : Summable v := h.abs_fourier_samples (-r)
  have hvr : v 0=realTransform f r := by
    have H := transform_even f r
    simpa [v] using H
  have hEq : (∑' n : ℤ, if n=0 then 0 else v n)=f 0-realTransform f r := by
    have H := hv.tsum_eq_add_tsum_ite (0:ℤ)
    rw [hvr] at H
    change (∑' n : ℤ, realTransform f (-r+n)) = _ at H
    rw [h.sum_F] at H
    linarith
  rw [←hEq]
  have hNorm := norm_tsum_le_tsum_norm (f := fun n : ℤ => if n=0 then 0 else (R n).im) (by simpa only [Real.norm_eq_abs] using hn.abs)
  refine (by simpa only [Real.norm_eq_abs] using hNorm :
    |∑' n : ℤ, if n=0 then 0 else (R n).im| ≤ ∑' n : ℤ, |if n=0 then 0 else (R n).im|).trans ?_
  have hv' : Summable (fun n : ℤ => if n=0 then 0 else v n) := by
    apply Summable.of_norm
    refine hv.abs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n; by_cases hn : n=0 <;> simp [hn,Real.norm_eq_abs]
  apply hn.abs.tsum_le_tsum _ hv'
  intro n
  by_cases hn0 : n=0
  · simp [hn0]
  · simp only [hn0,if_false]
    exact (Complex.abs_im_le_norm (R n)).trans_eq (by
      simp only [R,v,norm_mul,phase_norm,mul_one,complexify,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.sign_F _)]
      congr 1
      ring)

end OptimalInput
end
end CohnElkies
