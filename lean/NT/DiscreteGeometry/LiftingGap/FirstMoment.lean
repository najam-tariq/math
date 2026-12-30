import NT.DiscreteGeometry.LiftingGap.DiscreteMoment

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem sine_quotient {r : ℝ} (hr : r≠0) (t : ℝ) :
    sine r t/r=(2*Real.pi*t)*Real.sinc (2*Real.pi*r*t) := by
  by_cases h : t=0
  · subst t; simp [sine]
  · unfold sine
    rw [Real.sinc_of_ne_zero (by positivity : 2*Real.pi*r*t≠0)]
    field_simp [hr,h,Real.pi_pos.ne']

theorem sine_limit (t : ℝ) :
    Tendsto (fun n : ℕ => sine (((n:ℝ)+1)⁻¹) t/((n:ℝ)+1)⁻¹) atTop (𝓝 (2*Real.pi*t)) := by
  have h₁ : Tendsto (fun n : ℕ => 2*Real.pi*(((n:ℝ)+1)⁻¹)*t) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (small_steps_tendsto.const_mul (2*Real.pi)).mul_const t
  have h₂ : Tendsto (fun n : ℕ => Real.sinc (2*Real.pi*(((n:ℝ)+1)⁻¹)*t)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero] using Real.continuous_sinc.continuousAt.tendsto.comp h₁
  simpa only [sine_quotient (small_steps_pos _).ne',mul_one] using h₂.const_mul (2*Real.pi*t)

theorem sine_quotient_bound {r : ℝ} (hr : r≠0) (t : ℝ) :
    |sine r t/r| ≤ 2*Real.pi*|t| := by
  rw [sine_quotient hr,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem transform_quadratic_bound (h : OptimalInput f b) (r : ℝ) :
    f 0-realTransform f r ≤ (2*Real.pi^2*(∫ t,t^2*|f t|))*r^2 := by
  rw [←h.diff_transform]
  have hi := h.abs_moment_integrable
  have hB (t : ℝ) : f t*kernel r t ≤ (2*Real.pi^2*r^2)*(t^2*|f t|) := by
    calc
      _ ≤ |f t| * kernel r t := mul_le_mul_of_nonneg_right (le_abs_self _) (kernel_nonneg _ _)
      _ ≤ |f t| * (2*Real.pi^2*r^2*t^2) := mul_le_mul_of_nonneg_left (kernel_le _ _) (abs_nonneg _)
      _ = _ := by ring
  have hu := integral_mono (integrable_mul_kernel h.int_f r) (hi.const_mul (2*Real.pi^2*r^2)) hB
  rw [integral_const_mul] at hu
  exact hu.trans_eq (by ring)

theorem sample_abs_first (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    Summable (fun n : ℤ => |(n:ℝ)| * |f (x+n)|) := by
  let one (n : ℤ) := if n=(-1:ℤ) then |f (x-1)| else 0
  have hOne : Summable one := (hasSum_ite_eq (-1:ℤ) _).summable
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    ((h.sample_moment hx).1.add hOne)
  intro n
  by_cases hn : n=(-1:ℤ) ∨ n=0
  · rcases hn with rfl|rfl <;> simp [sampleWeight,discarded,one,sub_eq_add_neg]
  · have hC : (1:ℝ) ≤ |(n:ℝ)| := by
      rw [←Int.cast_abs]
      exact_mod_cast (Int.one_le_abs (show n≠0 from fun hf => hn (Or.inr hf)))
    have hnn := h.discarded_nn hx n
    rw [discarded,if_neg hn] at hnn
    change |(n:ℝ)| * |f (x+n)| ≤ sampleWeight f x n+one n
    simp only [sampleWeight,discarded,if_neg hn,one,if_neg (show n≠(-1:ℤ) from fun hh => hn (Or.inl hh)),
      add_zero,abs_of_nonpos (neg_nonneg.mp hnn)]
    apply mul_le_mul_of_nonneg_right _ hnn
    have hA := mul_le_mul_of_nonneg_right hC (abs_nonneg (n:ℝ))
    rwa [one_mul,←sq, sq_abs] at hA

theorem sample_abs_full (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    Summable (fun n : ℤ => |x+n| * |f (x+n)|) := by
  have ha := h.sample_abs_first hx
  have hb := (h.abs_translates x).mul_left |x|
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ (hb.add ha)
  intro n
  have hh := mul_le_mul_of_nonneg_right (abs_add_le x (n:ℝ)) (abs_nonneg (f (x+n)))
  simpa only [add_mul] using hh

theorem weighted_zero (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    (∑' n : ℤ, (x+n)*f (x+n))=0 := by
  let r (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  let F (k : ℕ) (n : ℤ) := f (x+n)*(sine (r k) (x+n)/r k)
  let G (n : ℤ) := (x+n)*f (x+n)
  let K := 2*Real.pi^2*(∫ t,t^2*|f t|)
  have hG : Summable G := by
    apply Summable.of_abs
    simpa only [G,abs_mul] using h.sample_abs_full hx
  have hT :
      Tendsto (fun k => ∑' n : ℤ,F k n) atTop (𝓝 (∑' n : ℤ,(2*Real.pi)*G n)) := by
    refine tendsto_tsum_of_dominated_convergence ((h.sample_abs_full hx).mul_left (2*Real.pi)) ?_ ?_
    · intro n
      have H := (sine_limit (x+n)).const_mul (f (x+n))
      have he : f (x+n)*(2*Real.pi*(x+n)) = (2*Real.pi)*G n := by unfold G; ring
      rwa [he] at H
    · refine Eventually.of_forall fun k n => ?_
      dsimp [F]
      rw [abs_mul]
      calc
        _ ≤ |f (x+n)| * (2*Real.pi*|x+n|) :=
          mul_le_mul_of_nonneg_left (sine_quotient_bound (small_steps_pos k).ne' _) (abs_nonneg _)
        _ = _ := by ring
  have hBd (k : ℕ) : |∑' n : ℤ,F k n| ≤ K*r k := by
    have hr : 0<r k := small_steps_pos k
    have he (n : ℤ) : F k n = f (x+n)*sine (r k) (x+n)/r k := by unfold F; ring
    simp_rw [he]
    rw [tsum_div_const,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have hh := (h.imaginary_modulation_bound (r k) x).trans (h.transform_quadratic_bound (r k))
    simpa only [←mul_assoc,K,pow_two] using hh
  have hU : Tendsto (fun k => K*r k) atTop (𝓝 0) := by
    simpa only [mul_zero] using small_steps_tendsto.const_mul K
  have hLo := le_of_tendsto_of_tendsto' hU.neg hT (fun k => (abs_le.mp (hBd k)).1)
  have hHi := le_of_tendsto_of_tendsto' hT hU (fun k => (abs_le.mp (hBd k)).2)
  rw [tsum_mul_left] at hLo hHi
  have hp : 0 < 2*Real.pi := by positivity
  have h0 : (∑' n : ℤ, G n)=0 := by nlinarith only [hLo,hHi,hp]
  exact h0

theorem weighted_sum (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    (∑' n : ℤ, (n:ℝ)*f (x+n))= -x*f 0 := by
  have hN : Summable (fun n : ℤ => (n:ℝ)*f (x+n)) := by
    apply Summable.of_abs
    simpa only [abs_mul] using h.sample_abs_first hx
  have hZ := h.weighted_zero hx
  simp_rw [add_mul] at hZ
  rw [Summable.tsum_add ((h.abs_translates x).of_abs.mul_left x) hN,tsum_mul_left,h.sum_f] at hZ
  linarith only [hZ]

#print axioms weighted_sum
end OptimalInput
end
end CohnElkies
