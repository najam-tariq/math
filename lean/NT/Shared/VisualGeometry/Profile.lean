import Mathlib

open Real Set Filter MeasureTheory
open scoped Topology

namespace GromovVisual
noncomputable section

def Q (r : ℝ) : ℝ := sinh r * cosh r

def speed (b r : ℝ) : ℝ := Q b / (cosh r * sqrt (Q r ^ 2 - Q b ^ 2))

def tail (b r : ℝ) : ℝ := ∫ t in Ioi r, speed b t

def height (b r : ℝ) : ℝ := -(tail b r)

theorem Q_pos {r : ℝ} (hr : 0 < r) : 0 < Q r :=
  mul_pos (sinh_pos_iff.mpr hr) (cosh_pos r)

theorem Q_lt_Q {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) : Q r < Q t := by
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sinh_lt_sinh.mpr hrt)
    (cosh_le_cosh.mpr (by simpa [abs_of_nonneg hr,abs_of_pos (hr.trans_lt hrt)] using hrt.le))
    (sinh_nonneg_iff.mpr hr) (cosh_pos t)

theorem Q_exp (r : ℝ) : Q r = (exp (2*r) - exp (-2*r))/4 := by
  rw [Q,sinh_eq,cosh_eq,show 2*r=r+r by ring,show -2*r=-r + -r by ring,
    exp_add,exp_add]
  ring

theorem Q_growth {r t : ℝ} (hrt : r ≤ t) : exp (2*(t-r)) * Q r ≤ Q t := by
  rw [Q_exp r,Q_exp t, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_sub,← exp_add,← exp_add]
  have he : exp (-2*t) ≤ exp (2*(t-r) + -2*r) := exp_le_exp.mpr (by linarith)
  rw [show 2*(t-r)+2*r=2*t by ring]
  exact sub_le_sub_left he _

theorem radical_pos {b r : ℝ} (hb : 0 < b) (hr : b < r) :
    0 < Q r ^ 2 - Q b ^ 2 := by
  have h := Q_lt_Q hb.le hr
  nlinarith [Q_pos hb, mul_pos (sub_pos.mpr h) (add_pos (Q_pos (hb.trans hr)) (Q_pos hb))]

theorem speed_pos {b r : ℝ} (hb : 0 < b) (hr : b < r) : 0 < speed b r :=
  div_pos (Q_pos hb) (mul_pos (cosh_pos _) (sqrt_pos.2 (radical_pos hb hr)))

theorem radical_grows {b r t : ℝ} (hb : 0 < b) (hr : b < r) (hrt : r ≤ t) :
    exp (2*(t-r))*sqrt (Q r ^ 2-Q b ^ 2) ≤ sqrt (Q t ^ 2-Q b ^ 2) := by
  let e := exp (2*(t-r))
  have he : 1 ≤ e := by
    change 1 ≤ exp (2*(t-r))
    rw [← exp_zero,exp_le_exp]
    linarith
  have h1 : (e * Q r)^2 ≤ (Q t)^2 := by
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (Q_pos (hb.trans hr)).le)
      (Q_growth hrt) 2
  have h2 : Q b^2 ≤ e^2*Q b^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ he)
  have h3 : (e * sqrt (Q r^2-Q b^2))^2 ≤ (sqrt (Q t^2-Q b^2))^2 := by
    rw [mul_pow,sq_sqrt (radical_pos hb hr).le,sq_sqrt (radical_pos hb (hr.trans_le hrt)).le]
    nlinarith only [h1,h2]
  nlinarith only [h3, mul_nonneg (show 0 ≤ e by linarith) (sqrt_nonneg (Q r^2-Q b^2)),
    sqrt_nonneg (Q t^2-Q b^2)]

theorem speed_decay {b r t : ℝ} (hb : 0 < b) (hr : b < r) (hrt : r ≤ t) :
    speed b t ≤ exp (-2*(t-r))*speed b r := by
  have hposr := mul_pos (cosh_pos r) (sqrt_pos.2 (radical_pos hb hr))
  have hpost := mul_pos (cosh_pos t) (sqrt_pos.2 (radical_pos hb (hr.trans_le hrt)))
  have hc : cosh r ≤ cosh t := cosh_le_cosh.mpr (by
    rwa [abs_of_pos (hb.trans hr),abs_of_pos (hb.trans (hr.trans_le hrt))])
  have hd := mul_le_mul hc (radical_grows hb hr hrt)
    (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (cosh_pos t).le
  have hd' : exp (2*(t-r)) * (cosh r * sqrt (Q r ^ 2 - Q b ^ 2)) ≤
      cosh t * sqrt (Q t ^ 2 - Q b ^ 2) := by
    convert hd using 1; ring
  calc
    speed b t ≤ Q b / (exp (2*(t-r)) * (cosh r * sqrt (Q r ^ 2-Q b ^ 2))) :=
      div_le_div_of_nonneg_left (Q_pos hb).le (mul_pos (exp_pos _) hposr) hd'
    _ = exp (-2*(t-r))*speed b r := by
      rw [speed,show -2*(t-r)= -(2*(t-r)) by ring,exp_neg]
      ring

theorem tail_le_speed_half {b r : ℝ} (hb : 0 < b) (hr : b < r) :
    tail b r ≤ speed b r / 2 := by
  let c := exp (2*r)*speed b r
  have hg : IntegrableOn (fun t : ℝ => c * exp (-2*t)) (Ioi r) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) r).const_mul _
  have hm := integral_mono_of_nonneg
    (μ := volume.restrict (Ioi r)) (f := speed b) (g := fun t => c * exp (-2*t))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      (speed_pos hb (hr.trans ht)).le)) hg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
      have h := speed_decay hb hr (mem_Ioi.mp ht).le
      dsimp [c]
      rw [mul_comm (exp (2*r)*speed b r),← mul_assoc,← exp_add]
      convert h using 2; ring))
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)] at hm
  calc
    tail b r ≤ c * (- exp (-2*r) / (-2)) := hm
    _ = speed b r / 2 := by
      dsimp [c]
      have h : exp (2*r) * exp (-2*r) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
      calc
        exp (2*r) * speed b r * (-exp (-2*r) / -2) =
            (exp (2*r)*exp (-2*r)) * (speed b r/2) := by ring
        _ = _ := by rw [h,one_mul]

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let f := fun t : ℝ => t*cosh t - sinh t
  have D (t : ℝ) : HasDerivAt f (t*sinh t) t := by
    convert ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    simp only [id_eq]; ring
  have h : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (D t).continuousAt.continuousWithinAt)
    (fun t _ => (D t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(D t).deriv]
      exact mul_nonneg ht.le (sinh_nonneg_iff.mpr ht.le))
  have hh := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa [f,sub_nonneg] using hh

theorem tail_pos {b r : ℝ} (hb : 0 < b) (hr : b < r)
    (hi : IntegrableOn (speed b) (Ioi b)) : 0 < tail b r := by
  have hk := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi r)] speed b :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      (speed_pos hb (hr.trans ht)).le)
  apply (integral_pos_iff_support_of_nonneg_ae hAE hk).mpr
  have hs : Ioi r ⊆ Function.support (speed b) :=
    fun t ht => (speed_pos hb (hr.trans ht)).ne'
  have hvol := measure_mono (μ := volume.restrict (Ioi r)) hs
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self, Real.volume_Ioi] at hvol
  exact ENNReal.zero_lt_top.trans_le hvol

theorem scaled_speed_decay {b r t : ℝ} (hb : 0 < b) (hr : b < r) (hrt : r ≤ t) :
    cosh t * speed b t ≤ exp (-2*(t-r)) * (cosh r * speed b r) := by
  have hr' := sqrt_pos.mpr (radical_pos hb hr)
  have ht' := sqrt_pos.mpr (radical_pos hb (hr.trans_le hrt))
  have hs (u : ℝ) (hu : 0 < sqrt (Q u ^ 2-Q b^2)) :
      cosh u * speed b u = Q b / sqrt (Q u ^ 2-Q b^2) := by
    rw [speed]
    field_simp [(cosh_pos u).ne',hu.ne']
  rw [hs t ht',hs r hr']
  calc
    _ ≤ Q b / (exp (2*(t-r))*sqrt (Q r ^ 2-Q b^2)) :=
      div_le_div_of_nonneg_left (Q_pos hb).le (mul_pos (exp_pos _) hr')
        (radical_grows hb hr hrt)
    _ = _ := by rw [show -2*(t-r)= -(2*(t-r)) by ring,exp_neg]; ring

theorem scaled_tail_tends_zero {b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn (speed b) (Ioi b)) :
    Tendsto (fun r : ℝ => cosh r*tail b r) atTop (𝓝 0) := by
  let r0 := b+1
  have hr0 : b < r0 := by dsimp [r0]; linarith
  let A := (cosh r0 * speed b r0) / 2
  have harg : Tendsto (fun r : ℝ => -2*(r-r0)) atTop atBot := by
    exact (tendsto_atTop_add_const_right _ (-r0) tendsto_id).const_mul_atTop_of_neg (by norm_num)
  have hG : Tendsto (fun r : ℝ => exp (-2*(r-r0))*A) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp harg).mul_const A
  apply squeeze_zero' _ _ hG
  · filter_upwards [eventually_ge_atTop r0] with r hr
    exact mul_nonneg (cosh_pos _).le (tail_pos hb (hr0.trans_le hr) hi).le
  · filter_upwards [eventually_ge_atTop r0] with r hr
    have h := mul_le_mul_of_nonneg_left (tail_le_speed_half hb (hr0.trans_le hr))
      (cosh_pos r).le
    have h2 := div_le_div_of_nonneg_right (scaled_speed_decay hb hr0 hr) (by norm_num : (0:ℝ) ≤ 2)
    apply h.trans
    convert h2 using 1 <;> (dsimp [A]; ring)

theorem height_tends_zero {b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn (speed b) (Ioi b)) :
    Tendsto (height b) atTop (𝓝 0) := by
  have h : Tendsto (tail b) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (scaled_tail_tends_zero hb hi)
    · filter_upwards [eventually_gt_atTop b] with r hr
      exact (tail_pos hb hr hi).le
    · filter_upwards [eventually_gt_atTop b] with r hr
      exact le_mul_of_one_le_left (tail_pos hb hr hi).le (one_le_cosh r)
  simpa [height] using h.neg

#print axioms tail_le_speed_half

end
end GromovVisual
