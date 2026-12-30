import NT.Shared.VisualGeometry.Profile

open Real Set Filter MeasureTheory GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

def opening (b : ℝ) : ℝ := tail b b

def shifted (b t : ℝ) : ℝ := speed b (b+t)

def envelope (t : ℝ) : ℝ := (t ^ (-(1/2):ℝ) * exp (-t)) / 2

theorem sqrt_envelope {t : ℝ} (ht : 0 < t) :
    1 / (2 * sqrt t * exp t) = envelope t := by
  rw [envelope,rpow_neg ht.le,← sqrt_eq_rpow,exp_neg]
  ring

theorem envelope_I (t : ℝ) (ht : 0 < t) : 0 ≤ envelope t := by
  dsimp [envelope]
  positivity

theorem envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := -(1/2)) (by norm_num) le_rfl
  unfold envelope IntegrableOn
  simpa [div_eq_mul_inv] using h.mul_const (2:ℝ)⁻¹

theorem shifted_dom {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ shifted b t ∧ shifted b t ≤ envelope t / cosh b := by
  obtain rfl | hb := hb.eq_or_lt
  · have h : Q 0 = 0 := by simp [Q]
    simp [shifted,speed,h,envelope_I t ht]
  have hbt : b < b+t := by linarith
  have hbQ := Q_pos hb
  refine ⟨(speed_pos hb hbt).le,?_⟩
  let c := 2*sqrt t*exp t
  have hc : 0 < c := by dsimp [c]; positivity
  have hSQ : c^2 ≤ exp (2*t)^2-1 := by
    have hA : 4*t ≤ exp (2*t)-exp (-2*t) := by
      have h := (self_le_sinh_iff (x := 2*t)).mpr (by positivity)
      rw [sinh_eq,show -(2*t) = -2*t by ring] at h
      linarith only [h]
    have hE : exp (2*t)*exp (-2*t)=1 := by
      rw [← exp_add,show 2*t+-2*t=0 by ring,exp_zero]
    have hE2 : exp t^2 = exp (2*t) := by rw [pow_two,← exp_add]; ring_nf
    have hB := mul_le_mul_of_nonneg_left hA (exp_pos (2*t)).le
    rw [mul_sub,← pow_two,hE] at hB
    dsimp [c]
    rw [mul_pow,mul_pow,sq_sqrt ht.le,hE2]
    nlinarith only [hB]
  have hQ : exp (2*t)*Q b ≤ Q (b+t) := by
    simpa only [add_sub_cancel_left] using Q_growth (show b ≤ b+t by linarith)
  have hQsq := pow_le_pow_left₀ (mul_nonneg (exp_pos (2*t)).le hbQ.le) hQ 2
  have hD : (c*Q b)^2 ≤ Q (b+t)^2-Q b^2 := by
    have hC := mul_le_mul_of_nonneg_right hSQ (sq_nonneg (Q b))
    rw [mul_pow] at hQsq ⊢
    nlinarith only [hQsq,hC]
  have hS : c*Q b ≤ sqrt (Q (b+t)^2-Q b^2) :=
    (le_sqrt (mul_nonneg hc.le hbQ.le) (radical_pos hb hbt).le).mpr hD
  have hCos : cosh b ≤ cosh (b+t) := cosh_le_cosh.mpr (by
    simpa [abs_of_pos hb,abs_of_pos (hb.trans hbt)] using hbt.le)
  have hM := mul_le_mul hCos hS (mul_nonneg hc.le hbQ.le) (cosh_pos _).le
  calc
    shifted b t ≤ Q b / (cosh b * (c * Q b)) :=
      div_le_div_of_nonneg_left hbQ.le (by positivity) hM
    _ = envelope t / cosh b := by
      rw [← sqrt_envelope ht]
      change Q b / (cosh b * (c * Q b)) = (1/c)/cosh b
      field_simp [hbQ.ne',hc.ne',(cosh_pos b).ne']

theorem shifted_meas (b : ℝ) : Measurable (shifted b) := by
  unfold shifted speed Q
  fun_prop

theorem shifted_integrable {b : ℝ} (hb : 0 ≤ b) : IntegrableOn (shifted b) (Ioi 0) := by
  apply Integrable.mono' (envelope_integrable.div_const (cosh b))
    (shifted_meas b).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine Eventually.of_forall fun t ht => ?_
  have h := shifted_dom hb ht
  simpa [Real.norm_of_nonneg h.1] using h.2

theorem additive_preimage (b : ℝ) : (fun t : ℝ => b+t) ⁻¹' Ioi b = Ioi 0 := by
  ext t; simp [mem_Ioi]

theorem speed_integrable {b : ℝ} (hb : 0 ≤ b) : IntegrableOn (speed b) (Ioi b) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) b).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft b).measurableEmbedding (f := speed b) (s := Ioi b)
  rw [additive_preimage] at h
  exact h.mp (shifted_integrable hb)

theorem opening_eq (b : ℝ) : opening b = ∫ t in Ioi 0, shifted b t := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) b).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft b).measurableEmbedding (speed b) (Ioi b)
  rw [additive_preimage] at h
  exact h.symm

theorem shifted_continuousAt {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    ContinuousAt (fun x => shifted x t) b := by
  have hr : 0 < Q (b+t)^2 - Q b^2 := by
    obtain rfl | h := hb.eq_or_lt
    · simp only [zero_add, Q, sinh_zero, zero_mul, zero_pow (by norm_num : 2≠0),sub_zero]
      exact sq_pos_of_pos (mul_pos (sinh_pos_iff.mpr ht) (cosh_pos _))
    · exact radical_pos h (by linarith)
  unfold shifted speed
  apply ContinuousAt.div (by unfold Q; fun_prop) (by unfold Q; fun_prop)
  exact (mul_pos (cosh_pos _) (sqrt_pos.mpr hr)).ne'

theorem opening_cont : ContinuousOn opening (Ici 0) := by
  intro b hb
  have hn : ∀ᶠ u in 𝓝[Ici 0] b, u ∈ Ici (0:ℝ) := self_mem_nhdsWithin
  change Tendsto opening (𝓝[Ici 0] b) (𝓝 (opening b))
  rw [show opening = (fun u => ∫ t in Ioi 0, shifted u t) from funext opening_eq]
  refine tendsto_integral_filter_of_dominated_convergence envelope
    (Eventually.of_forall fun u => (shifted_meas u).aestronglyMeasurable) ?_ envelope_integrable ?_
  · filter_upwards [hn] with u hu
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun t ht => by
      have h := shifted_dom hu ht
      rw [Real.norm_of_nonneg h.1]
      exact h.2.trans (div_le_self (envelope_I t ht) (one_le_cosh _))
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun t ht =>
      (shifted_continuousAt hb ht).continuousWithinAt

theorem opening_zero : opening 0=0 := by simp [opening,tail,speed,Q]

theorem opening_pos {b : ℝ} (hb : 0 < b) : 0 < opening b := by
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi b)] speed b :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      (speed_pos hb ht).le)
  apply (integral_pos_iff_support_of_nonneg_ae hAE (speed_integrable hb.le)).mpr
  have hM := measure_mono (μ := volume.restrict (Ioi b))
    (show Ioi b ⊆ Function.support (speed b) from fun t ht => (speed_pos hb ht).ne')
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi] at hM
  exact ENNReal.zero_lt_top.trans_le hM

theorem cosh_atTop : Tendsto cosh atTop atTop := by
  have hh := tendsto_exp_atTop.atTop_div_const (show (0:ℝ)<2 by norm_num)
  refine tendsto_atTop_mono (fun r => ?_) hh
  rw [cosh_eq]; linarith only [(exp_pos (-r)).le]

theorem opening_tends_zero : Tendsto opening atTop (𝓝 0) := by
  let M := ∫ t in Ioi (0:ℝ), envelope t
  have hM : Tendsto (fun b : ℝ => M/cosh b) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (cosh_atTop.inv_tendsto_atTop).const_mul M
  apply squeeze_zero' _ _ hM
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact (opening_pos hb).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    have h := integral_mono_ae (shifted_integrable hb.le) (envelope_integrable.div_const (cosh b))
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun _ ht => (shifted_dom hb.le ht).2))
    rw [integral_div] at h
    simpa only [opening_eq] using h

theorem two_waists :
    ∃ b₁ b₂, 0<b₁ ∧ b₁<1 ∧ 1<b₂ ∧ opening b₁=opening 1/2 ∧ opening b₂=opening 1/2 := by
  let a := opening 1/2
  have h1 : 0 < opening 1 := opening_pos one_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hlt : a < opening 1 := by dsimp [a]; linarith
  obtain ⟨B,hB,he⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (opening_tends_zero.eventually_lt_const ha)).exists
  obtain ⟨b₁,hb₁,hA₁⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (opening_cont.mono (fun _ hx => hx.1)) (show a ∈ Icc (opening 0) (opening 1) by
      rw [opening_zero]; exact ⟨ha.le,hlt.le⟩)
  obtain ⟨b₂,hb₂,hA₂⟩ := intermediate_value_Icc' hB.le
    (opening_cont.mono (fun _ hx => zero_le_one.trans hx.1))
    (show a ∈ Icc (opening B) (opening 1) from ⟨he.le,hlt.le⟩)
  refine ⟨b₁,b₂,hb₁.1.lt_of_ne ?_,hb₁.2.lt_of_ne ?_,hb₂.1.lt_of_ne ?_,hA₁,hA₂⟩
  · intro h; subst b₁; rw [opening_zero] at hA₁; linarith
  · intro h; subst b₁; linarith
  · intro h; subst b₂; linarith

#print axioms two_waists

end
end GromovArea
