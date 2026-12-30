import NT.DynamicalSystems.InformationDimension.Rates

open Set Filter Asymptotics
open scoped Topology

namespace FOY
noncomputable section

def entropyRemainder (P : Params) (q : ℝ) : ℝ :=
  KL P.p q-((q-P.p)^2/(2*P.v)+(2*P.p-1)*(q-P.p)^3/(6*P.v^2))

def comparisonRate (P : Params) (q : ℝ) : ℝ :=
  KL P.p q/P.a q-(P.drift q-P.h)^2/(2*P.varianceRate)

def side (P : Params) : ℝ := if 0 < P.cubic then -1 else 1

theorem side_abs (P : Params) : |side P|=1 := by unfold side; split <;> norm_num

theorem side_cube (P : Params) : P.cubic*(side P)^3 = -|P.cubic| := by
  unfold side
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (le_of_not_gt h)]; ring

theorem a_sub (P : Params) (q : ℝ) : P.a q=P.A+P.d*(q-P.p) := by
  simp only [Params.a]
  ring

theorem rate_exact (P : Params) (hK : P.K≠0) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : q≠P.p) :
    comparisonRate P q/(q-P.p)^3 =
      (entropyRemainder P q/(q-P.p)^3)/P.a q+
      (2*P.p-1)/(6*P.v^2*P.a q)+P.d/(2*P.v*(P.a q)^2) := by
  have ha := (P.a_pos hq.1.le hq.2.le).ne'
  have ha' : P.A+P.d*(q-P.p)≠0 := (a_sub P q) ▸ ha
  have hGaussian := P.gaussRate_eq hK (q-P.p) ha'
  rw [show P.p+(q-P.p)=q by ring,← a_sub] at hGaussian
  rw [comparisonRate,hGaussian,entropyRemainder]
  rw [a_sub P q]
  field_simp [P.v_pos.ne',ha',sub_ne_zero.mpr hx]
  ring

theorem comparisonRate_ratio (P : Params) (hK : P.K≠0) :
    Tendsto (fun q => comparisonRate P q/(q-P.p)^3) (𝓝[≠] P.p) (𝓝 P.cubic) := by
  have he : Tendsto (fun q => entropyRemainder P q/(q-P.p)^3) (𝓝[≠] P.p) (𝓝 0) :=
    (KL_taylor P).tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have ha₀ : Tendsto P.a (𝓝[≠] P.p) (𝓝 P.A) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  have hv := P.v_pos
  have hA := P.A_pos
  have h₀ : Tendsto (fun q => (entropyRemainder P q/(q-P.p)^3)/P.a q) (𝓝[≠] P.p) (𝓝 0) := by
    simpa only [zero_div] using he.div ha₀ P.A_pos.ne'
  have h₁ : Tendsto (fun q => (2*P.p-1)/(6*P.v^2*P.a q)) (𝓝[≠] P.p)
      (𝓝 ((2*P.p-1)/(6*P.v^2*P.A))) :=
    tendsto_const_nhds.div (ha₀.const_mul (6*P.v^2)) (by positivity)
  have h₂ : Tendsto (fun q => P.d/(2*P.v*(P.a q)^2)) (𝓝[≠] P.p)
      (𝓝 (P.d/(2*P.v*P.A^2))) := tendsto_const_nhds.div ((ha₀.pow 2).const_mul (2*P.v)) (by positivity)
  have H := (h₀.add h₁).add h₂
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [(nhdsWithin_le_nhds (Ioo_mem_nhds P.p_pos P.p_lt_one)),
    self_mem_nhdsWithin (s := {P.p}ᶜ)] with q hq hx
  exact (rate_exact P hK hq hx).symm

theorem window_rate_limit (P : Params) (hK : P.K≠0) {q : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝[≠] P.p))
    (hs : Tendsto (fun r => r*(q r-P.p)) atTop (𝓝 (side P))) :
    Tendsto (fun r => r^3*comparisonRate P (q r)) atTop (𝓝 (-|P.cubic|)) := by
  have hh := ((comparisonRate_ratio P hK).comp hq).mul (hs.pow 3)
  rw [side_cube] at hh
  apply hh.congr'
  have hn : ∀ᶠ r in atTop, q r≠P.p := hq self_mem_nhdsWithin
  filter_upwards [hn] with r hr
  change (comparisonRate P (q r)/(q r-P.p)^3)*(r*(q r-P.p))^3 = _
  rw [mul_pow]
  field_simp [sub_ne_zero.mpr hr]

theorem window_rate_gap (P : Params) (hK : P.K≠0) (hΓ : P.cubic≠0) {q : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝[≠] P.p))
    (hs : Tendsto (fun r => r*(q r-P.p)) atTop (𝓝 (side P))) :
    ∀ᶠ r in atTop, r^4*comparisonRate P (q r) ≤ -(|P.cubic|/2)*r := by
  have hΓ' := abs_pos.mpr hΓ
  have h := (window_rate_limit P hK hq hs).eventually_lt_const (by linarith : -|P.cubic| < -(|P.cubic|/2))
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with r hr hr'
  calc
    _ = (r^3*comparisonRate P (q r))*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr'.le hr.le

#print axioms window_rate_limit
#print axioms window_rate_gap

end
end FOY
