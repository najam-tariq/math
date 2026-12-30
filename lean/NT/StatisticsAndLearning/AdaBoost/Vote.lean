import NT.StatisticsAndLearning.AdaBoost.Frequency

open Finset Filter Real
open scoped BigOperators Topology

namespace Breiman

/-- Breiman's positive log-odds vote weight. -/
noncomputable def Q (p : ℝ) : ℝ := log ((1-p)/p)

noncomputable def batchWeight (k : ℕ) : ℝ := Q (localError k)

theorem Q_pos {p : ℝ} (hp : 0 < p) (h : p < 1/2) : 0 < Q p := by
  unfold Q
  apply log_pos
  exact (lt_div_iff₀ hp).mpr (by linarith)

theorem batchWeight_pos (k : ℕ) : 0 < batchWeight k :=
  Q_pos (error_bound k).1 (by linarith [(error_bound k).2,pStar_range.2])

theorem limiting_weight_pos : 0 < Q pStar :=
  Q_pos (by linarith [pStar_range.1]) (by linarith [pStar_range.2])

theorem batchWeight_tendsto : Tendsto batchWeight atTop (𝓝 (Q pStar)) := by
  have hp : 0 < pStar := by linarith [pStar_range.1]
  unfold batchWeight Q
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub error_tendsto).div error_tendsto hp.ne'
  exact (continuousAt_log (div_pos (by linarith [pStar_range.2]) hp).ne').tendsto.comp h

theorem sum_double {f : ℕ → ℝ} (n : ℕ) :
    ∑ t ∈ range (2*n), f t = ∑ k ∈ range n, (f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

/-- Eq. (10) for the positive class at the designated test point. -/
noncomputable def vote (n : ℕ) : ℝ :=
  (∑ t ∈ range n, if predicts (chooseLearner (trajectory t)) .test
    then Q (weightedError (trajectory t) (chooseLearner (trajectory t))) else 0) /
  (∑ t ∈ range n, Q (weightedError (trajectory t) (chooseLearner (trajectory t))))

noncomputable def numeratorAvg (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, batchWeight k * positiveBatch k
noncomputable def denominatorAvg (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, batchWeight k

theorem vote_batch (n : ℕ) : vote (2*n) = numeratorAvg n/denominatorAvg n := by
  unfold vote numeratorAvg denominatorAvg
  rw [sum_double,sum_double]
  simp only [testPrediction_even,testPrediction_odd,error_even,error_odd]
  have hn (k : ℕ) : (if tag (spectator k) then Q (localError k) else 0) +
      (if tag (spectator k) then Q (localError k) else 0) =
        2*(batchWeight k * positiveBatch k) := by
    unfold positiveBatch batchWeight
    split <;> ring
  have hd (k : ℕ) : Q (localError k)+Q (localError k) = 2*batchWeight k := by
    unfold batchWeight
    ring
  simp only [hn,hd,← Finset.mul_sum]
  by_cases hz : n=0
  · simp [hz]
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_div_mul_left _ _ (inv_ne_zero hnr)]

theorem denominatorAvg_tendsto : Tendsto denominatorAvg atTop (𝓝 (Q pStar)) :=
  batchWeight_tendsto.cesaro

theorem batch_indicator_bounds (k : ℕ) : 0 ≤ positiveBatch k ∧ positiveBatch k ≤ 1 := by
  unfold positiveBatch
  split <;> norm_num

theorem numerator_error_zero :
    Tendsto (fun n : ℕ => numeratorAvg n-Q pStar*fraction n) atTop (𝓝 0) := by
  have hq : Tendsto (fun k => |batchWeight k-Q pStar|) atTop (𝓝 0) := by
    have hconstant : Tendsto (fun _ : ℕ => Q pStar) atTop (𝓝 (Q pStar)) := tendsto_const_nhds
    simpa only [sub_self,abs_zero] using (batchWeight_tendsto.sub hconstant).abs
  have havg := hq.cesaro
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) ?_ havg
  intro n
  have hN : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have he : numeratorAvg n-Q pStar*fraction n =
      (n:ℝ)⁻¹ * ∑ k ∈ range n, (batchWeight k-Q pStar)*positiveBatch k := by
    unfold numeratorAvg fraction
    simp only [sub_mul,sum_sub_distrib,← mul_sum,div_eq_mul_inv]
    ring
  rw [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg hN]
  apply mul_le_mul_of_nonneg_left _ hN
  calc
    _ ≤ ∑ k ∈ range n, |(batchWeight k-Q pStar)*positiveBatch k| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (batch_indicator_bounds k).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (batch_indicator_bounds k).2

theorem vote_limit_along {s : ℕ → ℕ} {f : ℝ} (hs : Tendsto s atTop atTop)
    (hf : Tendsto (fun n => fraction (s n)) atTop (𝓝 f)) :
    Tendsto (fun n => vote (2*s n)) atTop (𝓝 f) := by
  have he := numerator_error_zero.comp hs
  have hf' : Tendsto (fun n => Q pStar * fraction (s n)) atTop (𝓝 (Q pStar*f)) :=
    hf.const_mul _
  have hnum : Tendsto (fun n => numeratorAvg (s n)) atTop (𝓝 (Q pStar*f)) := by
    have h := he.add hf'
    simp only [Function.comp_apply,sub_add_cancel,zero_add] at h
    exact h
  have hd := denominatorAvg_tendsto.comp hs
  have h := hnum.div hd limiting_weight_pos.ne'
  conv at h =>
    rhs
    rw [mul_div_cancel_left₀ _ limiting_weight_pos.ne']
  simpa only [vote_batch,Function.comp_apply] using h

theorem vote_even_limit :
    Tendsto (fun n : ℕ => vote (2*cutIndex (2*n))) atTop (𝓝 (1/3 : ℝ)) :=
  vote_limit_along cuts_even_atTop fraction_even_tendsto

theorem vote_odd_limit :
    Tendsto (fun n : ℕ => vote (2*cutIndex (2*n+1))) atTop (𝓝 (2/3 : ℝ)) :=
  vote_limit_along cuts_odd_atTop fraction_odd_tendsto

theorem vote_diverges : ¬ ∃ L : ℝ, Tendsto vote atTop (𝓝 L) := by
  intro ⟨L,h⟩
  have h₂ : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have he := tendsto_nhds_unique (h.comp (h₂.comp cuts_even_atTop)) vote_even_limit
  have ho := tendsto_nhds_unique (h.comp (h₂.comp cuts_odd_atTop)) vote_odd_limit
  linarith

#print axioms vote_even_limit
#print axioms vote_odd_limit
#print axioms vote_diverges

end Breiman
