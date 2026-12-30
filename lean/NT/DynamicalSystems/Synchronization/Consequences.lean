import NT.DynamicalSystems.Synchronization.PhaseBasin
import Mathlib.Analysis.SpecificLimits.Basic

namespace Mirollo

open Filter
open scoped Topology
noncomputable section

theorem parameter_tends_to_three {u : ℝ} (hu : J u) :
    Tendsto (fun n : ℕ => (nextParameter^[n]) u) atTop (𝓝 3) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => ((9:ℝ)/10)^n*|u-3|) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤9/10)
        (by norm_num : (9:ℝ)/10<1)).mul_const |u-3|
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa only [Real.dist_eq] using parameter_geometric_bound hu n) ht

/-- Every cycle's three elapsed-time ratios exceed 4/3.
Since physical time is the logarithm of the clock, this gives a uniform
positive lower bound on the three inter-event gaps. -/
theorem separated_clocks {u : ℝ} (hu : J u) :
    (4:ℝ)/3<u ∧ (4:ℝ)/3*u<hubClock u ∧
      (4:ℝ)/3*hubClock u<aClock u := by
  obtain ⟨hl,hr⟩ := hu
  simp only [hubClock,aClock,α,β]
  exact ⟨by linarith only [hl],by linarith only [hr],by linarith only [hl]⟩

theorem physically_unbounded_histories {t : Voltages} (ht : timerBox t) (T : ℝ) :
    ∃ n : ℕ, ∃ q x, T<Real.log q ∧ ProperHistory 1 t (1+3+3*n) q x := by
  have hp : Tendsto (fun n : ℕ => (8:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn⟩ := (hp.eventually_gt_atTop (Real.exp T)).exists
  obtain ⟨q,x,hq,H⟩ := captured_histories ht n
  have hq' := hn.trans_le hq
  exact ⟨n,q,x,(Real.lt_log_iff_exp_lt ((Real.exp_pos T).trans hq')).mpr hq',H⟩

#print axioms parameter_tends_to_three
#print axioms physically_unbounded_histories

end
end Mirollo
