import NT.Combinatorics.ComparableSorting.LogSlopes
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.Lemmas

namespace ComparableSorting

open Filter
open scoped Topology

noncomputable section

theorem logFactorialMean_sub_log_tendsto :
    Tendsto (fun n : ℕ => logFactorialMean n-Real.log (n:ℝ)) atTop (𝓝 (-1:ℝ)) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : (Real.sqrt Real.pi) ≠ 0 := by positivity
  have hstir : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log hsqrt).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hdiv : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,one_div] using hstir.mul hinv
  have hlogTwo : Tendsto (fun n : ℕ => Real.log (2*(n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
    have hc := (hinv.const_mul (Real.log 2)).add hlog
    have he : ∀ᶠ n : ℕ in atTop, Real.log 2*(1/(n:ℝ))+Real.log (n:ℝ)/(n:ℝ) =
        Real.log (2*(n:ℝ))/(n:ℝ) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')]
      ring
    simpa using hc.congr' he
  have hh := (hdiv.add (hlogTwo.const_mul (1/2:ℝ))).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have he : ∀ᶠ n : ℕ in atTop,
      Real.log (Stirling.stirlingSeq n)/(n:ℝ)+(1/2:ℝ)*(Real.log (2*(n:ℝ))/(n:ℝ))-1 =
        logFactorialMean n-Real.log (n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    rw [Stirling.log_stirlingSeq_formula,Real.log_div hn' (Real.exp_ne_zero _),Real.log_exp]
    unfold logFactorialMean
    field_simp
    ring
  simpa using hh.congr' he

def asymptoticPivot (k n : ℕ) : ℕ := n/k+2

private theorem pivot_tendsto_atTop (k : ℕ) (hk : k>0) :
    Tendsto (asymptoticPivot k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*k)] with a ha
  have h := (Nat.le_div_iff_mul_le hk).mpr ha
  exact h.trans (Nat.le_add_right _ _)

private theorem pivot_ratio_tendsto (k : ℕ) (hk : 0<k) :
    Tendsto (fun n : ℕ => (asymptoticPivot k n:ℝ)/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have h₁ : ∀ᶠ n : ℕ in atTop, (1/(k:ℝ))≤(asymptoticPivot k n:ℝ)/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    apply (div_le_div_iff₀ hk' hn').mpr
    have he := Nat.div_add_mod n k
    rw [Nat.mul_comm k (n/k)] at he
    have hm := Nat.mod_lt n hk
    have hle : n≤asymptoticPivot k n*k := by unfold asymptoticPivot; rw [Nat.add_mul]; omega
    simpa only [one_mul,Nat.cast_mul] using (show (n:ℝ)≤((asymptoticPivot k n*k:ℕ):ℝ) by exact_mod_cast hle)
  have h₂ : ∀ᶠ n : ℕ in atTop, (asymptoticPivot k n:ℝ)/(n:ℝ)≤(1/(k:ℝ))+2/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have he := Nat.div_add_mod n k
    rw [Nat.mul_comm k (n/k)] at he
    have hle : asymptoticPivot k n*k≤n+2*k := by unfold asymptoticPivot; rw [Nat.add_mul]; omega
    have hcast : (asymptoticPivot k n:ℝ)*(k:ℝ)≤(n:ℝ)+2*(k:ℝ) := by exact_mod_cast hle
    have hbound : (asymptoticPivot k n:ℝ)≤(n:ℝ)/(k:ℝ)+2 := by
      apply le_of_mul_le_mul_right ?_ hk'
      rw [add_mul,div_mul_cancel₀ _ hk'.ne']
      exact hcast
    calc
      _ ≤ ((n:ℝ)/(k:ℝ)+2)/(n:ℝ) := div_le_div_of_nonneg_right hbound hn'.le
      _ = _ := by field_simp
  have htop : Tendsto (fun n : ℕ => (1/(k:ℝ))+2/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add (1/(k:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop h₁ h₂

/-- The lower-bound exponent for density 1/k converges to log k. -/
theorem mean_difference_pivot_tendsto (k : ℕ) (hk : 0<k) :
    Tendsto (fun n : ℕ => logFactorialMean n-logFactorialMean (asymptoticPivot k n))
      atTop (𝓝 (Real.log (k:ℝ))) := by
  have ha := logFactorialMean_sub_log_tendsto
  have hb := ha.comp (pivot_tendsto_atTop k hk)
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hratio : Tendsto (fun n : ℕ => Real.log ((asymptoticPivot k n:ℝ)/(n:ℝ)))
      atTop (𝓝 (Real.log (1/(k:ℝ)))) :=
    (Real.continuousAt_log (by positivity : (1/(k:ℝ))≠0)).tendsto.comp (pivot_ratio_tendsto k hk)
  have h := (ha.sub hb).sub hratio
  have he : ∀ᶠ n : ℕ in atTop,
      (logFactorialMean n-Real.log (n:ℝ))-
        (logFactorialMean (asymptoticPivot k n)-Real.log (asymptoticPivot k n:ℝ))-
          Real.log ((asymptoticPivot k n:ℝ)/(n:ℝ)) =
      logFactorialMean n-logFactorialMean (asymptoticPivot k n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hq : (asymptoticPivot k n:ℝ)≠0 := by unfold asymptoticPivot; positivity
    rw [Real.log_div hq (by exact_mod_cast hn.ne')]
    ring
  simpa [Real.log_div (by norm_num : (1:ℝ)≠0) hk'.ne'] using h.congr' he

#print axioms logFactorialMean_sub_log_tendsto
#print axioms mean_difference_pivot_tendsto

end
end ComparableSorting
