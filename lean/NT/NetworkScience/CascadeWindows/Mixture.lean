import NT.NetworkScience.CascadeWindows.Windows

open Finset Filter MeasureTheory Real Set
open scoped BigOperators Topology Nat

namespace Watts

noncomputable def mix (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (L M : Law) : Law where
  density := fun t => (1-e)*L.density t + e*M.density t
  smooth := (contDiff_const.mul L.smooth).add (contDiff_const.mul M.smooth)
  nonneg := fun t ht => add_nonneg (mul_nonneg (sub_nonneg.mpr he₁) (L.nonneg t ht))
    (mul_nonneg he₀ (M.nonneg t ht))
  total := by
    have hL : IntervalIntegrable (fun t => (1-e)*L.density t) volume 0 1 :=
      (continuous_const.mul L.smooth.continuous).intervalIntegrable _ _
    have hM : IntervalIntegrable (fun t => e*M.density t) volume 0 1 :=
      (continuous_const.mul M.smooth.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hL hM]
    simp only [intervalIntegral.integral_const_mul,L.total,M.total]
    ring

theorem vulnerability_mix (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (L M : Law) (k : ℕ) :
    vulnerability (mix e he₀ he₁ L M) k =
      (1-e)*vulnerability L k + e*vulnerability M k := by
  have hL : IntervalIntegrable (fun t => (1-e)*L.density t) volume 0 (cut k) :=
    (continuous_const.mul L.smooth.continuous).intervalIntegrable _ _
  have hM : IntervalIntegrable (fun t => e*M.density t) volume 0 (cut k) :=
    (continuous_const.mul M.smooth.continuous).intervalIntegrable _ _
  simp only [vulnerability,mix,intervalIntegral.integral_add hL hM,intervalIntegral.integral_const_mul]

theorem vulnerability_expBound (L : Law) (j : ℕ) (hj : 0 < j) :
    ExpBound (fun n => vulnerability L (n+j)) :=
  expBound_of_abs_le _ (C := 1) fun n => by
    have h := vulnerability_bounds L (show 0 < n+j by omega)
    rw [abs_of_nonneg h.1]
    exact h.2

theorem response_mix (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (L M : Law) (z : ℝ) :
    response (mix e he₀ he₁ L M) z = (1-e)*response L z+e*response M z := by
  unfold response
  simp_rw [vulnerability_mix]
  rw [expSeries_add
    (expBound_mul_const (vulnerability_expBound L 2 (by decide)) _)
    (expBound_mul_const (vulnerability_expBound M 2 (by decide)) _),
    expSeries_const_mul,expSeries_const_mul]
  ring

theorem response_as_expectation (L : Law) (z : ℝ) :
    response L z = z * ∑' n, vulnerability L (n+2)*mass z n := by
  unfold response expSeries mass
  rw [mul_assoc,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  ring

theorem response_bounds (L : Law) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ response L z ∧ response L z ≤ z := by
  have hg n := vulnerability_bounds L (show 0 < n+2 by omega)
  have hterm (n : ℕ) : vulnerability L (n+2)*mass z n ≤ mass z n := by
    simpa using mul_le_mul_of_nonneg_right (hg n).2 (mass_nonneg hz n)
  have hnon (n : ℕ) : 0 ≤ vulnerability L (n+2)*mass z n :=
    mul_nonneg (hg n).1 (mass_nonneg hz n)
  have hm := mass_hasSum hz
  have hs := Summable.of_nonneg_of_le hnon hterm hm.summable
  rw [response_as_expectation]
  exact ⟨mul_nonneg hz (tsum_nonneg hnon), by
    have h := mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hterm hm.summable) hz
    simpa [hm.tsum_eq] using h⟩

theorem response_mix_error (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (L M : Law)
    {z : ℝ} (hz : 0 ≤ z) :
    |response (mix e he₀ he₁ L M) z - response L z| ≤ e*z := by
  rw [response_mix]
  have h : (1-e)*response L z+e*response M z-response L z =
      e*(response M z-response L z) := by ring
  rw [h,abs_mul,abs_of_nonneg he₀]
  apply mul_le_mul_of_nonneg_left _ he₀
  have hb₁ := response_bounds L hz
  have hb₂ := response_bounds M hz
  rw [abs_le]
  exact ⟨by linarith [hb₁.2,hb₂.1],by linarith [hb₁.1,hb₂.2]⟩

noncomputable def bandLaw (K : ℕ) (hK : 2 ≤ K) : Law where
  density := band K (by omega)
  smooth := band_smooth _ _
  nonneg := fun _ _ => (bump K _).nonneg_normed _
  total := by simpa [cut,show 1 ≤ K by omega] using band_cut K 1 (by omega) (by decide)

noncomputable def backgroundLaw : Law where
  density := fun t => 3*t^2
  smooth := by fun_prop
  nonneg := fun t _ => by positivity
  total := by simpa [cut] using cubic_mass 1 (by decide)

theorem vulnerability_bandLaw (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (hk : 0 < k) :
    vulnerability (bandLaw K hK) k = if k ≤ K then 1 else 0 :=
  band_cut K k (by omega) hk

theorem vulnerability_backgroundLaw (k : ℕ) (hk : 0 < k) :
    vulnerability backgroundLaw k = 1/(k : ℝ)^3 := cubic_mass k hk

theorem band_response (K : ℕ) (hK : 2 ≤ K) (z : ℝ) :
    response (bandLaw K hK) z = z*cdf z (K-1) := by
  have h : (fun n => vulnerability (bandLaw K hK) (n+2)) = cutoff (K-1) := by
    funext n
    rw [vulnerability_bandLaw K hK _ (by omega),cutoff]
    simp only [show n+2 ≤ K ↔ n < K-1 by omega]
  unfold response
  rw [h,mul_assoc,expSeries_cutoff]

theorem band_response_decay (K : ℕ) (hK : 2 ≤ K) :
    Tendsto (response (bandLaw K hK)) atTop (𝓝 0) := by
  have he : response (bandLaw K hK) = fun z =>
      ∑ n ∈ range (K-1), (1/(n ! : ℝ)) * (z^(n+1)*exp (-z)) := by
    funext z
    rw [band_response,cdf,mul_sum]
    apply sum_congr rfl
    intro n _
    unfold mass
    rw [pow_succ]
    ring
  rw [he,← Finset.sum_const_zero (s := range (K-1))]
  apply tendsto_finset_sum
  intro n _
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := (1/(n ! : ℝ)))).mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1))

theorem mix_response_decay (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) {L M : Law}
    (hL : Tendsto (response L) atTop (𝓝 0)) (hM : Tendsto (response M) atTop (𝓝 0)) :
    Tendsto (response (mix e he₀ he₁ L M)) atTop (𝓝 0) := by
  simp_rw [show response (mix e he₀ he₁ L M) = fun z => (1-e)*response L z+e*response M z
    from funext (response_mix e he₀ he₁ L M)]
  simpa using (tendsto_const_nhds.mul hL).add (tendsto_const_nhds.mul hM)

#print axioms band_response_decay
#print axioms response_mix_error

end Watts
