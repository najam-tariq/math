import NT.NetworkScience.CascadeWindows.Series
import NT.NetworkScience.CascadeWindows.Density

open Finset Real Filter
open scoped BigOperators Topology Nat NNReal

namespace Watts

noncomputable def mass (z : ℝ) (n : ℕ) : ℝ :=
  exp (-z) * (z^n/(n ! : ℝ))

theorem mass_eq_poisson {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    mass z n = ProbabilityTheory.poissonPMFReal ⟨z,hz⟩ n := by
  unfold mass ProbabilityTheory.poissonPMFReal
  rw [mul_div_assoc]
  rfl

theorem mass_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ mass z n := by
  unfold mass
  positivity

theorem mass_hasSum {z : ℝ} (hz : 0 ≤ z) : HasSum (mass z) 1 := by
  rw [show mass z = ProbabilityTheory.poissonPMFReal ⟨z,hz⟩ from funext (mass_eq_poisson hz)]
  exact ProbabilityTheory.poissonPMFRealSum ⟨z,hz⟩

theorem mean_summable (z : ℝ) : Summable (fun n : ℕ => (n : ℝ)*mass z n) := by
  unfold mass
  simp_rw [mul_left_comm _ (exp (-z))]
  exact (summable_expSeries (expBound_mul_nat (expBound_const 1)) z).mul_left (exp (-z)) |>.congr
    (fun n => by simp)

theorem mean_tsum (z : ℝ) : ∑' n : ℕ, (n : ℝ)*mass z n = z := by
  unfold mass
  simp_rw [mul_left_comm _ (exp (-z))]
  rw [tsum_mul_left]
  have he : (∑' n : ℕ, (n : ℝ)*(z^n/(n ! : ℝ))) =
      z * expSeries (fun _ => 1) z := by
    simpa [expSeries] using expSeries_mul_nat (expBound_const (1 : ℝ)) z
  rw [he,expSeries_one,← mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]

noncomputable def cdf (z : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, mass z j

theorem cdf_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ cdf z k :=
  sum_nonneg (fun n _ => mass_nonneg hz n)

theorem cdf_le_one {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : cdf z k ≤ 1 := by
  rw [← (mass_hasSum hz).tsum_eq]
  exact (mass_hasSum hz).summable.sum_le_tsum _ (fun n _ => mass_nonneg hz n)

theorem cdf_mono {z : ℝ} (hz : 0 ≤ z) {a b : ℕ} (h : a ≤ b) : cdf z a ≤ cdf z b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => mass_nonneg hz _)

theorem cdf_lower {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 0 < k) :
    1-z/(k : ℝ) ≤ cdf z k := by
  have hm := mass_hasSum hz
  have he := hm.summable.sum_add_tsum_nat_add k
  rw [hm.tsum_eq] at he
  change cdf z k + ∑' i : ℕ, mass z (i+k) = 1 at he
  have ht : (k : ℝ)*(∑' i : ℕ, mass z (i+k)) ≤
      ∑' i : ℕ, ((i+k : ℕ) : ℝ)*mass z (i+k) := by
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left k i) (mass_nonneg hz _)
    · exact ((summable_nat_add_iff k).mpr hm.summable).mul_left _
    · exact (summable_nat_add_iff k).mpr (mean_summable z)
  have hr := (mean_summable z).sum_add_tsum_nat_add k
  rw [mean_tsum] at hr
  have hpos : 0 ≤ ∑ i ∈ range k, (i : ℝ)*mass z i := sum_nonneg (fun i _ => by
    exact mul_nonneg (Nat.cast_nonneg i) (mass_nonneg hz i))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : (∑' i : ℕ, mass z (i+k)) ≤ z/(k : ℝ) :=
    (le_div_iff₀ hk').mpr (by linarith)
  linarith

theorem half_tilt (z : ℝ) (n : ℕ) :
    mass z n = 2^n * exp (-z/2) * mass (z/2) n := by
  unfold mass
  rw [mul_assoc (2^n), ← mul_assoc (exp _), ← exp_add]
  have h : -z/2 + -(z/2) = -z := by ring
  rw [h,div_pow]
  have he : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [he]

theorem cdf_upper {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    cdf z k ≤ 2^(k-1) * exp (-z/2) := by
  have hz' : 0 ≤ z/2 := by positivity
  calc
    _ ≤ ∑ j ∈ range k, (2^(k-1)*exp (-z/2))*mass (z/2) j := by
      apply sum_le_sum
      intro j hj
      rw [half_tilt]
      have hp : (2 : ℝ)^j ≤ 2^(k-1) :=
        pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hj; omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (exp_nonneg _))
        (mass_nonneg hz' _)
    _ = (2^(k-1)*exp (-z/2)) * cdf (z/2) k := by rw [cdf,mul_sum]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (cdf_le_one hz' k)
        (show 0 ≤ (2 : ℝ)^(k-1)*exp (-z/2) by positivity)

/-- Watts's Eq. (5), divided by the positive mean and reindexed by two. -/
noncomputable def response (L : Law) (z : ℝ) : ℝ :=
  z * exp (-z) * expSeries (fun n => vulnerability L (n+2)) z

theorem response_continuous (L : Law) : Continuous (response L) := by
  have hb : ExpBound (fun n => vulnerability L (n+2)) :=
    expBound_of_abs_le _ (fun n => by
      have h := vulnerability_bounds L (show 0 < n+2 by omega)
      exact (abs_of_nonneg h.1).symm ▸ h.2)
  unfold response
  exact (continuous_id.mul (continuous_exp.comp continuous_neg)).mul (continuous_expSeries hb)

noncomputable def cutoff (k n : ℕ) : ℝ := if n < k then 1 else 0
noncomputable def background (n : ℕ) : ℝ := 1/((n+2 : ℕ) : ℝ)^3

theorem cutoff_bound (k : ℕ) : ExpBound (cutoff k) :=
  expBound_of_abs_le _ (C := 1) (fun n => by unfold cutoff; split <;> norm_num)

theorem background_bounds (n : ℕ) : 0 ≤ background n ∧ background n ≤ 1 := by
  unfold background
  have h : (1 : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
  have hp : (1 : ℝ) ≤ ((n+2 : ℕ) : ℝ)^3 := one_le_pow₀ h
  constructor
  · positivity
  · exact (div_le_one (by linarith)).mpr hp

theorem background_bound : ExpBound background :=
  expBound_of_abs_le _ fun n => by
    rw [abs_of_nonneg (background_bounds n).1]
    exact (background_bounds n).2

theorem expSeries_cutoff (k : ℕ) (z : ℝ) :
    exp (-z)*expSeries (cutoff k) z = cdf z k := by
  unfold cdf expSeries
  rw [tsum_eq_sum (s := range k)]
  · rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp [cutoff,mem_range.mp hj,mass]
  · intro j hj
    simp [cutoff,show ¬ j < k from fun h => hj (mem_range.mpr h)]

noncomputable def backgroundCDF (z : ℝ) : ℝ :=
  exp (-z) * expSeries background z

theorem backgroundCDF_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ backgroundCDF z ∧ backgroundCDF z ≤ 1 := by
  have he : backgroundCDF z = ∑' n, background n * mass z n := by
    unfold backgroundCDF expSeries mass
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  rw [he]
  have hg : Summable (fun n => background n*mass z n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (background_bounds n).1 (mass_nonneg hz n))
      (fun n => by simpa using mul_le_mul_of_nonneg_right (background_bounds n).2 (mass_nonneg hz n))
      (mass_hasSum hz).summable
  constructor
  · exact tsum_nonneg (fun n => mul_nonneg (background_bounds n).1 (mass_nonneg hz n))
  · rw [← (mass_hasSum hz).tsum_eq]
    exact hg.tsum_le_tsum
      (fun n => by simpa using mul_le_mul_of_nonneg_right (background_bounds n).2 (mass_nonneg hz n))
      (mass_hasSum hz).summable

theorem witness_response_eq (z : ℝ) :
    response witnessLaw z =
      z*((1-beta)*((99/100)*cdf z 7+(1/100)*cdf z 999)+beta*backgroundCDF z) := by
  have he : (fun n => vulnerability witnessLaw (n+2)) =
      fun n => (1-beta)*((99/100)*cutoff 7 n+(1/100)*cutoff 999 n)+beta*background n := by
    funext n
    rw [witness_vulnerability _ (by omega)]
    unfold cutoff background
    have ha : n+2 ≤ 8 ↔ n < 7 := by omega
    have hb : n+2 ≤ 1000 ↔ n < 999 := by omega
    simp only [ha,hb]
    ring
  unfold response
  rw [he,expSeries_add
    (expBound_mul_const (expBound_add (expBound_mul_const (cutoff_bound 7) _)
      (expBound_mul_const (cutoff_bound 999) _)) _) (expBound_mul_const background_bound _),
    expSeries_const_mul,
    expSeries_add (expBound_mul_const (cutoff_bound 7) _) (expBound_mul_const (cutoff_bound 999) _),
    expSeries_const_mul,expSeries_const_mul,expSeries_const_mul]
  unfold backgroundCDF
  rw [← expSeries_cutoff,← expSeries_cutoff]
  ring

#print axioms cdf_lower
#print axioms witness_response_eq

end Watts
