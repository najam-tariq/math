import NT.NetworkScience.CascadeWindows.ModelBridge
import Mathlib.Analysis.Normed.Group.Tannery

open Filter
open scoped Topology Nat

namespace Watts

theorem degreeBinomialMass_bounds {z : ℝ} (hz : 0 ≤ z) {n : ℕ}
    (hn : z ≤ (n : ℝ)+1) (k : ℕ) :
    0 ≤ degreeBinomialMass z n k ∧ degreeBinomialMass z n k ≤ z^k/(k ! : ℝ) := by
  let p : ℝ := z/((n : ℝ)+1)
  have hd : 0 < (n : ℝ)+1 := by positivity
  have hp₀ : 0 ≤ p := div_nonneg hz hd.le
  have hp₁ : p ≤ 1 := (div_le_one hd).mpr hn
  have hpn : (n : ℝ)*p ≤ z := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ hd]
    nlinarith
  change 0 ≤ (n.choose k : ℝ)*p^k*(1-p)^(n-k) ∧
    (n.choose k : ℝ)*p^k*(1-p)^(n-k) ≤ _
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _),?_⟩
  calc
    _ ≤ (n.choose k : ℝ)*p^k*1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self _ hp₀)) (by positivity)
    _ ≤ ((n : ℝ)^k/(k ! : ℝ))*p^k := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (by positivity)
    _ = ((n : ℝ)*p)^k/(k ! : ℝ) := by rw [mul_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpn _) (by positivity)

noncomputable def finiteDegreeCriterion (L : Law) (z : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (((j+2 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) *
    degreeBinomialMass z n (j+2)*vulnerability L (j+2)

theorem finite_degree_criterion_limit (L : Law) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (finiteDegreeCriterion L z) atTop (𝓝 (eq5LHS L z)) := by
  unfold finiteDegreeCriterion eq5LHS
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun j : ℕ => z^2*(z^j/(j ! : ℝ))) ((Real.summable_pow_div_factorial z).mul_left (z^2))
  · intro j
    exact ((degree_binomial_limit z (j+2)).const_mul
      (((j+2 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ))).mul_const _
  · obtain ⟨N,hN⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop N] with n hn
    intro j
    have hNz : z ≤ (n : ℝ)+1 :=
      hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
    have hm := degreeBinomialMass_bounds hz hNz (j+2)
    have hv := vulnerability_bounds L (show 0 < j+2 by omega)
    have hfac : (0 : ℝ) ≤ (((j+2 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) := by positivity
    have ha : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hb : (0 : ℝ) < ((j+2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j+2 by omega)
    have hj : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have he : (((j+2 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) * (z^(j+2)/((j+2)! : ℝ)) =
        z^2*(z^j/(j ! : ℝ)) := by
      rw [Nat.factorial_succ (j+1),Nat.factorial_succ j,Nat.cast_mul,Nat.cast_mul,pow_add]
      field_simp [ha.ne',hb.ne',hj.ne']
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hfac hm.1) hv.1)]
    calc
      _ ≤ (((j+2 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) * degreeBinomialMass z n (j+2) := by
        simpa using mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hfac hm.1)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm.2 hfac).trans_eq he

/-- Convergence of the degree-distribution criterion, including its
quadratically weighted tail. This is an expectation statement, not a graph
exploration or single-seed cascade limit. -/
theorem finite_normalized_criterion_limit (L : Law) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => finiteDegreeCriterion L z n / ((n : ℝ)*(z/((n : ℝ)+1))))
      atTop (𝓝 (response L z)) := by
  have h := (finite_degree_criterion_limit L hz.le).div (degree_mean_limit z) hz.ne'
  rw [eq5_eq, mul_div_cancel_left₀ _ hz.ne'] at h
  exact h

#print axioms finite_normalized_criterion_limit

end Watts
