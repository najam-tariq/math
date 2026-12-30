import Mathlib

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

/-- Real absolutely summable power-series coefficients, with
the ordinary coefficient norm (before weighting coordinate 0). -/
abbrev WienerCoeffs := lp (fun _ : ℕ => ℝ) (1 : ℝ≥0∞)

instance wiener_fact_one : Fact ((1:ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

theorem wiener_abs_summable (f : WienerCoeffs) : Summable (fun n => |f n|) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (1:ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using h

theorem wiener_norm_eq (f : WienerCoeffs) : ‖f‖ = ∑' n, |f n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one,div_one,Real.rpow_one,Real.norm_eq_abs]

def wienerOf (a : ℕ → ℝ) (ha : Summable fun n => |a n|) : WienerCoeffs :=
  ⟨a,memℓp_gen (by simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using ha)⟩

@[simp] theorem wienerOf_apply (a : ℕ → ℝ) (ha) (n : ℕ) : wienerOf a ha n=a n := rfl

theorem wiener_abs_coeff_le (f : WienerCoeffs) (n : ℕ) : |f n|≤‖f‖ := by
  rw [wiener_norm_eq]
  exact (wiener_abs_summable f).le_tsum n (fun _ _ => abs_nonneg _)

theorem wienerEval_terms_abs_summable (f : WienerCoeffs) {z : ℝ} (hz : |z|≤1) :
    Summable (fun n => |f n*z^n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (wiener_abs_summable f)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

theorem wienerEval_terms_summable (f : WienerCoeffs) {z : ℝ} (hz : |z|≤1) :
    Summable (fun n => f n*z^n) :=
  (by simpa only [Real.norm_eq_abs] using wienerEval_terms_abs_summable f hz :
    Summable (fun n => ‖f n*z^n‖)).of_norm

def wienerEval (z : ℝ) (f : WienerCoeffs) : ℝ := ∑' n, f n*z^n

theorem wienerEval_abs_le {z : ℝ} (hz : |z|≤1) (f : WienerCoeffs) : |wienerEval z f|≤‖f‖ := by
  have hs := wienerEval_terms_abs_summable f hz
  have hh := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
    Summable (fun n => ‖f n*z^n‖))
  simp only [Real.norm_eq_abs] at hh
  unfold wienerEval
  rw [wiener_norm_eq]
  exact hh.trans (hs.tsum_le_tsum (fun n => by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)) (wiener_abs_summable f))

private def wienerEvalLinear (z : ℝ) (hz : |z|≤1) : WienerCoeffs →ₗ[ℝ] ℝ where
  toFun := wienerEval z
  map_add' f g := by
    unfold wienerEval
    simp only [lp.coeFn_add,Pi.add_apply,add_mul]
    exact (wienerEval_terms_summable f hz).tsum_add (wienerEval_terms_summable g hz)
  map_smul' c f := by
    change (∑' n, (c*f n)*z^n)=c*(∑' n, f n*z^n)
    simp only [mul_assoc,tsum_mul_left]

/-- Evaluation is continuous even at the real endpoints
of the unit disk, by absolute coefficient summability. -/
def wienerEvalCLM (z : ℝ) (hz : |z|≤1) : WienerCoeffs →L[ℝ] ℝ :=
  (wienerEvalLinear z hz).mkContinuous 1 (fun f => by
    simpa only [one_mul,Real.norm_eq_abs] using wienerEval_abs_le hz f)

@[simp] theorem wienerEvalCLM_apply (z : ℝ) (hz) (f : WienerCoeffs) :
    wienerEvalCLM z hz f = wienerEval z f := rfl

theorem wienerEval_add {z : ℝ} (hz : |z|≤1) (f g : WienerCoeffs) :
    wienerEval z (f+g)=wienerEval z f+wienerEval z g := (wienerEvalCLM z hz).map_add f g

theorem wienerEval_sub {z : ℝ} (hz : |z|≤1) (f g : WienerCoeffs) :
    wienerEval z (f-g)=wienerEval z f-wienerEval z g := (wienerEvalCLM z hz).map_sub f g

theorem wienerEval_smul {z : ℝ} (hz : |z|≤1) (a : ℝ) (f : WienerCoeffs) :
    wienerEval z (a • f)=a*wienerEval z f := (wienerEvalCLM z hz).map_smul a f

theorem wienerEval_zero_arg (f : WienerCoeffs) : wienerEval 0 f=f 0 := by
  unfold wienerEval
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

def wienerMonomial (n : ℕ) (a : ℝ) : WienerCoeffs :=
  lp.single 1 n a

theorem wienerMonomial_apply (n : ℕ) (a : ℝ) (i : ℕ) :
    wienerMonomial n a i = if i=n then a else 0 := by
  by_cases h : i=n
  · subst i
    simp [wienerMonomial]
  · simp [wienerMonomial,h]

theorem wienerMonomial_norm (n : ℕ) (a : ℝ) : ‖wienerMonomial n a‖=|a| := by
  rw [wiener_norm_eq,tsum_eq_single n]
  · simp [wienerMonomial_apply]
  · intro i hi
    simp [wienerMonomial_apply,hi]

theorem wienerEval_monomial (z : ℝ) (n : ℕ) (a : ℝ) :
    wienerEval z (wienerMonomial n a)=a*z^n := by
  unfold wienerEval
  rw [tsum_eq_single n]
  · simp [wienerMonomial_apply]
  · intro i hi
    simp [wienerMonomial_apply,hi]

abbrev wienerConst := wienerMonomial 0
abbrev wienerX := wienerMonomial 1 1

set_option maxHeartbeats 800000 in
/-- The actual Cauchy convolution is absolutely summable. -/
def wienerMul (f g : WienerCoeffs) : WienerCoeffs :=
  wienerOf (fun n => ∑ kl∈Finset.antidiagonal n, f kl.1*g kl.2) (by
    simpa only [Real.norm_eq_abs] using
      summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f:=fun n => f n) (g:=fun n => g n)
        (by simpa only [Real.norm_eq_abs] using wiener_abs_summable f)
        (by simpa only [Real.norm_eq_abs] using wiener_abs_summable g))

@[simp] theorem wienerMul_apply (f g : WienerCoeffs) (n : ℕ) :
    wienerMul f g n=∑ kl∈Finset.antidiagonal n, f kl.1*g kl.2 := rfl

theorem wienerMul_norm_le (f g : WienerCoeffs) : ‖wienerMul f g‖≤‖f‖*‖g‖ := by
  simp only [wiener_norm_eq]
  have hf := wiener_abs_summable f
  have hg := wiener_abs_summable g
  have hAbs := summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg hf hg (fun _ => abs_nonneg _) fun _ => abs_nonneg _)
  have hMul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => |f n|) (g := fun n => |g n|)
    (by simpa only [Real.norm_eq_abs,abs_abs] using hf)
    (by simpa only [Real.norm_eq_abs,abs_abs] using hg)
  rw [hMul]
  refine (wiener_abs_summable (wienerMul f g)).tsum_le_tsum (fun n => ?_) hAbs
  rw [wienerMul_apply,←Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs,abs_mul] using norm_sum_le (Finset.antidiagonal n)
    (fun kl : ℕ×ℕ => f kl.1*g kl.2)

theorem wienerEval_mul {z : ℝ} (hz : |z|≤1) (f g : WienerCoeffs) :
    wienerEval z (wienerMul f g)=wienerEval z f*wienerEval z g := by
  unfold wienerEval
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (by simpa only [Real.norm_eq_abs] using wienerEval_terms_abs_summable f hz)
    (by simpa only [Real.norm_eq_abs] using wienerEval_terms_abs_summable g hz)]
  apply tsum_congr
  intro n
  rw [wienerMul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro kl hkl
  rw [←Finset.mem_antidiagonal.mp hkl,pow_add]
  ring

#print axioms wiener_norm_eq
#print axioms wienerEval_abs_le
#print axioms wienerMul_norm_le
#print axioms wienerEval_mul

end
end FeigenbaumTangency
