import Witness.LanfordWienerCoefficients

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

def wienerPow (f : WienerCoeffs) : ℕ → WienerCoeffs
  | 0 => wienerConst 1
  | n+1 => wienerMul (wienerPow f n) f

theorem wienerPow_norm_le (f : WienerCoeffs) (n : ℕ) : ‖wienerPow f n‖≤‖f‖^n := by
  induction n with
  | zero => simp [wienerPow,wienerMonomial_norm]
  | succ n ih =>
    rw [wienerPow,pow_succ]
    exact (wienerMul_norm_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem wienerEval_pow {z : ℝ} (hz : |z|≤1) (f : WienerCoeffs) (n : ℕ) :
    wienerEval z (wienerPow f n)=(wienerEval z f)^n := by
  induction n with
  | zero => simp [wienerPow,wienerEval_monomial]
  | succ n ih => rw [wienerPow,wienerEval_mul hz,ih,pow_succ]

/-- Compose inside the complete coefficient space by summing
the scaled convolution powers. -/
def wienerComp (H Z : WienerCoeffs) : WienerCoeffs :=
  ∑' n, H n • wienerPow Z n

theorem wienerComp_terms_norm_summable (H Z : WienerCoeffs) (hZ : ‖Z‖≤1) :
    Summable (fun n => ‖H n • wienerPow Z n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (wiener_abs_summable H)
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ((wienerPow_norm_le Z n).trans
    (pow_le_one₀ (norm_nonneg _) hZ))

theorem wienerComp_norm_le (H Z : WienerCoeffs) (hZ : ‖Z‖≤1) : ‖wienerComp H Z‖≤‖H‖ := by
  have hs := wienerComp_terms_norm_summable H Z hZ
  rw [wiener_norm_eq H]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) (wiener_abs_summable H))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ((wienerPow_norm_le Z n).trans
    (pow_le_one₀ (norm_nonneg _) hZ))

theorem wienerEval_comp {z : ℝ} (hz : |z|≤1) (H Z : WienerCoeffs) (hZ : ‖Z‖≤1) :
    wienerEval z (wienerComp H Z)=wienerEval (wienerEval z Z) H := by
  change (wienerEvalCLM z hz) (∑' n, H n • wienerPow Z n)=_
  rw [(wienerEvalCLM z hz).map_tsum (wienerComp_terms_norm_summable H Z hZ).of_norm]
  apply tsum_congr
  intro n
  rw [map_smul,wienerEvalCLM_apply,wienerEval_pow hz,smul_eq_mul]

theorem wiener_abs_tail_summable (H : WienerCoeffs) : Summable (fun n => |H (n+1)|) :=
  (summable_nat_add_iff 1).mpr (wiener_abs_summable H)

theorem wiener_norm_tail_eq (H : WienerCoeffs) : ‖H‖=|H 0|+∑' n, |H (n+1)| := by
  rw [wiener_norm_eq,(wiener_abs_summable H).tsum_eq_zero_add]

/-- The first-order factor in the nonconstant composition
bound keeps the real contraction domain large enough. -/
theorem wienerComp_sub_const_norm (H Z : WienerCoeffs) (hZ : ‖Z‖≤1) :
    ‖wienerComp H Z-wienerConst (H 0)‖ ≤ ‖Z‖*(∑' n, |H (n+1)|) := by
  have hs := wienerComp_terms_norm_summable H Z hZ
  have hst := (summable_nat_add_iff 1).mpr hs
  have h0 : H 0 • wienerPow Z 0 = wienerConst (H 0) := by
    apply lp.ext
    funext n
    change H 0*wienerMonomial 0 1 n=wienerMonomial 0 (H 0) n
    rw [wienerMonomial_apply,wienerMonomial_apply]
    split <;> simp
  unfold wienerComp
  rw [hs.of_norm.tsum_eq_zero_add,h0,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hst).trans ?_
  rw [←tsum_mul_left]
  refine hst.tsum_le_tsum (fun n => ?_) ((wiener_abs_tail_summable H).mul_left ‖Z‖)
  rw [norm_smul,Real.norm_eq_abs,mul_comm ‖Z‖]
  refine mul_le_mul_of_nonneg_left ((wienerPow_norm_le Z _).trans ?_) (abs_nonneg _)
  rw [pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hZ)

theorem wienerMonomial_add_coeff (i : ℕ) (a b : ℝ) :
    wienerMonomial i a+wienerMonomial i b=wienerMonomial i (a+b) := by
  apply lp.ext
  funext n
  change wienerMonomial i a n+wienerMonomial i b n = wienerMonomial i (a+b) n
  simp only [wienerMonomial_apply]
  split <;> simp

theorem wienerMonomial_smul (i : ℕ) (a b : ℝ) :
    a • wienerMonomial i b=wienerMonomial i (a*b) := by
  apply lp.ext
  funext n
  change a*wienerMonomial i b n=wienerMonomial i (a*b) n
  simp only [wienerMonomial_apply]
  split <;> simp

theorem wienerMonomial_neg (i : ℕ) (a : ℝ) :
    -wienerMonomial i a=wienerMonomial i (-a) := by
  apply lp.ext
  funext n
  change -(wienerMonomial i a n)=wienerMonomial i (-a) n
  simp only [wienerMonomial_apply]
  split <;> simp

theorem wienerMul_sub_left (a b c : WienerCoeffs) :
    wienerMul (a-b) c=wienerMul a c-wienerMul b c := by
  apply lp.ext
  funext n
  change wienerMul (a-b) c n = wienerMul a c n-wienerMul b c n
  simp only [wienerMul_apply,lp.coeFn_sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem wienerMul_sub_right (a b c : WienerCoeffs) :
    wienerMul a (b-c)=wienerMul a b-wienerMul a c := by
  apply lp.ext
  funext n
  change wienerMul a (b-c) n = wienerMul a b n-wienerMul a c n
  simp only [wienerMul_apply,lp.coeFn_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem wienerMul_add_left (a b c : WienerCoeffs) :
    wienerMul (a+b) c=wienerMul a c+wienerMul b c := by
  apply lp.ext
  funext n
  change wienerMul (a+b) c n = wienerMul a c n+wienerMul b c n
  simp only [wienerMul_apply,lp.coeFn_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem wienerMul_add_right (a b c : WienerCoeffs) :
    wienerMul a (b+c)=wienerMul a b+wienerMul a c := by
  apply lp.ext
  funext n
  change wienerMul a (b+c) n = wienerMul a b n+wienerMul a c n
  simp only [wienerMul_apply,lp.coeFn_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem wienerMul_monomial (i j : ℕ) (a b : ℝ) :
    wienerMul (wienerMonomial i a) (wienerMonomial j b)=wienerMonomial (i+j) (a*b) := by
  apply lp.ext
  funext n
  rw [wienerMul_apply,wienerMonomial_apply]
  by_cases hn : n=i+j
  · subst n
    rw [if_pos rfl,Finset.sum_eq_single (i,j)]
    · simp [wienerMonomial_apply]
    · intro k _ hk
      by_cases h : k.1=i
      · have h' : k.2≠j := fun hh => hk (Prod.ext h hh)
        simp [wienerMonomial_apply,h']
      · simp [wienerMonomial_apply,h]
    · intro hk
      exact (hk (Finset.mem_antidiagonal.mpr rfl)).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h : k.1=i
    · have h' : k.2≠j := by
        intro hh
        apply hn
        simpa only [h,hh] using (Finset.mem_antidiagonal.mp hk).symm
      simp [wienerMonomial_apply,h']
    · simp [wienerMonomial_apply,h]

#print axioms wienerEval_comp
#print axioms wienerComp_sub_const_norm
#print axioms wienerMul_monomial

end
end FeigenbaumTangency
