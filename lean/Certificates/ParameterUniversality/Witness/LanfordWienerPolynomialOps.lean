import Witness.LanfordWienerColumns

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology NNReal BigOperators Polynomial
noncomputable section

@[simp] theorem wienerPolynomial_monomial (n : ℕ) (a : ℝ) :
    wienerPolynomial (Polynomial.monomial n a)=wienerMonomial n a := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,wienerMonomial_apply,coeff_monomial]
  by_cases h : i=n
  · subst i
    simp
  · rw [if_neg h,if_neg (Ne.symm h)]

@[simp] theorem wienerPolynomial_C (a : ℝ) : wienerPolynomial (C a)=wienerConst a := by
  rw [←monomial_zero_left,wienerPolynomial_monomial]

@[simp] theorem wienerPolynomial_X : wienerPolynomial (X : ℝ[X])=wienerX := by
  rw [←monomial_one_one_eq_X,wienerPolynomial_monomial]

@[simp] theorem wienerPolynomial_zero : wienerPolynomial (0 : ℝ[X])=0 := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_zero,lp.coeFn_zero,Pi.zero_apply]

@[simp] theorem wienerPolynomial_one : wienerPolynomial (1 : ℝ[X])=wienerConst 1 := by
  rw [←C_1,wienerPolynomial_C]

@[simp] theorem wienerPolynomial_add (p q : ℝ[X]) :
    wienerPolynomial (p+q)=wienerPolynomial p+wienerPolynomial q := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_add,lp.coeFn_add,Pi.add_apply]

@[simp] theorem wienerPolynomial_neg (p : ℝ[X]) : wienerPolynomial (-p)= -wienerPolynomial p := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_neg,lp.coeFn_neg,Pi.neg_apply]

@[simp] theorem wienerPolynomial_sub (p q : ℝ[X]) :
    wienerPolynomial (p-q)=wienerPolynomial p-wienerPolynomial q := by
  simp only [sub_eq_add_neg,wienerPolynomial_add,wienerPolynomial_neg]

@[simp] theorem wienerPolynomial_mul (p q : ℝ[X]) :
    wienerPolynomial (p*q)=wienerMul (wienerPolynomial p) (wienerPolynomial q) := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_mul,wienerMul_apply]

@[simp] theorem wienerPolynomial_smul (c : ℝ) (p : ℝ[X]) :
    wienerPolynomial (c • p)=c • wienerPolynomial p := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_smul,lp.coeFn_smul,Pi.smul_apply]

theorem wienerPolynomial_C_mul (c : ℝ) (p : ℝ[X]) :
    wienerPolynomial (C c*p)=c • wienerPolynomial p := by
  apply lp.ext
  funext i
  simp only [wienerPolynomial_apply,coeff_C_mul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

@[simp] theorem wienerPolynomial_pow (p : ℝ[X]) (n : ℕ) :
    wienerPolynomial (p^n)=wienerPow (wienerPolynomial p) n := by
  induction n with
  | zero => simp [wienerPow]
  | succ n ih => rw [pow_succ,wienerPolynomial_mul,ih,wienerPow]

private theorem wienerPolynomial_sum {ι : Type*} (s : Finset ι) (p : ι→ℝ[X]) :
    wienerPolynomial (∑ i∈s,p i)=∑ i∈s,wienerPolynomial (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,wienerPolynomial_add,ih]

/-- Finite polynomial substitution agrees exactly with the
infinite-series implementation; the outer support is finite. -/
theorem wienerPolynomial_comp (p q : ℝ[X]) :
    wienerPolynomial (p.comp q)=wienerComp (wienerPolynomial p) (wienerPolynomial q) := by
  unfold wienerComp
  rw [tsum_eq_sum (s:=p.support) (fun i hi => by simp [notMem_support_iff.mp hi])]
  rw [comp_eq_sum_left,Polynomial.sum_def,wienerPolynomial_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [wienerPolynomial_C_mul,wienerPolynomial_pow,wienerPolynomial_apply]

/-- The inner-series derivative agrees with the ordinary
polynomial derivative on finite input. -/
theorem wienerPolynomial_comp_derivative (p q : ℝ[X]) :
    wienerCompInnerDerivative (wienerPolynomial p) (wienerPolynomial q) =
      wienerPolynomial (p.derivative.comp q) := by
  rw [wienerPolynomial_comp]
  unfold wienerCompInnerDerivative wienerComp
  apply tsum_congr
  intro n
  simp only [wienerPolynomial_apply,coeff_derivative]
  congr 1
  push_cast
  ring

/-- The bounded descending quotient agrees with exact
polynomial division on every polynomial divisible by A. -/
theorem lanfordWienerDivide_polynomial {P Q : ℝ[X]}
    (h : (1+C (5/2)*X)*Q=P) :
    lanfordWienerDivide (wienerPolynomial P)=wienerPolynomial Q := by
  have hRoot : wienerEval (-((2:ℝ)/5)) (wienerPolynomial P)=0 := by
    rw [wienerEval_polynomial,←h,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X]
    norm_num
  apply wienerCoeffs_eq_of_eventually_eval_eq
  have hN : Metric.ball (0:ℝ) (1/4)∈𝓝 (0:ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
  filter_upwards [hN] with z hz
  have hl : |z|<(1:ℝ)/4 := by
    simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hz
  have hz₁ : |z|≤1 := hl.le.trans (by norm_num)
  have hDen : 1+(5/2)*z≠0 := by have hh := (abs_lt.mp hl).1; linarith only [hh]
  apply mul_left_cancel₀ hDen
  rw [←lanfordWienerDivide_eval hz₁ hRoot,wienerEval_polynomial,wienerEval_polynomial,←h,eval_mul,
    eval_add,eval_one,eval_mul,eval_C,eval_X]

#print axioms wienerPolynomial_comp
#print axioms wienerPolynomial_comp_derivative
#print axioms lanfordWienerDivide_polynomial

end
end FeigenbaumTangency
