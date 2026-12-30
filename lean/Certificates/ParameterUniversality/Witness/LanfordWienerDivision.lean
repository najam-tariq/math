import Witness.LanfordWienerComposition

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

def wienerTail (f : WienerCoeffs) : WienerCoeffs :=
  wienerOf (fun n => f (n+1)) (wiener_abs_tail_summable f)

@[simp] theorem wienerTail_apply (f : WienerCoeffs) (n : ℕ) : wienerTail f n=f (n+1) := rfl

theorem wienerTail_norm_le (f : WienerCoeffs) : ‖wienerTail f‖≤‖f‖ := by
  rw [wiener_norm_eq (wienerTail f),wiener_norm_tail_eq f]
  exact le_add_of_nonneg_left (abs_nonneg _)

private def wienerTailLinear : WienerCoeffs →ₗ[ℝ] WienerCoeffs where
  toFun := wienerTail
  map_add' f g := by apply lp.ext; rfl
  map_smul' c f := by apply lp.ext; rfl

def wienerTailCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  wienerTailLinear.mkContinuous 1 (fun f => by simpa only [one_mul] using wienerTail_norm_le f)

@[simp] theorem wienerTailCLM_apply (f : WienerCoeffs) : wienerTailCLM f=wienerTail f := rfl

theorem wienerEval_tail_identity {z : ℝ} (hz : |z|≤1) (f : WienerCoeffs) :
    wienerEval z f = f 0+z*wienerEval z (wienerTail f) := by
  unfold wienerEval
  rw [(wienerEval_terms_summable f hz).tsum_eq_zero_add,←tsum_mul_left,pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [wienerTail_apply,pow_succ]
  ring

private theorem wienerTail_iterate_norm_le (f : WienerCoeffs) (n : ℕ) :
    ‖(wienerTail^[n]) f‖≤‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (wienerTail_norm_le _).trans ih

private def lanfordDivisionTerms (f : WienerCoeffs) (k : ℕ) : WienerCoeffs :=
  ((-((2:ℝ)/5))^k) • ((wienerTail^[k+1]) f)

private theorem lanfordDivisionTerms_norm_summable (f : WienerCoeffs) :
    Summable (fun k => ‖lanfordDivisionTerms f k‖) := by
  have h : Summable (fun k : ℕ => ((2:ℝ)/5)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (h.mul_right ‖f‖)
  rw [lanfordDivisionTerms,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_nonneg (show 0≤(2:ℝ)/5 by norm_num)]
  exact mul_le_mul_of_nonneg_left (wienerTail_iterate_norm_le f (k+1)) (by positivity)

/-- Descending division by 1+(5/2)z. The series uses only
left shifts and is bounded on the complete coefficient space.
On the subspace vanishing at -2/5, it is the exact quotient. -/
def lanfordWienerDivide (f : WienerCoeffs) : WienerCoeffs :=
  ((2:ℝ)/5) • ∑' k, lanfordDivisionTerms f k

theorem lanfordWienerDivide_norm (f : WienerCoeffs) : ‖lanfordWienerDivide f‖≤((2:ℝ)/3)*‖f‖ := by
  have hs := lanfordDivisionTerms_norm_summable f
  have h : Summable (fun k : ℕ => ((2:ℝ)/5)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    ‖lanfordWienerDivide f‖ = ((2:ℝ)/5)*‖∑' k, lanfordDivisionTerms f k‖ := by
      rw [lanfordWienerDivide,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    _ ≤ ((2:ℝ)/5)*(∑' k, ((2:ℝ)/5)^k*‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => ?_) (h.mul_right _))
      rw [lanfordDivisionTerms,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_nonneg (show 0≤(2:ℝ)/5 by norm_num)]
      exact mul_le_mul_of_nonneg_left (wienerTail_iterate_norm_le f (k+1)) (by positivity)
    _ = _ := by
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- The geometric recurrence in coefficient space. -/
theorem lanfordWienerDivide_recurrence (f : WienerCoeffs) :
    lanfordWienerDivide f=((2:ℝ)/5) • (wienerTail f-wienerTail (lanfordWienerDivide f)) := by
  let C : WienerCoeffs := ∑' k, lanfordDivisionTerms f k
  have hs := (lanfordDivisionTerms_norm_summable f).of_norm
  have ht : (∑' k, lanfordDivisionTerms f (k+1)) =
      ((-((2:ℝ)/5))) • wienerTail C := by
    change _ = _ • wienerTailCLM C
    rw [show C = (∑' k, lanfordDivisionTerms f k) from rfl,wienerTailCLM.map_tsum hs,
      ←tsum_const_smul'' (-((2:ℝ)/5))]
    apply tsum_congr
    intro k
    rw [lanfordDivisionTerms,lanfordDivisionTerms,map_smul,wienerTailCLM_apply,←mul_smul,
      pow_succ,iterate_succ_apply']
    rw [mul_comm ((-((2:ℝ)/5))^k)]
  have h0 : lanfordDivisionTerms f 0=wienerTail f := by
    simp [lanfordDivisionTerms]
  have hc : C=wienerTail f+(-((2:ℝ)/5)) • wienerTail C := by
    calc
      C = lanfordDivisionTerms f 0+∑' k, lanfordDivisionTerms f (k+1) := hs.tsum_eq_zero_add
      _ = _ := by rw [h0,ht]
  have hShift : wienerTail (((2:ℝ)/5) • C)=((2:ℝ)/5) • wienerTail C :=
    wienerTailCLM.map_smul _ _
  change ((2:ℝ)/5) • C = ((2:ℝ)/5) • (wienerTail f-wienerTail (((2:ℝ)/5) • C))
  rw [hShift]
  congr 1
  rwa [sub_eq_add_neg,←neg_smul]

/-- Exact division wherever the numerator vanishes at the
root of the normalized linear factor. -/
theorem lanfordWienerDivide_eval {z : ℝ} (hz : |z|≤1) {f : WienerCoeffs}
    (hRoot : wienerEval (-((2:ℝ)/5)) f=0) :
    wienerEval z f=(1+(5/2)*z)*wienerEval z (lanfordWienerDivide f) := by
  let q := lanfordWienerDivide f
  have hConst (y : ℝ) (hy : |y|≤1) :
      wienerEval y f-(1+(5/2)*y)*wienerEval y q=f 0-q 0 := by
    have hh := congrArg (wienerEval y) (lanfordWienerDivide_recurrence f)
    rw [wienerEval_smul hy,wienerEval_sub hy] at hh
    change wienerEval y q=(2/5)*(wienerEval y (wienerTail f)-wienerEval y (wienerTail q)) at hh
    have he : wienerEval y (wienerTail f)=wienerEval y (wienerTail q)+(5/2)*wienerEval y q := by
      linarith only [hh]
    rw [wienerEval_tail_identity hy f,he]
    have hqq := wienerEval_tail_identity hy q
    rw [show (1+(5/2)*y)*wienerEval y q =
      wienerEval y q+(5/2)*y*wienerEval y q by ring,hqq]
    ring
  have hC := hConst (-((2:ℝ)/5)) (by norm_num)
  rw [hRoot,show 1+(5/2)*(-((2:ℝ)/5))=0 by norm_num,zero_mul,sub_zero] at hC
  exact sub_eq_zero.mp ((hConst z hz).trans hC.symm)

private theorem tail_iterate_add (f g : WienerCoeffs) (n : ℕ) :
    (wienerTail^[n]) (f+g)=(wienerTail^[n]) f+(wienerTail^[n]) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply' wienerTail n,ih]
    exact wienerTailCLM.map_add _ _

private theorem tail_iterate_smul (c : ℝ) (f : WienerCoeffs) (n : ℕ) :
    (wienerTail^[n]) (c • f)=c • (wienerTail^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply' wienerTail n,ih]
    exact wienerTailCLM.map_smul _ _

private def lanfordWienerDivideLinear : WienerCoeffs →ₗ[ℝ] WienerCoeffs where
  toFun := lanfordWienerDivide
  map_add' f g := by
    unfold lanfordWienerDivide
    have he (n : ℕ) : lanfordDivisionTerms (f+g) n =
        lanfordDivisionTerms f n+lanfordDivisionTerms g n := by
      simp only [lanfordDivisionTerms,tail_iterate_add,smul_add]
    simp_rw [he]
    rw [(lanfordDivisionTerms_norm_summable f).of_norm.tsum_add
      (lanfordDivisionTerms_norm_summable g).of_norm,smul_add]
  map_smul' c f := by
    change lanfordWienerDivide (c • f)=c • lanfordWienerDivide f
    unfold lanfordWienerDivide
    have he (n : ℕ) : lanfordDivisionTerms (c • f) n=c • lanfordDivisionTerms f n := by
      simp only [lanfordDivisionTerms,tail_iterate_smul]
      exact smul_comm _ _ _
    simp_rw [he]
    rw [tsum_const_smul'' c]
    exact smul_comm _ _ _

/-- Descending normalized division is a bounded linear
operator on the entire coefficient space. -/
def lanfordWienerDivideCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  lanfordWienerDivideLinear.mkContinuous ((2:ℝ)/3) lanfordWienerDivide_norm

@[simp] theorem lanfordWienerDivideCLM_apply (f : WienerCoeffs) :
    lanfordWienerDivideCLM f=lanfordWienerDivide f := rfl

#print axioms wienerTail_norm_le
#print axioms lanfordWienerDivide_norm
#print axioms lanfordWienerDivide_recurrence
#print axioms lanfordWienerDivide_eval
#print axioms lanfordWienerDivideCLM_apply

end
end FeigenbaumTangency
