import Witness.LanfordWienerCenterReplay

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

theorem wienerMul_smul_left (c : ℝ) (f g : WienerCoeffs) :
    wienerMul (c • f) g=c • wienerMul f g := by
  apply lp.ext
  funext n
  change wienerMul (c • f) g n=c*wienerMul f g n
  simp only [wienerMul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem wienerMul_smul_right (c : ℝ) (f g : WienerCoeffs) :
    wienerMul f (c • g)=c • wienerMul f g := by
  apply lp.ext
  funext n
  change wienerMul f (c • g) n=c*wienerMul f g n
  simp only [wienerMul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Cauchy multiplication is a bounded bilinear map on
the actual complete coefficient space. -/
theorem wienerMul_isBoundedBilinear :
    IsBoundedBilinearMap ℝ (fun p : WienerCoeffs×WienerCoeffs => wienerMul p.1 p.2) where
  add_left := wienerMul_add_left
  add_right := wienerMul_add_right
  smul_left := wienerMul_smul_left
  smul_right := wienerMul_smul_right
  bound := ⟨1,zero_lt_one,fun x y => by simpa only [one_mul] using wienerMul_norm_le x y⟩

def wienerMulCLM : WienerCoeffs →L[ℝ] WienerCoeffs →L[ℝ] WienerCoeffs :=
  wienerMul_isBoundedBilinear.toContinuousLinearMap

@[simp] theorem wienerMulCLM_apply (x y : WienerCoeffs) : wienerMulCLM x y=wienerMul x y := rfl

theorem wienerMulCLM_norm_left (x : WienerCoeffs) : ‖wienerMulCLM x‖≤‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_norm_le x)

theorem wienerMulCLM_norm_right (x : WienerCoeffs) : ‖wienerMulCLM.flip x‖≤‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  have h := wienerMul_norm_le y x
  simpa only [mul_comm ‖y‖ ‖x‖] using h

private theorem unit_eval_nhds_zero : {z : ℝ | |z|≤1}∈𝓝 (0:ℝ) := by
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
    (show (0:ℝ)<1 by norm_num))) (fun z hz => by
      have hh : |z|<1 := by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hz
      exact hh.le)

theorem wienerMul_comm (f g : WienerCoeffs) : wienerMul f g=wienerMul g f := by
  apply wienerCoeffs_eq_of_eventually_eval_eq
  filter_upwards [unit_eval_nhds_zero] with z hz
  rw [wienerEval_mul hz,wienerEval_mul hz,mul_comm]

theorem wienerMul_assoc (f g h : WienerCoeffs) : wienerMul (wienerMul f g) h=wienerMul f (wienerMul g h) := by
  apply wienerCoeffs_eq_of_eventually_eval_eq
  filter_upwards [unit_eval_nhds_zero] with z hz
  simp only [wienerEval_mul hz,mul_assoc]

theorem wienerMul_one_left (f : WienerCoeffs) : wienerMul (wienerConst 1) f=f := by
  apply wienerCoeffs_eq_of_eventually_eval_eq
  filter_upwards [unit_eval_nhds_zero] with z hz
  simp only [wienerEval_mul hz,wienerEval_monomial,pow_zero,mul_one,one_mul]

private theorem wienerMul_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→WienerCoeffs} {f' g' : E→L[ℝ] WienerCoeffs} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => wienerMul (f y) (g y))
      ((wienerMulCLM (f x)).comp g'+(wienerMulCLM.flip (g x)).comp f') x := by
  have h := (wienerMul_isBoundedBilinear.hasFDerivAt (f x,g x)).comp x (hf.prodMk hg)
  convert h using 1

/-- The Fréchet derivative of the actual convolution power. -/
theorem wienerPow_hasFDerivAt (f : WienerCoeffs) (n : ℕ) :
    HasFDerivAt (fun x => wienerPow x (n+1))
      (((n+1:ℕ):ℝ) • wienerMulCLM (wienerPow f n)) f := by
  induction n with
  | zero =>
    have he : (fun x : WienerCoeffs => wienerPow x (0+1)) = id := by
      funext x
      exact wienerMul_one_left x
    rw [he]
    have hm : wienerMulCLM (wienerPow f 0)=ContinuousLinearMap.id ℝ WienerCoeffs := by
      apply ContinuousLinearMap.ext
      intro x
      exact wienerMul_one_left x
    simpa only [hm,Nat.zero_add,Nat.cast_one,one_smul] using (hasFDerivAt_id f)
  | succ n ih =>
    have hh := wienerMul_hasFDerivAt ih (hasFDerivAt_id f)
    change HasFDerivAt (fun x => wienerMul (wienerPow x (n+1)) x)
      (((n+1+1:ℕ):ℝ) • wienerMulCLM (wienerPow f (n+1))) f
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,
      wienerMulCLM_apply,wienerMul_smul_left,wienerPow,Nat.cast_add,Nat.cast_one,id_eq]
    have he : wienerMul (wienerMul (wienerPow f n) y) f =
        wienerMul (wienerMul (wienerPow f n) f) y := by
      rw [wienerMul_assoc (wienerPow f n) y f,wienerMul_comm y f,
        ←wienerMul_assoc (wienerPow f n) f y]
    rw [he,add_smul,one_smul]
    abel

/-- Uniform op-norm bound on the differentiated power. -/
theorem wienerPow_derivative_norm_le {f : WienerCoeffs} {R : ℝ} (hf : ‖f‖≤R) (n : ℕ) :
    ‖(((n+1:ℕ):ℝ) • wienerMulCLM (wienerPow f n) : WienerCoeffs →L[ℝ] WienerCoeffs)‖ ≤
      ((n+1:ℕ):ℝ)*R^n := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (((wienerMulCLM_norm_left _).trans (wienerPow_norm_le f n)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hf _)) (by positivity)

#print axioms wienerMul_isBoundedBilinear
#print axioms wienerPow_hasFDerivAt
#print axioms wienerPow_derivative_norm_le

end
end FeigenbaumTangency
