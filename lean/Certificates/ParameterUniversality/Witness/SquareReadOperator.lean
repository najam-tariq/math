import Witness.ShapeEndpointGluing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace FeigenbaumTangency

open Set Filter Function MeasureTheory
open scoped Topology Interval
noncomputable section

def squareReadOperator (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  (1/2)*(∫ t in (0:ℝ)..1, deriv (deriv f) (t*x))

theorem deriv_zero_of_even {f : ℝ→ℝ} (hf : Function.Even f) : deriv f 0=0 := by
  have he : (fun x : ℝ => f (-x))=f := funext hf
  have h := deriv_comp_neg (f:=f) (x:=0)
  rw [he,neg_zero] at h
  linarith only [h]

theorem squareReadOperator_eq_derivative_quotient {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f) {x : ℝ} (hx : x≠0) :
    squareReadOperator f x=deriv f x/(2*x) := by
  have hF : ContDiff ℝ 1 (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.of_le (by simp)
  unfold squareReadOperator
  rw [intervalIntegral.integral_comp_mul_right _ hx,zero_mul,one_mul,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hF.contDiffOn, deriv_zero_of_even hEven,sub_zero,smul_eq_mul]
  ring_nf

theorem squareReadOperator_bound {f : ℝ→ℝ} {B x : ℝ} (hx : |x|≤1)
    (hB : ∀ y, |y|≤1 → |deriv (deriv f) y|≤B) :
    |squareReadOperator f x|≤B/2 := by
  have h : ‖∫ t in (0:ℝ)..1, deriv (deriv f) (t*x)‖≤B*|(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have htc : t∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
      rw [Real.norm_eq_abs]
      apply hB
      rw [abs_mul,abs_of_nonneg htc.1]
      exact (mul_le_mul_of_nonneg_right htc.2 (abs_nonneg _)).trans (by simpa using hx))
  simp only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at h
  unfold squareReadOperator
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [h]

/-- A weighted integral along the segment from zero to x. Writing
the weights explicitly makes derivative loss visible. -/
def scaledAverage (m : ℕ) (g : ℝ→ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, t^m*g (t*x)

private theorem shapeSmooth_deriv {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

private theorem shapeSmooth_finite {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) :
    ContDiff ℝ n f := hf.of_le (show ((n:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
      from WithTop.coe_le_coe.mpr le_top)

/-- The segment average is differentiable also at zero. Each
differentiation adds one power of the integration variable. -/
theorem scaledAverage_hasDerivAt (m : ℕ) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt (scaledAverage m g) (scaledAverage (m+1) (deriv g) x) x := by
  let M := |x|+1
  have hC : Continuous (deriv g) := hg.continuous_deriv_one
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:= -M) (b:=M)).exists_bound_of_continuousOn hC.continuousOn
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hT (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : t∈Icc (0:ℝ) 1 :=
    Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
  have hc (y : ℝ) : Continuous (fun t : ℝ => t^m*g (t*y)) := by
    have h : Continuous (fun t : ℝ => t*y) := continuous_id.mul continuous_const
    exact (continuous_id.pow m).mul (hg.continuous.comp h)
  have hc' : Continuous (fun t : ℝ => t^(m+1)*deriv g (t*x)) := by
    have h : Continuous (fun t : ℝ => t*x) := continuous_id.mul continuous_const
    exact (continuous_id.pow _).mul (hC.comp h)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=1) (s:=Metric.ball x 1) (bound:=fun _ : ℝ => K)
    (F:=fun y t => t^m*g (t*y)) (F':=fun y t => t^(m+1)*deriv g (t*y))
    (Metric.ball_mem_nhds _ zero_lt_one) (Eventually.of_forall (fun y => (hc y).aestronglyMeasurable))
    ((hc x).intervalIntegrable _ _) hc'.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · apply Eventually.of_forall
    intro t ht y hy
    have ht' := hT t ht
    have hyM : |y|≤M := by
      rw [Metric.mem_ball,Real.dist_eq] at hy
      have hh := (abs_sub_abs_le_abs_sub y x).trans hy.le
      dsimp only [M]
      linarith only [hh]
    have htx : |t*y|≤M := by
      rw [abs_mul,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans hyM
    have hDJ := (hB _ (abs_le.mp htx)).trans (show B≤K from le_max_left _ _)
    rw [norm_mul,Real.norm_eq_abs,abs_pow,abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht'.1 ht'.2)).trans hDJ
  · apply Eventually.of_forall
    intro t _ y _
    have h_lin : HasDerivAt (fun u : ℝ => t*u) t y := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul t
    have h := (((hg.differentiable (by norm_num) (t*y)).hasDerivAt).comp y h_lin).const_mul (t^m)
    convert h using 1
    simp only [pow_succ]
    ring

theorem scaledAverage_deriv (m : ℕ) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) :
    deriv (scaledAverage m g) = scaledAverage (m+1) (deriv g) :=
  funext (fun x => (scaledAverage_hasDerivAt m hg x).deriv)

theorem scaledAverage_smooth (m : ℕ) {g : ℝ→ℝ} (hg : ContDiff ℝ shapeSmoothOrder g) :
    ContDiff ℝ shapeSmoothOrder (scaledAverage m g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing m g with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x =>
      (scaledAverage_hasDerivAt m (hg.of_le (by simp [shapeSmoothOrder])) x).continuousAt))
  | succ n ih =>
    have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp [shapeSmoothOrder])
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (scaledAverage_hasDerivAt m hg₁ x).differentiableAt,by simp,?_⟩
    rw [scaledAverage_deriv m hg₁]
    exact ih (m+1) (shapeSmooth_deriv hg)

theorem iteratedDeriv_scaledAverage (n m : ℕ) {g : ℝ→ℝ}
    (hg : ContDiff ℝ shapeSmoothOrder g) :
    iteratedDeriv n (scaledAverage m g)=scaledAverage (m+n) (iteratedDeriv n g) := by
  induction n generalizing m g with
  | zero => simp only [iteratedDeriv_zero,add_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ',scaledAverage_deriv m (hg.of_le (by simp [shapeSmoothOrder])),
      ih (m+1) (shapeSmooth_deriv hg),iteratedDeriv_succ']
    congr 1
    omega

theorem scaledAverage_bound (m : ℕ) {g : ℝ→ℝ} {B x : ℝ} (hx : |x|≤1)
    (hB : ∀ y, |y|≤1 → |g y|≤B) : |scaledAverage m g x|≤B := by
  have h : ‖∫ t in (0:ℝ)..1, t^m*g (t*x)‖≤B*|(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have hT : t∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
      have htx : |t*x|≤1 := by
        rw [abs_mul,abs_of_nonneg hT.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hT.2).trans hx
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_of_nonneg hT.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hT.1 hT.2)).trans (hB _ htx))
  simpa only [scaledAverage,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

theorem squareReadOperator_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (squareReadOperator f) := by
  have h : squareReadOperator f = fun y => (1/2)*scaledAverage 0 (deriv (deriv f)) y := by
    funext y
    simp [squareReadOperator,scaledAverage]
  rw [h]
  exact contDiff_const.mul (scaledAverage_smooth 0 (shapeSmooth_deriv (shapeSmooth_deriv hf)))

theorem squareReadOperator_even {f : ℝ→ℝ} (hf : Function.Even f) :
    Function.Even (squareReadOperator f) := by
  have h : Function.Even (deriv (deriv f)) := by
    intro x
    have hh := iteratedDeriv_comp_neg 2 f x
    rw [show (fun t => f (-t))=f from funext hf] at hh
    have h' : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show 2=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
    rw [h',show (-1:ℝ)^2=1 by norm_num,one_smul] at hh
    exact hh.symm
  intro x
  unfold squareReadOperator
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change deriv (deriv f) (t*(-x))=deriv (deriv f) (t*x)
  rw [mul_neg,h]

/-- Every derivative of the regularized operator is controlled
by just two further derivatives of the input. -/
theorem squareReadOperator_jet_bound {n : ℕ} {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) {B x : ℝ} (hx : |x|≤1)
    (hB : ∀ y, |y|≤1 → |iteratedDeriv (n+2) f y|≤B) :
    |iteratedDeriv n (squareReadOperator f) x|≤B/2 := by
  have heq : squareReadOperator f = fun y => (1/2)*scaledAverage 0 (deriv (deriv f)) y := by
    funext y
    simp [squareReadOperator,scaledAverage]
  have h2 : iteratedDeriv n (deriv (deriv f))=iteratedDeriv (n+2) f := by
    rw [show n+2=(n+1)+1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
  rw [heq,iteratedDeriv_const_mul_field,
    iteratedDeriv_scaledAverage n 0 (shapeSmooth_deriv (shapeSmooth_deriv hf)),zero_add,h2,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left (scaledAverage_bound n hx hB) (by norm_num)).trans_eq (by ring)

/-- The repeated square derivatives lose only two old derivatives
at each step, with a uniform factor of one half. -/
theorem squareReadOperator_iterate_jet_bound (j n : ℕ) {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) {B x : ℝ} (hx : |x|≤1)
    (hB : ∀ y, |y|≤1 → |iteratedDeriv (n+2*j) f y|≤B) :
    |iteratedDeriv n ((squareReadOperator^[j]) f) x|≤B/(2:ℝ)^j := by
  have hS (i : ℕ) : ContDiff ℝ shapeSmoothOrder ((squareReadOperator^[i]) f) := by
    induction i with
    | zero => simpa only [iterate_zero_apply] using hf
    | succ i ih => rw [iterate_succ_apply']; exact squareReadOperator_smooth ih
  induction j generalizing n x with
  | zero => simpa only [iterate_zero_apply,Nat.mul_zero,Nat.add_zero,pow_zero,div_one] using hB x hx
  | succ j ih =>
    rw [iterate_succ_apply']
    have h' (y : ℝ) (hy : |y|≤1) : |iteratedDeriv (n+2) ((squareReadOperator^[j]) f) y|≤B/(2:ℝ)^j :=
      ih (n+2) hy (by simpa only [show n+2*(j+1)=n+2+2*j by omega] using hB)
    exact (squareReadOperator_jet_bound (hS j) hx h').trans_eq (by rw [pow_succ,div_div])

#print axioms scaledAverage_hasDerivAt
#print axioms squareReadOperator_jet_bound
#print axioms squareReadOperator_iterate_jet_bound

#print axioms squareReadOperator_eq_derivative_quotient
#print axioms squareReadOperator_bound

end
end FeigenbaumTangency
