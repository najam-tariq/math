import Witness.LanfordCoefficientEnclosure

namespace FeigenbaumTangency

open Set Filter Function FormalMultilinearSeries
open scoped Topology NNReal ENNReal BigOperators
noncomputable section

/-- The power series after factoring off the critical x². -/
def lanfordSeries (u : ℝ) (ν : ℕ → ℝ) (z : ℝ) : ℝ :=
  u/10+∑' n, ν n*z^(n+1)

/-- Evaluate the normalized even map in the real variable. -/
def lanfordRawMap (u : ℝ) (ν : ℕ → ℝ) (x : ℝ) : ℝ :=
  1-x^2*lanfordSeries u ν ((x^2-1)/(5/2))

theorem lanfordSeries_analyticAt {u : ℝ} {ν : ℕ → ℝ} (hν : Summable (fun n => |ν n|))
    {z : ℝ} (hz : |z|<1) : AnalyticAt ℝ (lanfordSeries u ν) z := by
  let p := FormalMultilinearSeries.ofScalars ℝ ν
  have hR : (1:ℝ≥0∞) ≤ p.radius := by
    have hh : ((1:ℝ≥0):ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_summable_norm
      simpa only [p,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one,
        Real.norm_eq_abs] using hν
    simpa using hh
  have hp : AnalyticAt ℝ p.sum z := p.analyticOnNhd z (by
    rw [Metric.mem_eball,edist_zero_right,Real.enorm_eq_ofReal_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz).trans_le (by simpa using hR))
  have hEq : lanfordSeries u ν = fun y => u/10+y*p.sum y := by
    funext y
    unfold lanfordSeries
    rw [show p.sum y=∑' n, ν n • y^n from FormalMultilinearSeries.ofScalars_sum_eq _ _,
      ←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ,smul_eq_mul]
    ring
  rw [hEq]
  exact analyticAt_const.add (analyticAt_id.mul hp)

/-- The summable coefficient mass bounds the deviation on
the whole real interval used by the squared variable. -/
theorem lanfordSeries_value_bound {u : ℝ} {ν : ℕ → ℝ} (hν : Summable (fun n => |ν n|))
    {z : ℝ} (hz : |z|≤(2:ℝ)/5) :
    |lanfordSeries u ν z-u/10| ≤ ((2:ℝ)/5)*(∑' n, |ν n|) := by
  have hZ : |z|≤1 := hz.trans (by norm_num)
  have hp (n : ℕ) : ‖ν n*z^(n+1)‖ ≤ ((2:ℝ)/5)*|ν n| := by
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,pow_succ,mul_comm ((2:ℝ)/5)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_one₀ (abs_nonneg _) hZ) hz (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _))
      (abs_nonneg _)
  have hSum := hν.mul_left ((2:ℝ)/5)
  have hs : Summable (fun n => ‖ν n*z^(n+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hSum
  have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hp hSum)
  rwa [tsum_mul_left,Real.norm_eq_abs,←show lanfordSeries u ν z-u/10=(∑' n, ν n*z^(n+1)) by
    unfold lanfordSeries; ring] at h

private theorem succ_half_pow_le_one (n : ℕ) : ((n:ℝ)+1)*((1:ℝ)/2)^n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      _ = (((n:ℝ)+2)/2)*((1:ℝ)/2)^n := by rw [Nat.cast_succ,pow_succ]; ring
      _ ≤ ((n:ℝ)+1)*((1:ℝ)/2)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h : 0 ≤ (n:ℝ) := by positivity
        linarith
      _ ≤ _ := ih

/-- Termwise differentiation is justified by a summable
uniform majorant on the larger open interval |z|<1/2. -/
theorem lanfordSeries_derivative_bound {u : ℝ} {ν : ℕ → ℝ} (hν : Summable (fun n => |ν n|))
    {z : ℝ} (hz : |z|≤(2:ℝ)/5) :
    |deriv (lanfordSeries u ν) z| ≤ ∑' n, |ν n| := by
  let g := fun (n : ℕ) (y : ℝ) => ν n*y^(n+1)
  let g' := fun (n : ℕ) (y : ℝ) => ν n*(((n:ℝ)+1)*y^n)
  let J := Metric.ball (0:ℝ) (1/2)
  have hg (n : ℕ) (y : ℝ) (_ : y∈J) : HasDerivAt (g n) (g' n y) y := by
    have hh := HasDerivAt.const_mul (ν n) ((hasDerivAt_id y).pow (n+1))
    simpa [g,g'] using hh
  have hB (n : ℕ) (y : ℝ) (hy : y∈J) : ‖g' n y‖ ≤ |ν n| := by
    have hY : |y| ≤ (1:ℝ)/2 := (show |y| < (1:ℝ)/2 by
      simpa [J,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hy).le
    rw [show ‖g' n y‖ = |ν n| * (((n:ℝ)+1)*|y|^n) by
      simp [g',norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n+1 by positivity)]]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hY _) (by positivity)).trans (succ_half_pow_le_one n))
  have h0 : (0:ℝ)∈J := Metric.mem_ball_self (by norm_num)
  have hz' : z∈J := by
    rw [show J=Metric.ball (0:ℝ) (1/2) from rfl,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have hs₀ : Summable fun n => g n 0 := by simp [g]
  have hd : HasDerivAt (lanfordSeries u ν) (∑' n, g' n z) z :=
    (hasDerivAt_tsum_of_isPreconnected hν Metric.isOpen_ball Metric.isPreconnected_ball hg hB h0 hs₀ hz').const_add _
  rw [hd.deriv,←Real.norm_eq_abs]
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (g' n z)) (fun n => hB n z hz') hν
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => hB n z hz') hν)

theorem lanfordRawMap_analyticAt {u : ℝ} {ν : ℕ → ℝ} (hν : Summable (fun n => |ν n|))
    {x : ℝ} (hx : |(x^2-1)/(5/2)|<1) : AnalyticAt ℝ (lanfordRawMap u ν) x := by
  have h : AnalyticAt ℝ (fun y : ℝ => (y^2-1)/(5/2)) x :=
    (analyticAt_id.pow 2 |>.sub analyticAt_const).div_const
  exact analyticAt_const.sub ((analyticAt_id.pow 2).mul
    ((lanfordSeries_analyticAt hν hx).comp_of_eq' h rfl))

theorem lanfordRawMap_even (u : ℝ) (ν : ℕ → ℝ) : Function.Even (lanfordRawMap u ν) := by
  intro x
  simp [lanfordRawMap]

#print axioms lanfordSeries_analyticAt
#print axioms lanfordSeries_value_bound
#print axioms lanfordSeries_derivative_bound
#print axioms lanfordRawMap_analyticAt

end
end FeigenbaumTangency
