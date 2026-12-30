import Witness.LanfordTightRealSlope

namespace FeigenbaumTangency
open Set Filter
open scoped Topology
noncomputable section

namespace HigherSeries

private theorem half1 (n : ℕ) : ((n:ℝ)+3)*(1/2)^(n+2) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,show n+1+2=n+2+1 by omega,pow_succ]
    refine le_trans ?_ ih
    have hn : (0:ℝ)≤n := by positivity
    nlinarith only [mul_nonneg hn (show (0:ℝ)≤(1/2)^(n+2) by positivity),
      show (0:ℝ)≤(1/2)^(n+2) by positivity]

private theorem half2 (n : ℕ) : ((n:ℝ)+3)*(n+2)*(1/2)^(n+1) ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ _ (n+1),←mul_assoc]
    refine le_trans ?_ ih
    rw [mul_right_comm _ ((1/2:ℝ)^(n+1))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [show (0:ℝ)≤n by positivity]

private theorem half3 (n : ℕ) : ((n:ℝ)+3)*(n+2)*(n+1)*(1/2)^n ≤ 15 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n<2
    · interval_cases n <;> norm_num
    rw [Nat.cast_succ,pow_succ]
    refine le_trans ?_ ih
    rw [←mul_assoc,mul_right_comm _ ((1/2:ℝ)^n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : (2:ℝ)≤n := by exact_mod_cast le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_right (show ((n:ℝ)+4)*(1/2)≤n+1 by linarith)
      (show 0≤((n:ℝ)+3)*(n+2) by positivity)
    linarith only [hh]

def a0 (ν : ℕ→ℝ) (n : ℕ) (z : ℝ) := ν (n+2)*z^(n+3)
def a1 (ν : ℕ→ℝ) (n : ℕ) (z : ℝ) := ν (n+2)*((n:ℝ)+3)*z^(n+2)
def a2 (ν : ℕ→ℝ) (n : ℕ) (z : ℝ) := ν (n+2)*((n:ℝ)+3)*(n+2)*z^(n+1)
def a3 (ν : ℕ→ℝ) (n : ℕ) (z : ℝ) := ν (n+2)*((n:ℝ)+3)*(n+2)*(n+1)*z^n

variable (ν : ℕ→ℝ)
private theorem step0 (n : ℕ) (z : ℝ) : HasDerivAt (a0 ν n) (a1 ν n z) z := by
  convert ((hasDerivAt_id z).pow (n+3)).const_mul (ν (n+2)) using 1
  simp [a1]; ring

private theorem step1 (n : ℕ) (z : ℝ) : HasDerivAt (a1 ν n) (a2 ν n z) z := by
  convert ((hasDerivAt_id z).pow (n+2)).const_mul (ν (n+2)*((n:ℝ)+3)) using 1
  simp [a2]; ring

private theorem step2 (n : ℕ) (z : ℝ) : HasDerivAt (a2 ν n) (a3 ν n z) z := by
  convert ((hasDerivAt_id z).pow (n+1)).const_mul (ν (n+2)*((n:ℝ)+3)*(n+2)) using 1
  simp [a3]; ring

def J := Metric.ball (0:ℝ) (1/2)

private theorem majorants (n : ℕ) (z : ℝ) (hz : z∈J) :
    ‖a1 ν n z‖≤|ν (n+2)| ∧ ‖a2 ν n z‖≤|ν (n+2)| *3 ∧ ‖a3 ν n z‖≤|ν (n+2)| *15 := by
  have h : |z|≤1/2 := (show |z|<1/2 by simpa [J,Metric.mem_ball,Real.dist_eq] using hz).le
  simp only [a1,a2,a3,Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),abs_of_nonneg (show 0≤(n:ℝ)+2 by positivity),
    abs_of_nonneg (show 0≤(n:ℝ)+3 by positivity)]
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans (half1 n))
  · rw [mul_assoc |ν (n+2)|,mul_assoc |ν (n+2)|]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans (half2 n)) (abs_nonneg _)
  · rw [mul_assoc |ν (n+2)|,mul_assoc |ν (n+2)|,mul_assoc |ν (n+2)|]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans (half3 n)) (abs_nonneg _)

variable {ν} {u z : ℝ}

private theorem tail_formula (hν : Summable (fun n => |ν n|)) (hz : z∈J) :
    lanfordSeries u ν z=u/10+ν 0*z+ν 1*z^2+∑' n, a0 ν n z := by
  have hs : Summable (fun n => ν n*z^(n+1)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hν
    have h : |z|<1/2 := by simpa [J,Metric.mem_ball,Real.dist_eq] using hz
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (h.le.trans (by norm_num)))
  unfold lanfordSeries
  rw [←hs.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,a0]
  ring

private theorem series_d1 (hν : Summable (fun n => |ν n|)) (hz : z∈J) :
    deriv (lanfordSeries u ν) z=ν 0+ν 1*(2*z)+∑' n, a1 ν n z := by
  have ht := (summable_nat_add_iff 2).mpr hν
  have hd := hasDerivAt_tsum_of_isPreconnected ht Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n t _ => step0 ν n t) (fun n t h => (majorants ν n t h).1)
    (Metric.mem_ball_self (by norm_num : (0:ℝ)<1/2)) (by simp [a0]) hz
  have he : lanfordSeries u ν =ᶠ[𝓝 z] fun t => u/10+ν 0*t+ν 1*t^2+∑' n, a0 ν n t :=
    (Metric.isOpen_ball.eventually_mem hz).mono (fun _ h => tail_formula hν h)
  have hpoly : HasDerivAt (fun t => u/10+ν 0*t+ν 1*t^2) (ν 0+ν 1*(2*z)) z := by
    simpa using (((hasDerivAt_const z (u/10)).add ((hasDerivAt_id z).const_mul (ν 0))).add
      (((hasDerivAt_id z).pow 2).const_mul (ν 1)))
  exact ((hpoly.add hd).congr_of_eventuallyEq he).deriv

private theorem series_d2 (hν : Summable (fun n => |ν n|)) (hz : z∈J) :
    deriv (deriv (lanfordSeries u ν)) z=ν 1*2+∑' n, a2 ν n z := by
  have ht : Summable (fun n => |ν (n+2)| *3) := ((summable_nat_add_iff 2).mpr hν).mul_right 3
  have hd := hasDerivAt_tsum_of_isPreconnected ht Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n t _ => step1 ν n t) (fun n t h => (majorants ν n t h).2.1)
    (Metric.mem_ball_self (by norm_num : (0:ℝ)<1/2)) (by simp [a1]) hz
  have he : deriv (lanfordSeries u ν) =ᶠ[𝓝 z] fun t => ν 0+ν 1*(2*t)+∑' n, a1 ν n t :=
    (Metric.isOpen_ball.eventually_mem hz).mono (fun _ h => series_d1 hν h)
  have hpoly : HasDerivAt (fun t => ν 0+ν 1*(2*t)) (ν 1*2) z := by
    simpa using ((((hasDerivAt_id z).const_mul 2).const_mul (ν 1)).const_add (ν 0))
  exact ((hpoly.add hd).congr_of_eventuallyEq he).deriv

private theorem series_d3 (hν : Summable (fun n => |ν n|)) (hz : z∈J) :
    deriv (deriv (deriv (lanfordSeries u ν))) z=∑' n, a3 ν n z := by
  have ht : Summable (fun n => |ν (n+2)| *15) := ((summable_nat_add_iff 2).mpr hν).mul_right 15
  have hd := hasDerivAt_tsum_of_isPreconnected ht Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n t _ => step2 ν n t) (fun n t h => (majorants ν n t h).2.2)
    (Metric.mem_ball_self (by norm_num : (0:ℝ)<1/2)) (by simp [a2]) hz
  have he : deriv (deriv (lanfordSeries u ν)) =ᶠ[𝓝 z] fun t => ν 1*2+∑' n, a2 ν n t :=
    (Metric.isOpen_ball.eventually_mem hz).mono (fun _ h => series_d2 hν h)
  exact ((hd.const_add (ν 1*2)).congr_of_eventuallyEq he).deriv

private theorem bound {g : ℕ→ℝ} {C : ℝ} (hν : Summable (fun n => |ν n|))
    (h : ∀ n, ‖g n‖≤|ν (n+2)| *C) :
    |∑' n, g n|≤(∑' n, |ν (n+2)|)*C := by
  have ht : Summable (fun n => |ν (n+2)| *C) := ((summable_nat_add_iff 2).mpr hν).mul_right C
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (g n)) h ht
  simpa only [Real.norm_eq_abs,tsum_mul_right] using
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h ht)

theorem second_mass_bound (hν : Summable (fun n => |ν n|)) (hz : |z|≤(2:ℝ)/5) :
    |deriv (deriv (lanfordSeries u ν)) z| ≤ 3*(∑' n, |ν n|) := by
  have hj : z∈J := by
    rw [J,Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hz.trans_lt (by norm_num)
  have hb := bound (g:=fun n => a2 ν n z) (C:=3) hν (fun n => (majorants ν n z hj).2.1)
  have hs1 : Summable (fun n => |ν (n+1)|) := (summable_nat_add_iff 1).mpr hν
  have he : (∑' n, |ν n|)=|ν 0|+(|ν 1|+∑' n, |ν (n+2)|) :=
    hν.tsum_eq_zero_add.trans (congrArg (fun v => |ν 0|+v) hs1.tsum_eq_zero_add)
  rw [series_d2 hν hj,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb,abs_nonneg (ν 0),abs_nonneg (ν 1)]

#print axioms second_mass_bound
end HigherSeries

open HigherSeries in
theorem LanfordCoefficientEnclosure.higher_series_bounds {u : ℝ} {ν : ℕ→ℝ}
    (H : LanfordCoefficientEnclosure u ν) {z : ℝ} (hz : |z|≤(2:ℝ)/5) :
    deriv (deriv (lanfordSeries u ν)) z≤ -(13:ℝ)/500 ∧
    |deriv (deriv (deriv (lanfordSeries u ν))) z|≤(9:ℝ)/10 := by
  obtain ⟨_,_,_,h1,_,hm⟩ := H.first_two_bounds
  have hν := H.coarse.2.2.1
  have hj : z∈J := by
    rw [J,Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hz.trans_lt (by norm_num)
  have h2 := bound (g:=fun n => a2 ν n z) (C:=3) hν (fun n => (majorants ν n z hj).2.1)
  have h3 := bound (g:=fun n => a3 ν n z) (C:=15) hν (fun n => (majorants ν n z hj).2.2)
  rw [series_d2 hν hj,series_d3 hν hj]
  constructor
  · linarith only [h1,hm,(abs_le.mp h2).2]
  · linarith only [hm,h3]

#print axioms LanfordCoefficientEnclosure.higher_series_bounds
end
end FeigenbaumTangency
